import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s17438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7748371178268217606156) (lf 57349) (lf 57349)) (lf 3825655861) (lf 8389369941) (lf 3244397)) (node (node (lf 918828892453707914) (lf 9002893895968383074326) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450145) (lf 7584194605) (lf 7600770212876601507868)) (node (node (lf 10330573028833030774792) (lf 891820485607211076) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 114912724082829) (lf 2056315) (lf 1157507577001721868)) (node (lf 1515689) (lf 134704470319301) (lf 3408145) (lf 1126010968322555978))) (node (node (node (lf 1543577607) (lf 891789699281633292) (lf 1543577607) (lf 1543577607)) (lf 4228341811) (lf 17114587355) (lf 3449251)) (node (node (lf 927828394321764490) (lf 7305793448880598712356) (lf 927828394321764490) (lf 927828394321764490)) (lf 112163609419970) (lf 1144046262788374734) (lf 7527055302971760164908)) (node (node (lf 10478164998020239958028) (lf 1126007667170312260) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 61028197523471) (lf 2072701) (lf 141296774512654)) (node (lf 846773498580074636) (lf 118211661586583) (lf 3424553) (lf 630578721870413832))) (node (node (node (lf 109962438312073) (lf 9076536752677232869390) (lf 109962438312073) (lf 109962438312073)) (lf 12684992669) (lf 2105565) (lf 963877534184423468)) (node (node (lf 7674638256168252833928) (lf 909817291930681380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 119310502125765) (lf 16846315731) (lf 9371873831031705026614)) (node (node (lf 270367) (lf 1126008766681940038) (lf 270367) (lf 270367)) (lf 8781650092566125265038) (lf 9445881518900173848766) (lf 1157533966891794468)) (node (lf 3288670225) (lf 14564384981) (lf 3350935) (lf 7748371176069194350600))) (node (node (node (lf 24740957921293) (lf 1125977980356362254) (lf 24740957921293) (lf 24740957921293)) (lf 17114325167) (lf 958501) (lf 7600833256674315042832)) (node (node (lf 30238650327059) (lf 9224443983734231646244) (lf 30238650327059) (lf 30238650327059)) (lf 1486237360156401674) (lf 136905775308983) (lf 9372081016405773746266)) (node (lf 12080971941) (lf 1522266157712302098) (lf 3318163) (lf 10805411890)) (node (lf 31339638579237) (lf 14832853203) (lf 3457357) (lf 7748524298456525225992)))) (node (node (node (node (lf 155655) (lf 9076536751577721241612) (lf 155655) (lf 155655)) (lf 8120639529) (lf 8389369885) (lf 3285391)) (node (node (lf 43432789811215) (lf 8781596017478249103382) (lf 43432789811215) (lf 43432789811215)) (lf 1614019) (lf 7315497005) (lf 7527109337371195686940)) (node (node (lf 7969822190145161576584) (lf 7748542345840383574084) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 114912724033677) (lf 69827243499579) (lf 1157532865769537548)) (node (lf 3959808011) (lf 134705007206597) (lf 3408153) (lf 1157555960211685458))) (node (node (node (lf 4764917767) (lf 9003083041655174840332) (lf 4764917767) (lf 4764917767)) (lf 137451705696443) (lf 14967038111) (lf 3244411)) (node (node (lf 9346855575561) (lf 8781532974780047196196) (lf 9346855575561) (lf 9346855575561)) (lf 1468220762757857351) (lf 1144045712696787118) (lf 8855364991469339918380)) (node (node (lf 12684861581) (lf 9076897070334237114436) (lf 12684861581) (lf 12684861581)) (lf 114912858267791) (lf 1153060609204125884) (lf 738678859641421846)) (node (lf 1433647) (lf 135804116066455) (lf 3260715) (lf 8781289765007005958152))) (node (node (node (lf 106507) (lf 7453367389375915655182) (lf 106507) (lf 106507)) (lf 8523341883) (lf 1777825) (lf 1144026468625399884)) (node (node (lf 12147990681) (lf 9224281854147646013476) (lf 12147990681) (lf 12147990681)) (lf 114912455614601) (lf 68727597867061) (lf 9372062982216054931510)) (node (node (lf 1319071) (lf 945866979670638666) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 1056889) (lf 90170758889508)) (node (lf 11879702697) (lf 14564368585) (lf 3162439) (lf 9076536749378697986056))) (node (node (node (lf 80999653353768227677749252) (lf 7305649325995941199894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 96718788214909369626001440) (lf 16711753897) (lf 7896044212248988041232)) (node (node (lf 84023517438318590189256710) (lf 909834881834975282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8634004080183119200394) (lf 1117028513516011702) (lf 17247862817)) (node (lf 1491112) (lf 981902380739748034) (lf 3449251) (lf 107762944933956)) (node (lf 134702591025317) (lf 138003676356819) (lf 3277139) (lf 1071931485487726600)))) (node (node (node (node (lf 1589386) (lf 7453367388276404027404) (lf 1589386) (lf 1589386)) (lf 12416639129) (lf 14832804045) (lf 3457393)) (node (node (lf 81605370723237347941498886) (lf 891802890870865956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1613893) (lf 69826572574767) (lf 7527046288075924013086)) (node (node (lf 14698373259) (lf 945863681135755332) (lf 14698373259) (lf 14698373259)) (lf 990906280989769868) (lf 140204713140459) (lf 1125988426924900364)) (node (lf 1417261) (lf 65426781003847) (lf 3391773) (lf 134151224066156))) (node (node (node (lf 79791760605869319544422404) (lf 738668407570071566) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8389107757) (lf 106390194915959185433296928) (lf 3416479)) (node (node (lf 44531361898505) (lf 7453376408669798318116) (lf 44531361898505) (lf 44531361898505)) (lf 118211393167559) (lf 13577380161132188794928) (lf 9372080991117006307372)) (node (node (lf 10551960982613844549654) (lf 9224281872839343685702) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 131405532717199) (lf 115457138711704186097745982) (lf 1071945232067444758)) (node (lf 11879702671) (lf 9076770979996205891734) (lf 3162419) (lf 675614714251886600))) (node (node (node (lf 614411) (lf 7748524301755060109326) (lf 614411) (lf 614411)) (lf 12819325111) (lf 1990891) (lf 5829873768000938803216)) (node (node (lf 12080873624) (lf 9076743930354720194596) (lf 12080873624) (lf 12080873624)) (lf 14564270277) (lf 1117027414004367540) (lf 9372062994310682837068)) (node (node (lf 1351717) (lf 1126010965705195594) (lf 1351717) (lf 1351717)) (lf 14027432137) (lf 2105593) (lf 1157555957124677668)) (node (lf 11879653521) (lf 14564270233) (lf 3293511) (lf 7453367386077380771848))) (node (node (node (lf 95117487743115) (lf 8781388851895389683734) (lf 95117487743115) (lf 95117487743115)) (lf 2105535) (lf 16644636840) (lf 9372080975723843518480)) (node (node (lf 118208171548823) (lf 1098986069003108402) (lf 118208171548823) (lf 118208171548823)) (lf 59928820162635) (lf 113643749955258445950812216) (lf 738678858701897736)) (node (lf 10920724719606218129416) (lf 1744981) (lf 3178761) (lf 1098986072023400516)) (node (lf 1499191) (lf 16846151899) (lf 3424597) (lf 639588120148426764)))) (node (node (node (node (lf 2483134469) (lf 9002893890470824935436) (lf 2483134469) (lf 2483134469)) (lf 12416524441) (lf 8523604047) (lf 3277175)) (node (node (lf 96217938927759) (lf 1071946878650040356) (lf 96217938927759) (lf 96217938927759)) (lf 5167947781) (lf 1648379043718479918) (lf 9372026940224896368670)) (node (node (lf 119859250954378) (lf 9224317900536851087428) (lf 119859250954378) (lf 119859250954378)) (lf 44535523139599) (lf 9372081034555501002938) (lf 88520215904270)) (node (lf 4094009357) (lf 119311441748167) (lf 3408159) (lf 5239505895649074839560))) (node (node (node (lf 110512261243017) (lf 7748371179367729233934) (lf 110512261243017) (lf 110512261243017)) (lf 12685107357) (lf 2105567) (lf 3506559)) (node (node (lf 97316511015053) (lf 9002902910864219226148) (lf 97316511015053) (lf 97316511015053)) (lf 117661570228418) (lf 16846332147) (lf 9371864822732938641460)) (node (node (lf 12819095695) (lf 9076743949046417866822) (lf 12819095695) (lf 12819095695)) (lf 131406606491791) (lf 140204578889919) (lf 90170758414372)) (node (lf 16040583343) (lf 8120901719) (lf 3309875) (lf 738665109035188232))) (node (node (node (lf 1171595) (lf 945833994321805326) (lf 1171595) (lf 1171595)) (lf 12819292335) (lf 958573) (lf 7526983229984559317008)) (node (node (lf 1237015) (lf 1107975676206350372) (lf 1237015) (lf 1237015)) (lf 7969930299079227113608) (lf 66528440148023) (lf 9372026969911710318676)) (node (node (lf 3557072901) (lf 1126030756914511980) (lf 3557072901) (lf 3557072901)) (lf 16174948497) (lf 3219847) (lf 1157562554194542628)) (node (lf 1378131176279400466) (lf 52232909905995) (lf 3244363) (lf 9002893888271801679880))) (node (node (node (lf 112711552966797) (lf 882787994900512790) (lf 112711552966797) (lf 112711552966797)) (lf 2105533) (lf 16846250187) (lf 9372026936926361485336)) (node (node (lf 117659959279767) (lf 111057922768946) (lf 117659959279767) (lf 117659959279767)) (lf 59928551710733) (lf 16712130777) (lf 1157532865501102088)) (node (lf 1384613) (lf 119311307530437) (lf 3326221) (lf 1071965573770756166)) (node (lf 12819292311) (lf 16846119115) (lf 3408225) (lf 738667308058443788))))) (node (node (node (node (node (lf 90117) (lf 738667311950757900) (lf 90117) (lf 90117)) (lf 8120639543) (lf 6241820701) (lf 3211631)) (node (node (lf 918828892453732493) (lf 9076680872263355498518) (lf 918828892453732493) (lf 918828892453732493)) (lf 2105521) (lf 68727060930637) (lf 7527055294175667142684)) (node (node (lf 10268893321) (lf 8781541999571487998020) (lf 10268893321) (lf 10268893321)) (lf 121509793849541) (lf 69827377979483) (lf 1157515273583230988)) (node (lf 1384585) (lf 14295916741) (lf 3440913) (lf 115459526328402))) (node (node (node (lf 4764803079) (lf 8781541968785162420236) (lf 4764803079) (lf 4764803079)) (lf 8254873651) (lf 14967070879) (lf 3473785)) (node (node (lf 927837190414786698) (lf 7453367401470543560740) (lf 927837190414786698) (lf 927837190414786698)) (lf 116561655931074) (lf 1144046262788374702) (lf 9371765739143089799212)) (node (node (lf 1286285) (lf 9003083072441500418116) (lf 1286285) (lf 1286285)) (lf 114912858300615) (lf 114852675792886373586534460) (lf 1157555955648282638)) (node (lf 103365905588388) (lf 135804116164759) (lf 3506473) (lf 6051171642093026263048))) (node (node (node (lf 900812294652559497) (lf 9224110705267177717774) (lf 900812294652559497) (lf 900812294652559497)) (lf 16980091037) (lf 1810593) (lf 963877534318641198)) (node (node (lf 3422740499) (lf 8781559996377811468324) (lf 3422740499) (lf 3422740499)) (lf 13490512069) (lf 1126035163149394130) (lf 9371900852629469298742)) (node (node (lf 270365) (lf 9003083073541012045894) (lf 270365) (lf 270365)) (lf 7583965263) (lf 2105473) (lf 1157536165915082788)) (node (lf 7583703081) (lf 14564384969) (lf 3375425) (lf 738665112927502344))) (node (node (node (lf 42333143965709) (lf 9003083042754686468110) (lf 42333143965709) (lf 42333143965709)) (lf 17114325151) (lf 565285) (lf 7527055287578597376016)) (node (node (lf 47830836371475) (lf 9224471005331995918372) (lf 47830836371475) (lf 47830836371475)) (lf 1486237360290619402) (lf 140204310192311) (lf 9372063014101892137072)) (node (lf 12081004709) (lf 1522266157846519826) (lf 3326211) (lf 134151224066098)) (node (lf 33538661834789) (lf 138003542139083) (lf 3490125) (lf 891787500258377736)))) (node (node (node (node (lf 155659) (lf 9224110704167666089996) (lf 155659) (lf 155659)) (lf 8120639513) (lf 14832853205) (lf 3309935)) (node (node (lf 43433863553039) (lf 1071939182069121046) (lf 43433863553039) (lf 43433863553039)) (lf 1630403) (lf 68726792233005) (lf 9372026939125384740892)) (node (node (lf 14698143901) (lf 909834884116725828) (lf 14698143901) (lf 14698143901)) (lf 121509793800333) (lf 1702429936701104186) (lf 909815644810723340)) (node (lf 163830319906826) (lf 16443416773) (lf 3424537) (lf 1098993768604794962))) (node (node (node (lf 9666409158693288476679) (lf 6051207674188580175886) (lf 9666409158693288476679) (lf 9666409158693288476679)) (lf 8389107771) (lf 17114587343) (lf 3277179)) (node (node (lf 26939175854093) (lf 9002893903664964468772) (lf 26939175854093) (lf 26939175854093)) (lf 1468216364308684806) (lf 1974385) (lf 9298086849239174463532)) (node (node (lf 14832345229) (lf 9224471022924181962820) (lf 14832345229) (lf 14832345229)) (lf 122609439695047) (lf 2089087) (lf 882794047717539862)) (node (lf 3288719375) (lf 9076798002144061571270) (lf 3309867) (lf 9002650693891923230728))) (node (node (node (lf 5033271307) (lf 882783599538503694) (lf 5033271307) (lf 5033271307)) (lf 4228309023) (lf 2105553) (lf 1144046259834699888)) (node (node (lf 14295474329) (lf 945846088949710884) (lf 14295474329) (lf 14295474329)) (lf 14564270279) (lf 66528305913909) (lf 9372080996614564446262)) (node (node (lf 1319069) (lf 9002956974950468698186) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 1056881) (lf 141298250907684)) (node (lf 11879702673) (lf 16711885013) (lf 3211591) (lf 9224110701968642834440))) (node (node (node (lf 81000833945388945089052676) (lf 7453223278585886048278) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1564861) (lf 16644964552) (lf 9371783738148436525072)) (node (node (lf 84023517546404981246148614) (lf 945863679390810162) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8634058123378647646346) (lf 1144050661371592886) (lf 725156514947497992)) (node (lf 1491118) (lf 1089988771796639938) (lf 3514795) (lf 141300398391364)) (node (lf 16443220149) (lf 14967070931) (lf 3293523) (lf 1098953083654602760)))) (node (node (node (node (lf 872488965) (lf 7748515293456293724172) (lf 872488965) (lf 872488965)) (lf 16711622839) (lf 6376087583) (lf 3482023)) (node (node (lf 81605370723245044522893318) (lf 909817289648783396) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 5167980613) (lf 62129856700463) (lf 7600833264370896437278)) (node (node (lf 102265185861770) (lf 8781596042767016542276) (lf 102265185861770) (lf 102265185861770)) (lf 990906280989720716) (lf 139105067163867) (lf 725162012908371982)) (node (lf 3288702989) (lf 47834326425623) (lf 3440925) (lf 141303619682412))) (node (node (node (lf 92919001391241) (lf 7231862345302922264590) (lf 92919001391241) (lf 92919001391241)) (lf 8389107741) (lf 1827037) (lf 3506557)) (node (node (lf 26939175837705) (lf 7748524313849688014884) (lf 26939175837705) (lf 26939175837705)) (lf 963883583378350274) (lf 16175194321) (lf 7896044228741662457902)) (node (node (lf 86441664369572614550765582) (lf 945864780647383110) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 131406606491847) (lf 115457138711701987074490430) (lf 1098966829831716886)) (node (lf 16040468655) (lf 9076798002144061472918) (lf 3195187) (lf 7231799291609604079624))) (node (node (node (lf 9597722763) (lf 891790798793261070) (lf 9597722763) (lf 9597722763)) (lf 12819325103) (lf 1925315) (lf 6420169578360718196752)) (node (node (lf 14228357272) (lf 9224317882944665042980) (lf 14228357272) (lf 14228357272)) (lf 13490495625) (lf 1135041812513849524) (lf 9372081008709192351820)) (node (node (lf 29140078370853) (lf 1098993765584830546) (lf 29140078370853) (lf 29140078370853)) (lf 16174948557) (lf 2105585) (lf 1098968476816801825)) (node (lf 16174686377) (lf 16711884953) (lf 3342663) (lf 7748515291257270468616))) (node (node (node (lf 112709673787531) (lf 9002749780780306956310) (lf 112709673787531) (lf 112709673787531)) (lf 1548473) (lf 136355549610152) (lf 7526974227183351070744)) (node (node (lf 118209782161559) (lf 1107993268392067122) (lf 118209782161559) (lf 118209782161559)) (lf 51132458688581) (lf 13872528070710259286072) (lf 1157515273314795528)) (node (lf 11879653541) (lf 64327135158341) (lf 3178765) (lf 1126007669787672644)) (node (lf 65424633258007) (lf 138003407855819) (lf 3473749) (lf 6051207673089068548108)))) (node (node (node (node (lf 4630618117) (lf 9076680866765797359628) (lf 4630618117) (lf 4630618117)) (lf 16711622825) (lf 8523603999) (lf 3309943)) (node (node (lf 113811198713999) (lf 1098968476816916516) (lf 113811198713999) (lf 113811198713999)) (lf 5704818693) (lf 1648386740299874350) (lf 9371765736944066543656)) (node (node (lf 119859250970762) (lf 1071964470836559940) (lf 119859250970762) (lf 119859250970762)) (lf 61028197556295) (lf 9372081034554964132026) (lf 882794047180668942)) (node (lf 7315234829) (lf 119311441649815) (lf 3440927) (lf 5534653800828964536328))) (node (node (node (lf 92369178460297) (lf 738668411462385678) (lf 92369178460297) (lf 92369178460297)) (lf 16980091067) (lf 1826977) (lf 3539327)) (node (node (lf 7674566190327676371080) (lf 9076689887159191650340) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1646665) (lf 16443662547) (lf 9372026952319524274228)) (node (node (lf 14966579343) (lf 9224317901636362715206) (lf 14966579343) (lf 14966579343)) (lf 8781650092566125297862) (lf 140204578824383) (lf 882795697723179044)) (node (lf 16040452239) (lf 8120901717) (lf 3326259) (lf 7231862342004387381256))) (node (node (node (lf 13624270987) (lf 9224317870850037137422) (lf 13624270987) (lf 13624270987)) (lf 12819292319) (lf 892997) (lf 6420241635954756255760)) (node (node (lf 17044108140551) (lf 1125990074984267812) (lf 17044108140551) (lf 17044108140551)) (lf 1663051) (lf 69826975031351) (lf 9372081013107238862932)) (node (node (lf 10773132750418941878276) (lf 1126034055449444460) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1728595) (lf 3227907) (lf 107762944606258)) (node (lf 1378133375302656018) (lf 67626072694859) (lf 3260747) (lf 9076680864566774104072))) (node (node (node (lf 774704907479523466) (lf 7305793441184017317910) (lf 774704907479523466) (lf 774704907479523466)) (lf 1515697) (lf 137454927306954) (lf 9372080980121890029592)) (node (node (lf 1253401) (lf 134148204101682) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 16712114393) (lf 141296371859464)) (node (lf 11879653513) (lf 121510330785989) (lf 3211535) (lf 1157555959406379078)) (node (lf 16577454263) (lf 9224371956933029675210) (lf 3490145) (lf 7231862344203410636812))))) (node (node (node (node (node (lf 155653) (lf 8781388846397831544844) (lf 155653) (lf 155653)) (lf 3825639449) (lf 8389369933) (lf 3244399)) (node (node (lf 1171471) (lf 9224254824853300346902) (lf 1171471) (lf 1171471)) (lf 2105505) (lf 68727060930605) (lf 7600842270470639566876)) (node (node (lf 14563877015) (lf 9002902928456405270596) (lf 14563877015) (lf 14563877015)) (lf 112713566560397) (lf 69827377979451) (lf 88520081686540)) (node (lf 11342749833) (lf 16443416787) (lf 3211543) (lf 141301337915474))) (node (node (node (lf 1543626759) (lf 9002902897670079692812) (lf 1543626759) (lf 1543626759)) (lf 16845873339) (lf 14967038159) (lf 3187075)) (node (node (lf 927837191354310794) (lf 7748515306650433257508) (lf 927837191354310794) (lf 927837191354310794)) (lf 116561924366530) (lf 1080995317913600174) (lf 7527109346167288709164)) (node (node (lf 1548445) (lf 9076870048736472842308) (lf 1548445) (lf 1548445)) (lf 114912858300559) (lf 139105067245789) (lf 1157559254183215118)) (node (lf 103365905588364) (lf 135804653068487) (lf 3195179) (lf 7231763262812585050120))) (node (node (node (lf 1138699) (lf 882783596854001678) (lf 1138699) (lf 1138699)) (lf 1564735) (lf 1777873) (lf 963877534721294388)) (node (node (lf 5570224147) (lf 9002920925262728740900) (lf 5570224147) (lf 5570224147)) (lf 110514274869385) (lf 2007157) (lf 9371909859828724056118)) (node (node (lf 270361) (lf 9076870049835984470086) (lf 270361) (lf 270361)) (lf 7583965261) (lf 1056895) (lf 945846092506480676)) (node (lf 7583703057) (lf 16711885015) (lf 3408193) (lf 8781388844198808289288))) (node (node (node (lf 42334217707533) (lf 738672805616582678) (lf 42334217707533) (lf 42334217707533)) (lf 516153) (lf 16712081577) (lf 9371765723749927010320)) (node (node (lf 30238650327047) (lf 9224480012531250675748) (lf 30238650327047) (lf 30238650327047)) (lf 120410416455883) (lf 1144050661371822294) (lf 9372081028500401651824)) (node (lf 12282355881) (lf 120410953392339) (lf 3350935) (lf 909834887673495620)) (node (lf 64324987412517) (lf 14832853195) (lf 3195219) (lf 909801898767892488)))) (node (node (node (node (lf 1161938600137375748) (lf 882782497342373900) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 12416639157) (lf 14832853197) (lf 3342703)) (node (node (lf 43433863667727) (lf 9224443976037650251798) (lf 43433863667727) (lf 43433863667727)) (lf 1663171) (lf 13429788193594314162220) (lf 9372080982320913285148)) (node (node (lf 14698127499) (lf 9002920942854914785348) (lf 14698127499) (lf 14698127499)) (lf 990906280989769924) (lf 1702428837122097210) (lf 141296640294924)) (node (lf 163831125213194) (lf 9003002018649834406084) (lf 3473689) (lf 1157559258746617938))) (node (node (node (lf 1122313) (lf 7231799294908138962958) (lf 1122313) (lf 1122313)) (lf 4094074925) (lf 17114587295) (lf 3309947)) (node (node (lf 44531361898509) (lf 9076680879959936892964) (lf 44531361898509) (lf 44531361898509)) (lf 1468220762355195910) (lf 13577380161132323242032) (lf 9371873825534146887724)) (node (node (lf 1302559) (lf 7748542346939895201862) (lf 1302559) (lf 1302559)) (lf 131405532717255) (lf 69827243729007) (lf 909815645481811990)) (node (lf 4228243471) (lf 8191327264458147414166) (lf 3326251) (lf 9224011622776840503304))) (node (node (node (lf 122891) (lf 9002893891570336563214) (lf 122891) (lf 122891)) (lf 8523341879) (lf 1712289) (lf 1144052856904466556)) (node (node (lf 14295670937) (lf 8781596025174830497828) (lf 14295670937) (lf 14295670937)) (lf 13490512009) (lf 1135043461982863572) (lf 9372026963314640552008)) (node (node (lf 1319065) (lf 1071967769371443274) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 2105599) (lf 1071946878649925665)) (node (lf 16174686383) (lf 14564368537) (lf 3227975) (lf 882780298319118344))) (node (node (node (lf 81000834017446539126980612) (lf 7748371183765775745046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564849) (lf 16644964520) (lf 7600977371862391160848)) (node (node (lf 84023517546408279781031942) (lf 107759387836466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8634058124478159274122) (lf 1144050111280234678) (lf 1157502079175065608)) (node (lf 1384489) (lf 1089990970819895490) (lf 3547567) (lf 1071964474259128388)) (node (lf 16443154597) (lf 138003676356811) (lf 3342675) (lf 6051171644292049518604)))) (node (node (node (node (lf 2483101701) (lf 882782500026875916) (lf 2483101701) (lf 2483101701)) (lf 12416622761) (lf 8523604055) (lf 3211639)) (node (node (lf 96216999387275) (lf 945846087204618276) (lf 96216999387275) (lf 96216999387275)) (lf 5704851525) (lf 69826438094895) (lf 7896044219945569435678)) (node (node (lf 119857371906186) (lf 9002956971651933814852) (lf 119857371906186) (lf 119857371906186)) (lf 1695823) (lf 9372081034555501134042) (lf 738678859104550926)) (node (lf 3020201997) (lf 65426781003799) (lf 3490077) (lf 141303753916524))) (node (node (node (lf 110511187435657) (lf 7305649321597894688782) (lf 110511187435657) (lf 110511187435657)) (lf 12685107381) (lf 1827033) (lf 3359103)) (node (node (lf 82209907429036952849055752) (lf 891802893421166628) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 113263121064130) (lf 1153054011731607728) (lf 9372080992216517935150)) (node (node (lf 10671546511) (lf 8781596043866528170054) (lf 10671546511) (lf 10671546511)) (lf 122609439662223) (lf 140204578889967) (lf 1157559254720086038)) (node (lf 131403519221903) (lf 9076798001593970114710) (lf 3227955) (lf 8781325793804024987656))) (node (node (node (lf 1155211) (lf 909805197302775822) (lf 1155211) (lf 1155211)) (lf 12819325087) (lf 1990851) (lf 7600761199080276983824)) (node (node (lf 14228553880) (lf 1071946878650515492) (lf 14228553880) (lf 14228553880)) (lf 14027399305) (lf 1135043461982617780) (lf 9298239990318203011150)) (node (node (lf 3557138469) (lf 1126015363751706706) (lf 3557138469) (lf 3557138469)) (lf 14027432081) (lf 3162371) (lf 1157560355171254308)) (node (lf 16174686353) (lf 1794139) (lf 3162443) (lf 882780301003620360))) (node (node (node (lf 112711552835723) (lf 9076536757075279380502) (lf 112711552835723) (lf 112711552835723)) (lf 1548465) (lf 16846282987) (lf 7527046284777389129752)) (node (node (lf 100066162573463) (lf 1126007667169984562) (lf 100066162573463) (lf 100066162573463)) (lf 59928551710789) (lf 13872528070710125068344) (lf 88519813251080)) (node (lf 12416524453) (lf 12544200349672429731908) (lf 3244301) (lf 945864784204152902)) (node (lf 12416639127) (lf 14698569931) (lf 3539291) (lf 7231799293808627335180)))) (node (node (node (node (lf 4630814725) (lf 9224254819355742208012) (lf 4630814725) (lf 4630814725)) (lf 16711622809) (lf 14967070935) (lf 3408249)) (node (node (lf 113811198828687) (lf 1107975676205875236) (lf 113811198828687) (lf 113811198828687)) (lf 117111747322053) (lf 132507191861423) (lf 9372026945722454507560)) (node (node (lf 1286173) (lf 1098986069003436100) (lf 1286173) (lf 1286173)) (lf 43435743043599) (lf 9298289549712696230074) (lf 1157532865903755278)) (node (lf 59926403915789) (lf 122609976631495) (lf 3522847) (lf 6051162634893771505672))) (node (node (node (lf 109961364504713) (lf 8781388847497343172622) (lf 109961364504713) (lf 109961364504713)) (lf 12685058221) (lf 1810649) (lf 963877533915988008)) (node (node (lf 7674638256168252850316) (lf 9224263839749136498724) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 40136939708425) (lf 16846348531) (lf 9372080995515052818484)) (node (node (lf 8191210140627843072142) (lf 1071965570348187718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8191291231262545068174) (lf 9445881521099733975230) (lf 1157532867380150308)) (node (lf 1071961176731410574) (lf 8120901705) (lf 3391797) (lf 7305649318299359805448))) (node (node (node (lf 1663115) (lf 1071934784022609934) (lf 1663115) (lf 1663115)) (lf 17114325175) (lf 892965) (lf 6862963493724590800912)) (node (node (lf 30238650343447) (lf 9003083054849314373668) (lf 30238650343447) (lf 30238650343447)) (lf 50033081294923) (lf 1684412239320891446) (lf 9372026971011221946454)) (node (node (lf 99517413531813) (lf 1126035154961088620) (lf 99517413531813) (lf 99517413531813)) (lf 50033618231379) (lf 3260675) (lf 108862456250418)) (node (lf 1378133375436873746) (lf 12765696389844770185298) (lf 3293515) (lf 9224254817156718952456))) (node (node (node (lf 918820095555379338) (lf 7748515298953851863062) (lf 918820095555379338) (lf 918820095555379338)) (lf 1515681) (lf 8389533805) (lf 6346391615862070296604)) (node (node (lf 10330573028833030774806) (lf 7453376426261984362564) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 100344827939109294114897932) (lf 16712114361) (lf 1157559253780561928)) (node (lf 1450153) (lf 134705007206611) (lf 3244303) (lf 141300801044554)) (node (lf 16577388695) (lf 6241869901) (lf 3514795) (lf 7305649320498383061004))))) (node (node (node (node (node (lf 90119) (lf 9002749775282748817420) (lf 90119) (lf 90119)) (lf 8120639541) (lf 6241755165) (lf 3260783)) (node (node (lf 25840603766799) (lf 8781541974282720559126) (lf 25840603766799) (lf 25840603766799)) (lf 9445588753034933305504) (lf 62129722466349) (lf 9371765730346996776988)) (node (node (lf 12416393353) (lf 9224263857341322543172) (lf 12416393353) (lf 12416393353)) (lf 121509793849485) (lf 68727731871803) (lf 882794047046451212)) (node (lf 3959808045) (lf 134704738771141) (lf 3277079) (lf 1071972170840522834))) (node (node (node (lf 4764852231) (lf 9002956940865608237068) (lf 4764852231) (lf 4764852231)) (lf 16845889723) (lf 17114587351) (lf 3219847)) (node (node (lf 1187857) (lf 882795694166409252) (lf 1187857) (lf 1187857)) (lf 1630279) (lf 1144046262788145326) (lf 9371783753541599313964)) (node (node (lf 1810589) (lf 9224444001326417690692) (lf 1810589) (lf 1810589)) (lf 131405666967751) (lf 139105067245757) (lf 1125988427059118094)) (node (lf 846773498580074636) (lf 135804653068439) (lf 3244331) (lf 639585921125171208))) (node (node (node (lf 1006739467) (lf 78072573739022) (lf 1006739467) (lf 1006739467)) (lf 4228341807) (lf 2105561) (lf 1144021519950659638)) (node (node (lf 5570453523) (lf 9076707901557701165092) (lf 5570453523) (lf 5570453523)) (lf 14027399367) (lf 68727597867093) (lf 9372026953419035902006)) (node (node (lf 270353) (lf 9224444002425929318470) (lf 270353) (lf 270353)) (lf 7583965201) (lf 1056893) (lf 1157540563961659428)) (node (lf 11879702701) (lf 14564384921) (lf 3473729) (lf 9002749773083725561864))) (node (node (node (lf 42334217805837) (lf 7231862349700968775702) (lf 42334217805837) (lf 42334217805837)) (lf 516145) (lf 16174882985) (lf 7527109330774125920272)) (node (node (lf 47832447049751) (lf 891820483057057842) (lf 47832447049751) (lf 47832447049751)) (lf 120410282221707) (lf 1144050661371822262) (lf 9372081032898448162936)) (node (lf 1425576) (lf 133605092925651) (lf 3416479) (lf 945863684692525124)) (node (lf 11363716799950966136868) (lf 16846135515) (lf 3227987) (lf 9002956938666584981512)))) (node (node (node (node (lf 1597579) (lf 7305793435686459179020) (lf 1597579) (lf 1597579)) (lf 12416639145) (lf 14832853149) (lf 3441009)) (node (node (lf 81604190059559036492267526) (lf 882795691481907236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1728707) (lf 1957999) (lf 6862963501421172195358)) (node (node (lf 14698143883) (lf 9224281871739832057924) (lf 14698143883) (lf 14698143883)) (lf 8117504253868195217548) (lf 1702429936633724986) (lf 1157559254048997388)) (node (lf 163831125229578) (lf 1761367) (lf 3490073) (lf 141303216980076))) (node (node (node (lf 22541666230281) (lf 9224047654872394416142) (lf 22541666230281) (lf 22541666230281)) (lf 4094009373) (lf 778329) (lf 3342715)) (node (node (lf 26939175854089) (lf 9224254832549881741348) (lf 26939175854089) (lf 26939175854089)) (lf 1468220762757849094) (lf 13577380161132323012656) (lf 9372026947921477763116)) (node (node (lf 10551960966121102950414) (lf 8781560015069509140550) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 122609439694991) (lf 115457138711704186634616894) (lf 88520753250326)) (node (lf 7449468943) (lf 9076798002144061571222) (lf 3506477) (lf 6051207670890045292552))) (node (node (node (lf 5033287691) (lf 9224254820455253835790) (lf 5033287691) (lf 5033287691)) (lf 8523341855) (lf 9445732885817342951584) (lf 7526956208386795044880)) (node (node (lf 14295670941) (lf 9002956954059747770404) (lf 14295670941) (lf 14295670941)) (lf 14027399365) (lf 1135043461982863540) (lf 9372026965513663807564)) (node (node (lf 1319057) (lf 1098989367538319434) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 2105597) (lf 1071946882073083940)) (node (lf 11879686289) (lf 16711885001) (lf 3260743) (lf 7305793433487435923464))) (node (node (node (lf 86321394720907) (lf 738672809508896790) (lf 86321394720907) (lf 86321394720907)) (lf 1564833) (lf 16107765928) (lf 9372026932528314974224)) (node (node (lf 100615985504407) (lf 1071964470836232242) (lf 100615985504407) (lf 100615985504407)) (lf 1679437) (lf 2039929) (lf 725162012505718792)) (node (lf 1333096279248805896) (lf 1089990970954113218) (lf 3424519) (lf 1157555959272161348)) (node (lf 1098981675520925860) (lf 14967070923) (lf 3391829) (lf 7231763265011608305676)))) (node (node (node (node (lf 4630585349) (lf 8781532961585907662860) (lf 4630585349) (lf 4630585349)) (lf 12416622745) (lf 6376054815) (lf 3252619)) (node (node (lf 113809185431691) (lf 90167201644580) (lf 113809185431691) (lf 113809185431691)) (lf 4899512325) (lf 1648386740367253550) (lf 7600977379558972555294)) (node (node (lf 119859250970780) (lf 9076743947946906239044) (lf 119859250970780) (lf 119859250970780)) (lf 44535523139655) (lf 9372081034555501134010) (lf 1157515273717448718)) (node (lf 7315234853) (lf 65426780905495) (lf 3359007) (lf 141304022384748))) (node (node (node (lf 110512261177481) (lf 7453223274187839537166) (lf 110512261177481) (lf 110512261177481)) (lf 12685107373) (lf 1827025) (lf 3383707)) (node (node (lf 79724190736521) (lf 8781541981979301953572) (lf 79724190736521) (lf 79724190736521)) (lf 117661167575234) (lf 16577896691) (lf 9371765743541136310324)) (node (node (lf 14966579351) (lf 9002956972751445442630) (lf 14966579351) (lf 14966579351)) (lf 131405532684431) (lf 140204578889951) (lf 1157560354231730198)) (node (lf 12819226767) (lf 5973401685) (lf 3277107) (lf 9002686722688942260232))) (node (node (node (lf 13624254603) (lf 9224281842053018107918) (lf 13624254603) (lf 13624254603)) (lf 17114325179) (lf 16242262210) (lf 6346391609265000529936)) (node (node (lf 14228553884) (lf 1098968476817391652) (lf 14228553884) (lf 14228553884)) (lf 14564270217) (lf 2023543) (lf 9372081009808703979598)) (node (node (lf 3020201989) (lf 9003083080138081812562) (lf 3020201989) (lf 3020201989)) (lf 14027399313) (lf 3195139) (lf 1125990077601628196)) (node (lf 1378133375436881971) (lf 51133398278219) (lf 3195211) (lf 8781532959386884407304))) (node (node (node (lf 112711552868493) (lf 9224110709665224228886) (lf 112711552868493) (lf 112711552868493)) (lf 1548449) (lf 16040943819) (lf 9371765728147973521432)) (node (node (lf 117658348617879) (lf 108858899480626) (lf 117658348617879) (lf 117658348617879)) (lf 42336231399437) (lf 16712130805) (lf 882794046778015752)) (node (lf 11342749833) (lf 12544308438262711230532) (lf 3293453) (lf 141300532609094)) (node (lf 16577405111) (lf 16846119123) (lf 3318163) (lf 8781325796003048243212)))) (node (node (node (node (lf 1006706695) (lf 7748524300655548481548) (lf 1006706695) (lf 1006706695)) (lf 1531963) (lf 14967070927) (lf 3424633)) (node (node (lf 783713206245908618) (lf 1125990074983792676) (lf 783713206245908618) (lf 783713206245908618)) (lf 954875284611965122) (lf 140203773255855) (lf 9372080988917983051816)) (node (node (lf 1279072875734892573) (lf 1107993268392394820) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 61028197556239) (lf 9372076526007534436538) (lf 909815644944941070)) (node (lf 90673421238059478307602444) (lf 135804116164807) (lf 3178789) (lf 7231754255613330292744))) (node (node (node (lf 109962438246537) (lf 9002749776382260445198) (lf 109962438246537) (lf 109962438246537)) (lf 16980091061) (lf 1810641) (lf 927848737165393964)) (node (node (lf 7674638256168252850312) (lf 7748542328248197529636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 114912455614661) (lf 16577880275) (lf 9371864823832450269238)) (node (node (lf 1318945) (lf 1098987168515063878) (lf 1318945) (lf 1318945)) (lf 8781650092566125297806) (lf 9445881521099197104318) (lf 891802896977936420)) (node (lf 3288719405) (lf 8120901657) (lf 3424565) (lf 7453223270889304653832))) (node (node (node (lf 1155085) (lf 1098956382189486094) (lf 1155085) (lf 1155085)) (lf 12819226783) (lf 958533) (lf 7527046280379342618640)) (node (node (lf 47830836387863) (lf 9076870031144286797860) (lf 47830836387863) (lf 47830836387863)) (lf 1486230763086635018) (lf 1684415537855774774) (lf 9372081014206750490710)) (node (node (lf 11544101029) (lf 9224471046013926146158) (lf 11544101029) (lf 11544101029)) (lf 1522263958689046546) (lf 3293443) (lf 111061479538738)) (node (lf 1482805) (lf 138003542139091) (lf 3342667) (lf 7453376393276635529224))) (node (node (node (lf 918828891648401546) (lf 882787997585014806) (lf 918828891648401546) (lf 918828891648401546)) (lf 2105529) (lf 7584194637) (lf 7526983236581629083676)) (node (node (lf 84628054252200188107210760) (lf 7748524331441874059332) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 114912724082885) (lf 9445854497302812229816) (lf 725162012774154252)) (node (lf 12416524425) (lf 14832804051) (lf 3293455) (lf 1107996569813041226)) (node (lf 1107989974287310998) (lf 6241820749) (lf 3178861) (lf 7453223273088327909388))))))
set_option maxRecDepth 524288 in
private def p17438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e42cc854f0a9a154c3728409028619dc2a886e30a86112c142828309b201dc0778699082e10c40978085015a02f433746af840e050c1df80fc8243051409045a18a9a15442a986e3088e10e439b83af0b411a8e2a8854f070212ec266469b8a9a154c32580108b5f154c2a6844b0b5e129a067c6d9019e1aea343c54f0a9a154c37285510dc6131c26486d9019a1aea33bc5530a9a192c4e046658896110402e830e8c6f016c00845f58ada17d22cbc6370b2d0486080815d0241192626f85b30c8f189c30a40ff854a03fa318c35f130207622f7c5ef0ed5183e0388010854b0a2415245838eee1e141c8879481ff11f42a9855108da183c1a1876b01fe122e2a9854f0a9a122c2c186e48c1f116c307461f87b62762307c1790bdf118c3a545a189b21b722c5c5510a9e153437384d90dbd160e24386b08917154c2a6848309161aba242c5530aa2112c22382d908d50a961c582a488fb154c2a686cf0a9e1b4c23e83430e9615343248583054a12122c1c3430e9612141a185510a9a1b442a786d30b061ae4264838b0f25160e13f82791365160616982a0895b154c2a8818308d91216231876a8803150c30e84f4868b154c2a8846c868715442a9817908d905762c886310b1103fe1418279034501de03b80b58aa6154423540778a9a03fc35f8077005a112c142828302ba030405a866482bb01540ae40ff81fe0d0c3c9844b0882100414e8345062510062a685510a9e111c21c84d5099a12dc25d87950f0a10043b582c30eee0eac1c886c48803118c0f6874a868b112c220829d061a015c0ae43438a9a1544364854f0d96191c2258441098e1b0c14e834281ff1534323844b088203fc1a1c30d0626015c008415d8a9a191c00840ff8a9a153c365815d0aa21b242a18291053a1b0c26383bb080213d430e85670bde0dda05ac54d0aa61b1c2a786cb09060a0c13c870d00ca0694351407980ba004203bc54d0aa61b1c2a786cb0896110407f848509061a8c35f815d06862794189805f00ee01e43328687028e07142048233016a16042b38591024105762a685530d8e153c36584830d7e121435185510d92191c14182790412081c34d86b702ba069c03a8010868715342a886c90d860eec2a786cb098e154c36380ff09061afc24286a30a860a0c13c84f50c3e15a42c1834313c21bf433281c509aa02d44ef81a6868715342a886c90d860eec2a786cb098e150c27a861f0ad2160c2a986c701fe120c35f84850d46112c22089e9016a0b4c18940b580be01dc3328147016903fe2a685510d92154c363854f0d96150c37d82cd05a627a41a1860f0ad2187c1a280ff0d86131c0b8c3bb09e903fe2a685510d921bec1a282cd05a6154c36389e90686183c2b485a10ed603fc1df867700721a6c2318170868b0824105869b007219da07fc6fb059a0b4c2a685530d8e27a41a1860f0ad2187c2c586e90aa21b242a786cb0a8613d427984c913ce1adc07f89e2868715342a986c70a86112c2208439096212b41a28343068e123c35f86c10cca0c4c05b834093d3070c0e2869b006e19924f3c0d909ae15342238439059a1ddc1d983970d8927962a685530d8e153c365829d0d7e120c16986fa816b0d1c05a49e3819a19da4f0c44b050a0a0c03b80c092fb12ec4be49df82ba11b24eec70d032a1d2a4edc04f05bd27661118983818e260a4ebc059023527561b18625801a17a4304855c8ae318942b849d387420ae24e8c0590021273e1ed8360939b1ddc18e872085730a2c15c49c386a2270a2d7c4390a9a16ba03fc05500fd272e14783ac8b7b159c2de81e69393052c11c8251050d271e25c8456938b071c0d249c3853a0b624e0c055002126f62e582ac8bf70a241a5841f137a17ec22782e507920a924dfc43908760a1a4dec40b081a0a924ddc2e5067926e62e282688bf70d2c2fd844e936f0a2415146358c6a09a24dac289054917ee160833c8bc70a2c00845af867a0d0423b84a28a67015403d44db897a1392202c22303b908c62b585fb0861067e11884050916067c17e85af0bfa178a100c20109b609a429986358b8618dc31a45858c4e16124d9c38b03dd1d660ae81a08eaf1d5c3ac8286936305340848447050d26be25e8456934f03444d380d6935b238c22c88da931b0d8c4c68584935718242d449a9851200424d3c3cd021125d616f89750319269623a845682130534084457b8af6189c2eb49a38512115a4d0c5d90bcd267e2fb862c8afb185c2be45598b9615642eb82de8a67151429945c784d2184430985c6933b179c314c6170c510ace14482c3056517fe31285fe933725d44bb416383da058a2c3c6090b0d1b562a9854f0a9a1b5c24886d48ba317dc2e8499985c6265e4ba818e8acb15942d645618b56157e00685610abd25ae4b582aa932b189c2bd499386c626464c782ae8943154c2a684a0931f172c4c6c6270bc9176630b85d893170a3418282a4931317dc2f549878c1217a24c2c2c308d5260e1b181dd130317ac2fb85b88b3f18942cf497f83ca076a2b9c6250ae525f62a8854f070a13324bdc6090b6d25e600685d90c2e156a4bbc05105c125d62d589738bee17724b8c31b12df0b8c4b6c2af12d725942eb40a380a602dc051496980a600424b3c5ab031d259631385ca8b4f185c2d3496387420dba4b0c31b055d) (ReplayFast.packedGroup 6 0x10be09a89d682bb01640ae400787220f6c217800700121106171843193420d8a217c39107b610bc0058992885f0e441ed896e882f12b424244098976115a203c289138d100e063835e88031d4422e878e87bb009c4b743bf8a1e267c2ee43bd8aba00321dcc0a901210ece2fb857e86eb0e5c157435d8ab600321a2c6090c310bee304862a85cf0abc162c9650b490a16157849904ce1732119c2330b99099e30b860484cb25e4171424b8a5a143a119c6170c0a126a117c1950319082e1c9802903850826287899d06c5080e09a80f883cf16b428785c10c5d070e15781c1801a172c3138556834f189c4de41718a0a140c4cc416f8a5a126a0aec135014904863138602823f0c5417140338a12141c01941018f1e0c6c3bb40ff80a225d207ec2f90336266c0c6402f892a124c01740c98cc619b40468658816b126416f89730c1502be1a489ba81570d44206844e80e3114c055403986ae02f201bc13107ba17d42ce403589760a3c1c2836c806700cc02c854f0a9a05c2019c0b5006e00cc16180350e4a117c38e4035806e0b0c2a7854d0c9a004401c844b05060a1401a80bf0ce202a402a80330e12117c3874039806a00dc01c806f858602d201cc0330dfa117c37c40378aa6154401c803708d500e614182710a9a153c2258285006a02fc3388439068206f408f40378aa615342a7844b05060a1401a80bf0ce20d0c01c855108da0a4401b802f068e07140a386e70a86111c21c8279091e16bc25781650342184436586b10c26080c05786230b1a17cc4e186db077613cc27a84d70b16132c1d983ab0d7a03641ad80fd06ea19ec20180c90d1900e601a8484806f153c2a6864d138100d62a7854d0aa21b9c05a80ff016a15342a780350ce2051c01680370bfa163c2a886e700de1a7c01c867b077e0402037c16d068900de2a6854f016a057401685510dce168c0c1869f041205ba01ac0b5005a153c2a685510dce0a142258283017a00dc01a869f0cf608242a6854f034e1b4c2a886e7077e017c326801100de01c434686b1080e04820d3c54f0a9a19340398010824308bc090415d805e153c2a681c3038a1a7c01b8670823f153c2a686d7005e1ad4249854f0a9a1b5c2a986b5094e022c39140ff8412082c34f80390cf500ce2a7854d0c9a03fc01989c1023d00ce019854f0a9a19341c582d3054502ae1c582a2806700cc055854d0a9e1ac407f864d0aa2111c2208439090a1a8c1c586db099a058c25c84b707561b7c2c181a70dc20d740ae41a787f60b9c0084033834e03fc22584410066069c2a8854f050609e426a81ed0341069e2a6854f01fe01d40b8c64d002102ae14589c1015505760cb874681570a2c055801082a30e8407b412f85160b14150411f88961104189410f896e115a077c28b08ad033e14584bb12c503362b6859c8163171c25840ab80ba02aa056c28b05860a8a055c44b08820c4407f4077858a00f2017c677088215342a9802f01fe192c225801100ba0c42017c6770a9a154c017864b002202b43c9403387160c4a017c54d0aa600bc345854f0dca154437184c70992033a017c6770a9e15342a986e50aa21b8c2258285050609fc13c82710066036403b80c1136219bc33c80ab08fa018c376802f0d3a03fc38784c90d7602c4245870c81630a0c13c87588157112c33b80b108820c4203bc54d0aa600b408786d900ee19e42a786e5081208cc2a886e3077e03ba03bc0b10a9e15342a986e5046610240a186770aa21b8c2a1844b08820a0c13c8687019a1aec08f85930b2a15a42b585bf0c6601dc2918151034e02aa087c54d0aa2154c37183bb0a9e1b9426380b1046610240a186770a86112c220811f0b2616542b4856b0be218cc1bb852305220c3c23e80ff05f61c3a077c143041604040ae811e8163017434d40af84f20a0c0d0847d09162772056c44b08820a0c13c805d034a02ae188848b08f901de264820703cd00ce01985670b2215342a9854f0dca08cc2048143023d00ce2a68553028615443718589006619e41df820b01f900ce2a6855301561aec30e85510dc6153c13f827100661a1c06687350db20eec056820300ee07fc25b84cc815b09fc343873504e215342a885530dc6150c27884d703fe01dc4be85a0806719dc2a685510aa6112c1428283015a19bc0608033006a11ca056c54d0aa2154c37180af0dba0ee42fc85990a9e1b9420481430cee150c0878265040601dc07781030d32105c2188133016202b4376410f8c3a15342a985510dc602bc36e83b90bf216642a786e50812050c33b85430d0e040c27884d900ee03bc34c841708621adc09780b10dd903c60878010815f15342a980ab0d7618742a886e30a8603cc03b82030d0e03340b886d8815717142cc85890a9e15342a986e50466050c33b85510dc6150c22582850506132410386af0cf2100421783b907760ef436e86d90d9a070407880f30d3201dc12582690266021405e866f015602ba0e0c6770aa61534325873501fe0e2c33280108157154c2a6844704fe099c0e080ab0d3a04cc01c869901e20422057c54d0aa615443718401077a1b341dc86dd085e16243578679040e17142cc854f0dca08cc0a186770a861c0407880f30d3201dc125826902660704057869d00721bb2200c54d0aa6154437182070a9e1b9426484008d6f)) (q (ReplayFast.packedGroup 6 0xa2c295c45b0a5515261c8820708ba0be417a87fb0a62228229fc28b0a5722a423a85f889ff0c6c2ac8960888f0c7c0d780b4840f14ac223820708ba014427f831b0b5e0b7c2eb85db12ca261c4b08375016a002401181a906c6059c0b583d50306083c0be86f30de21ebc3d1851d085d13fe295844708ba081c27f8459117212e429f80c7112114fe02884ff0a46066c144824705be0c7c4e88834888f14ac22e820709fe0e3c1c883950b061d0439f805105b6148c0cd853f031602d42d58315063e25cc41a82e10406057422381f50362147229fc7410e7e123c0d481af02ce05ac41a820f02fa1474304452b8a560bbc17c845d040e13fc247805105b614fc2d5861b0912062c0c681a9035e087c0b581f109be12542bb80c50a91148e14485228aef0a24291854900520dd40e185cf130e16da2a4c5570fda18243f9453f851217444c489b506e20d7c00489610a4514ae17c845d040e13fc14483910a4727043fe44ff891e014416185c7056a0e3c18a853f05be175c32380b50352059c0b5817d03e212ae26e84ef08d612361a684b4848f175c2ea85db0bbe191c2ff89870aca0d7c0c58371035205ac0f884dd09be13bc248824709990eee2eb85db0c8e25ec4c3858b09b90c5e17189a106c1081e22e820703360a2418b89c110090c5e22e82070336116423a840705122704403423188b220fa103c2070c5611740288231062e11642ee85af07760f6641e83d7851227421ddc475080e226c41f80c70376059c0b5818303e21f1c011857f09e10c5e11882070c56117402882ef091611642ee83d70bca25941dd8475062d0f5e177848b077611d43e2858d0046172c0e143bb85de122c20387c71136008c2f443178a7e1f1415d8023055908c6103862b08ba0144000862705de116411885e50bce259432385a70bb213fc0c5818d05c206a410f83d502ce05ac0c181f10aee137426f82ad09de14ac15d846b0a3212ac123c521091908c6002800100a214041af836306e20f641eb89b705760b4c2bb82ad0b9a173c2d385d9068a062c0c682df0352091c18a831702ce05ac23381f109ba137c2a483bb0a56148c25386390e9a08c22bbc8b70f7a11d400985768c4f00042db82a10bca0aec4b282ad0c4d177645b88b9045711d420342078c5611740288501058601bc2e382b5062a109431982df01fe175c2ea85df043e191c2ff8565031606a4123816b03e2059c22c817d09ba137c27785490a5611ac255834d096a123423a83370a4208ac20385dd0a321d4c44d81ab07aa081a319c2c30a7d18ae22e838f0722171c313c8b708ea101c22c88b88c4b06cc311c17d02cd188610f853c8c3b007c4164619822a052c095844e8c2f0ecc2d546158c4a0d7a2dbc0050b6e0d7a05ac0510169184e22d88a889030b4c4db40b585be02d42ef84810c2315940c5455d8586157228dc2c30569146628d84510a31182602c815d085e04d41f8809f069e0cea302c1af0315180e17782a48c030ca42e142a986360aa22fec0150ad517e622d845908ae12e445545f780aa048c08945f588b6223a08fc0510b4a175c0c6821f023d17c622d88a08bd7116c419457f92ca191c2bf82ae8bd30bbc2d1444787aa111a2f0c53f05bd177638a85c2823f10bc08f815c8b970b741b145c785860ada2c5c4ef0b1517161c589b68b8726dc15083c10822113a2e0c21f022516fe15d8371136d16ee05b803e8b6f0dc44da456383e2158c0c541e98a3a07a22d7c027063a25b416f45ad84b20a1a2d1c2a1136a0aec1b882ad131e100a2d0c01f0abd16660b58167027214ee10781fe8a3b08942cc41e9897211d428f851d0a76149c143417583d205d40b0459d86aa02fa2ccc227050d165610f818c82e706cc0b981668b27096c09e4591815201b22c7c0290559163606388988b17031c20181d906e2077c268458987aa14f22c1c391072a21a22c0c0c7111d15fe18a84df0a5612a22bcc9c10ff515de1448407138220922bac1f102d515be1c78315057115b64d089768ad700842af45698a0a16aa2b3c1bb02cd158e0d4816a8abb0c5415a455b8376057227ac01f0152004c1ae84f500d9155e02a89a88aab040c069454382ba10bc0d4821f031d150615d853f85de0a820d3c1a709e10936013824c8a7b015409181188a630a2c4e0452f85f20b7a08fc3d5023d093618e82ae8403137c1b1852b07aa147a0a0c24d040100de0a0803686eb00a41ba45298a8a14ba291c5450a6113ce2e084f28a1317042dd45078b8215e2282c5f70aed140e30985e08057188401544ff8c2e180227ac6170ae900ae2b7802a801b155400644f38ac60032278c557001913661448968826305040984133828204ca057c41f015d00e60a7803889ab0f244e144cb805e1b52060c14f018102ee0a780ba817f053c05f42a185120a8205ec14f01790ba614682e8827b052409e44b58aa612d21b5c28f06d50da61478368853f0a2414f42b785160ada15ac28b05690db6147836c86df0a3c1b742ed851a0bb2175c28d05d513262a78528898f15342a044b18aa213fa257c54d0a7d124e2a6853c89170a242c0441983ba11f40c642698b8609a2103c0c706c617942f485eb0c4e18242fb86150bb616e426f84dd05c6076420c8531040e18d2242c1dd031e11f64d585b688e704d4050444790d2) (ReplayFast.packedGroup 6 0x5cc3128489037218ac2a1417388ea0a140388459080e1e2c3c6817902e6057c0b0816702d208f40dc820d050d0a162b1828500e2116c25581790ede05842ae815e895701c40bc8051095616b41c8815f02c2064411e818b0b4a191c24481c7068605a40f88259041a137414384ef089a12d4236455d847a1db42448169038e15722d6c7790ef605e4244815f02c205a40e3823d0abb08342d6428588ea01c416d855d050a18940bc8343037205a42db862b868605e44e3800f02c2057c0ba823d138a0a1c308c443089a052c0a7830d00f90a162ae807108ea014426b8407050a18940bc8343037205a40b0815f047a08344df828703fe05340a484490bf30eac07b45b782c2057c106823d050e16560a68443029611241c680d28adb03d41e383aa8ac706a42aec48900e1150e22d8459122914fe25a8513869a0ad2255c28b05b6146c2e382c3084a0a8c150841109330d2418884d9067d12260bc8166850b1794145806f0a36171c14282c306660e3c2ed82a30542261c1b88411078211642018763089d104e0c8859487d3066c036411f830a0b34237407188ba116c08f83e9114214fc18d80b50352059c0c1816b03e201c414785f908b222ac028841305be175c4b28647070a1222209c45b063602d40d7841310650fa622c811f00e2117429f83e9016a0c6c39f874111720e042b144878c22177a23fc1f103b90fa629f845d00e2047c0d481af08fe116424c831b005e1cfc45c84870702186c4b983e889331304147805105be175c4b28647090e059c0b58457030607c41c1848989820db41b58513071e258426e802309de13343e3448789820a3c45c838102d6115c1b6836b03e2144c1c784dd09de133223fc45905de0be423f84d9048e201a23fc247107d0eee16f84870931047e038845d0a7e047c1dd845b08b202d439d873d091222aa1ddc11f00e2117429f81af08b6116439d873d106622ac23f833506520eea209c28f05f225a43fd43bb8e7a1cec2b683bb0782104a08fc53f023e14fc24780510352059c0b581f10c660b0c2e3851b02fa0e3c18a82df0bae191c2554489862a11fe2a182b4823f157405a407188ba14fc08f80510b6e22cc18d845b114a116446784b9016a06a44d1816703061f04011860305be175c4b282ab057601c205ac051016a11fc2448499031618062b2860c8b6f117429f811f00a2116c45282c3056a0c5430085b70316122405a46018b8e0b0c15a84250e8a1d1c0d78601107116de02885ab12e6116c14288a48a7f1174315845b11521174315853f09820a3c22c845711ba0e042db836c8c6b0e844e982b706960eea315c53f0c4f130414789a48b07008c2c143bb856e081c16583ba8c4325ec1de456d8e761cf4260836d06d60e641dd43e989820fa42b6460984b206f22ffc2130961179619385e1858e0ad229fc11f08ba233429f845b114917760b38467094914fe23a811f0a7d0a161618285056911f60c6847d03b517461fb836c8b970bbc4da45b787021d443a784c10a26133427d83bb059e01c22b1c4c10ac515fe1fb80348af30fdc103456d86da0a7c1ea82ef12ed158e4db83e9936a0db416883e9015515261c080ac8a87130416382cb0776081c1b6839d08270df42274037882600da29fc40708b2233a295c2c3054114961bf836c888f0f541c782068437086c25843bb87be0fa42274285862a1782123c3811369081e260836e823f116c08f42018302059a0f4c56d06c5047e08f8525040e117402881e90402219c22c88ab0972091c450802909fd091e223883300b2219c1ad84d70516091c18a82b9056a0f0c16382cd075e10a405280a103622704060424788b222ac062805105be091c0cd857884031cf439d888f018e08042da85e706c6111c1ea8833085e087c0ee81f102d605a40d881810a39080602885a70bb20b7c1708315063e0f542a1883283d3081c292811f08ba1cf439d8051115211d4312820110ce031414288a10b5e00a4419857f03760f540b3816b041e07a422c88aa8403117410388a90c4a11d4292811f0e7a1cec028888f018e0a1445085af0ac620cc16f81bb0bae176c0b3816b0c8e261c295820f03e2115428e8200850b081c22e853e823f081c17a845d00a214942a488a10b6e0c6c17c87fb023e219c062802906ea264c2e683d50b4e1224310818c823f117410382f50a9222842db831b0e7a0be43fd852500a201544478459091211fc45584b907760b8c1ea811f0046009c3dd8833030604d4217816702d204540d881f51391047e18d8961050a25940d481af023e20ca2dbc45d040e0bd445484750a92228439e873b0a4a18942db8867018a00a422c84890bf222ac2bf83d505ba07a4139818109fa068c0b3846d093a18fa2bfc3631326179418e8833037615d42bf45b785ea117410388a90c4a11d42a488a10e7a1cec2928051111e116424485f9115611541dd856305c60f540f4858d830207d40b44563862a0c742ad88328777177c1dd85650ac515de09481128a93117410382f505f214c43fd4525840e11741c783910a9215dc2f8805105160ae415b831506960b7c22d85db0e761cf44bd84590bf2111c05a88ab0596114441981a9066a059c0b5844f08d207c4292888f099e031c2c5c1df03b115de1c8820708ba15dc2f84583803e20d22bbc20708ba))) (q (q (ReplayFast.packedGroup 6 0x1abc174439b85960e6c15b454d871a0f3406844ad881610441754279855e09e41b143f387e6153425682ec8de30b3415b430787520ada0a3c307068505062a281408163051c05846ed84a207fa1dac04f0769185e026861689970124265444b80aa112a1f4c04907d116be02785ae88430d2421044f5802613d2374c475135d153623c854c8a9f12f42a744a584c6129228ec3c50a391b9e1ea838f06dd10861a582a0868f07f40b54145828a08144dc41c5884212ba058c1c5068e02c2372c05705d51b361c885a286630cc436644df8a5a137a344c0610d111b8e0a4814b022d1b862268443051a0a2418646df89ee11aa2acc4f708d910c621882e0890f0c7c0d78486871306a404f42a9863626dc4da82bb05de15641544143883a0eb2034c143028e01240344387870e0e241a146dd818e275236dc1fd0d591b6601182ae8daf0adc1a582b88c2f185c0c746d385d60d241764311881a0c4207ec04901f9154e00f831f04c912b61a484c1095a1304103855306d91b3623b82ec8bf71b342fd86bd07ae1b4a36ac2c308dd1b4e02286108bf71b342fd46d1872a0822367c72b08b61cba366c045029605241fc811304ee09bc11446cb830600ea364c45f08b61e42363c76308be1d6a362c149029a07f407a46c388b21cba360c46308b61d222fdc051009a1c7a0b8c1710bf505460a4814d02a11afe27b84ce8d7b0144024870a8d771d9c22d87828d7313dc23846218c42077235bc31501410846108816881370d3c04d44a7859a0ad21dac027063a070a10ac455099a134411f8215050d0ec61da843507611296216813c87930f241e082b689270ae425284a708ea124a35ac1f902d51ac61c9835e805f05a412c820d005d1466048857d0b9a0aaa04dc1cb013602f2264c5190a3e12e426446af856a0ae41e1c41d07850c5e1ed83168d5b06ec0b546ab82f2057a354c3db06c51a8e1a4833e885710ac257469d843203d2346c3db088119e60c1816687870f0c0554671863e0b8a2bdc57b012518de0bc84708c6b0ac419e4177829e05340bb803a8c33013427945fb8452044a2f7c75b0b87118c39c45538782154621283428a9f14d4272454d87e60baa28ec4e10bfd138e23a89c68927109c12e84e30925132e0cd83e90ad21932256c40d08220db20e7c08100fa073c05f44ab86fe035c0698217021112860c081f702d100be01784aa890700bc31a444f805e170a225c02f0c3110e6017851c815700bc0554417805e17ea200c02f13910d0e017844e850f00bc14342f1804e0aaa017c02f05070a3403c427987aa0c54176427193120d820dfc47708ad068e1468636833f066c326417187ee0452080c19b01fd01fe348865f00df02240438486806706a4242402f805e0d0c019806f00fe117439e407f88b600ce1a1802f00de17ba017c44b087200bc19e83d7082d00be2a9855108d60aec236854d095a0d0c01784a7094211d40d481bb02ca1144273844b050602fc13c81a30d46040433882710d1a00cc0cb87770e4219dc177807e80671a8c3a08033000e0a143a3410184f20a0c0d186a30202154c2a7854d090e1aa435686ab090605c2080c6a3006611744e640338e820c7438b402f86861a8c01781010066117434e4033805e1a8c33c8100805f0d0c20086a30aa6154423582bb095a0d0c20b8051051209e414181a300661bec3bb8023055617342d3802f138219c2019c41705220d0c01985cd033e11743a0419f868612b42a9855108d60aec155802308ba1bca019c05104f20a0c0d1854f0a9a169c2ec859105c60be417883d5033e087c019851904e200be017818a833f063c0c681bf0996065c0cf46a386861d0c22e877c88e70164239469f844612120b8c1710f2d1a763a1831b0e811a6e02a812301011a6602680908d1b1e540cb87548d17048c06b42098a5a082230bc61701251a1e02b830505d119ee15d86768cf30d0c22e87508cef0c74013896b13b509fe14589a484e30a0c13f827904e21e5c0cb87568ce327740cb819b0e0519be02889970b2119b60bb815e8ccb01444cc448780a2121c16f41e783ce063a331c1ff02d1028e18a80a282e301440b8459180a20b7a172c2e507f513d602385908923011c27a41e987b607a2017c02f0aa6153435484910d591936024818a8c97012411184188c8f0b2c15b83c508d518fe0e684b48c7306f40e481688ba313042e8463383820aaa0e3c173038e01c2315c0a5014216de0e580c08b5b087c2c4423d835215d205ac31b0169071e2478179068612240b4815f02c206a40e3820d04b208f405a81bd050e069418a8149029e014c050458b827206dc05245078a0e177a2b1c49509bd157618f84ef835e02d21ddc1f10b15099e13385d90b4e014418f81af0776062a151c561031905ce277817308b611642d684ef02e601c402882a28a870bbc24cc38313690a8e16d849908b2150c2b184c1051e0e0415181ed0ab916b62bf89228ac7250c1fb8175040e218c1c785ae8abb058423484d08a87116422d82ef05f2150c123855c89330a3c28d85c70586109415182a106f612622aec285102d150e142882889df189c0b944dd83e6030c0ee4285851e27020bac28f13a105ce038828502e61e243c38179091205a412c845912ae05d40b0815f095708f40e3828682e711d4142807105b6) (ReplayFast.packedGroup 6 0x4440c6803d029e052c1b3807b0dfd0d9e01e831183361cba0a8c149029601740a88114850300f436140fd8292052c02c8112819312f4274405f809614ba01ec28101fa00f42258704807b03f401e814902961a1201ec2810e3200f41c680c900be1af418880fd0dc6087c14087390dea06540c685ab0a0a0d9c27a403d807a0db21c6c0c905021d7a1b6c311050217ba188c08d019303f40a4814b00ba0452043c14f02921acc34a80870cd102260a781490296022406483110d4201843414311810e022c34b42d98bf60f544bb82e3062a022207ec28102a203f43ad82890ebe06940a7814b089a2744299870506ce0c440a7876103360b6432f436785f21d8216cc5fb07aa25dc2ef8565031617542b9814f0292053438c84f500de1bd4045869100ee02bc349415187ea0fe430840fd85020f540a4814d0ebe03f402c80f70e3205441c685c282a30e3c14081510e6103f616c875f0e0a0f540a4814b0226087c07e876085b3015403ac14f02961c0403a807c82e301640b84281850217e40a4814b029a1d72041c1a501050a060a681490bf203dc1b68367051e1b8c13b826f0452054432d827d07460b6422684490502115c23a84b508d600d425842d98892053c226814d0d960b6232dc65b0bf10db613b826f0dc60db426082288cb7052c0a6838301a5195606386dd0abe0f542dc874b0dc518de18d873c8bf318dc15386c50bf1194e01387148bf3112421d8149029a17e231bc6370296053406986f906e2077c0638149029a03d407b81f1071e18c231bc7750d7620a4224827d029609dc0a686f901a60e2c25881ef058618da308c149029609dc137883f04520174089430785860c1a01ec14f029a0b4c01e408d834a1aaa044c14f02921844044865300ce195c046865a8ca7053c0a4814b0ca6023432840898292052c032808900c619f2308c65500c6184232ac14f029619840338654905305240a683a901ed1a1602c81148d030c7c0d7816e890f121c39641a5834a09dc14088288c2305240a58685010e1a020d2c28104ee06944d48610907f10ec13b844304de08a41fd86e282e305240a5827704de05c2414c05503491d7607b836501a51cc61ee875c861b1134221830c8dc307b437c407580ea1b84008438d852211240a58443029a1be406981ed0719121e39884870e25112e224843b029211342254825884a0eba3dbc05b014907260b481c902d51ec60bd81b102cd03060e880c08f2f072c0de4241848206820eac35903a90df61be878e84a30834128415582aa076a3cac1b90d6915460fe8168895b12b42a8449d869a127431f4793824205ba3c8c98d01d907560ea80bc8f1f12ec1b641cd84b207341434551878215423c6c40b078210741a143c3878626da2a5c04b05ee0b82289c12302290f0e4da83c306d9108e163851308d51056089842302310ee62be83b8852f031414b40818246020213cc5d30bda09e20a0c41502810f7602783dc8163152c05843f388f20fca175c05d05d51c7602e871c8f0b04b408d40eb81d61e140ec478b88b61f0a3c4c45b11691e1e16684708f0b077c07d80d48f07129c37882cd0306109423883c5075d1df61468479138d1dee0c181688137129c166818301350bae23c82ea8e3b11e438e4547830611c214bc29700520e4c3bd86148a8b07ec0db816a8a1715142a3850a8cc70f6c18d8662853711c40e984b4852f0a6c14b87248ef70a5439f46bf88ee043a286c4b70d7d05860f68160893f25ec17d81db093e1432263c45f1135026e0b3809b007d02fe0e880be83cf14b40f3426384c6131a3bcc45b11b11dde00b87c88edf012434f476b88b61daa3b6c45f100d05e622f883e82c305e40b0456b802e15aa3b5c46311951d8e0d7818e8eb30144310c2230c41125624a850e8eaf0f6c11186648eab117c42f475380a20b8a3a8c3db0aa7013c2a9474f884e12ba290c52107791d163a284e48c7713dc36f847103a61232290c58701d9122625b8488819b033431d448989ee13420afc4f709c900be244817902c200bc0af4493866e06ec24986ac828f11e40a3432d88ee0cb2269c5df12ed127e29081df09a510ae130849f08551d360fa86fc8e97087c0ee47498036200219ac19703150ca619a832906850fb618f893485d70fe417543e380421e8a195c0b700f9051e19583ed07c6051a195c2ed06560baa3a3c0250c311d16274825d08550f7618e83dc8e87060c2b347418446063a39fc0290382163a39ec96b05bd1cde0cd818c8e6b14d428f47258b1e263c3584723807600e40204721804600a43db471d87f20bb2385c0230e151c5e2be80928e2b26441af403383e200ca387c1f702d51c361c882ac8e1700a43d842ab80460af4155464983e61922384c0290e110cee219843f06750abe1c98029055d1c261c989910d61163e1c9858e8e070e44157459d886610f41d643c787420ada174c12301a5051e02b814706860c8c174432b8656051a040c07b0b3a020210bc217078e0422380c14b029e01ea369c0c50cc70e4c014899284db09b413d817d0cc50c0613084e684a3094414341478602051a29dc16b0a76059a129c25104a5154617686d30aa11a760fa869d02d1094e129816a8dfb05fc0b446fb84be04f237cc14d02960342379c39905960ada358c0c50d610cb619686af85da)) (q (ReplayFast.packedGroup 6 0xac2131c42d04c508fe27b84b7099a08fc244442789d2109c273446d80a209921d6c18109fa11b21a9c2a106a61b7c27b8437053505de1d68176885313b4273859d075a10a41e280dc89031174425446988b22312227c425084e12a2226c8d511820c6c45a441b88c21eaa099c41b0265112e46e845f11510f7629383dc8893184c46a444387aa25c221dc4611245066e0cd84f488730fac06e437f87c20dfc1b441fb83f607dc06d4431877206bc3c985a48857008c15e831b0c65108602f801305f202a42ea857307d1105e01180130abd1056091853287970b0c23583cb01590cd6026833487f30e444c943f3802a16820cec19d05f213d2172c435087a0b921eec2250a2d003e0078414875b10dc22283ac87a70314331438187021e3a12bc4e909ce095c3a7437b873a0dec06e435786960d5c0504353936e1b7c1a9814a87a30adc41282b4879b0e0c05640f5820603d2193c333064d0d7e1c8835e87930f541ee43c38a8a072406d43858f86087622c87c682c300740b080170f15058622f816083db06dc35a416182c2005c22d87ea81ab07b41c284bb09a2087406a439f863a13ba1b5c055023501ce0c18072836b013c33840b980a604d405c80db01fa15da05cc053036a02e404f4355873e0d261b7830f86d60ae436b841f08160f2406e42d387a20f34222843d136e0c3a0a3c057028d05c611a81708563107c1a480dc825f1bc4240812f094e0f04208842508420372075c0c30b0e25ec07540bd89ee12dc3a282b10c7501ce0b3828905a6122c01f83550022025403980bc877301343b143a9863a0bc209fc5c7027e146a162c60506420b1417843a3863e0bdc4ed438d88f212e407740c1813e030405243898d6a07e412f80f484ab045412a8118870f0e0c2e8420b818a082a107c1d3041e036a1a0c53508ea128a181c445078a0adc1a0426b84d609d40de40bd839602f214fc2c30a36171c1cd84250646052c06e8303053d0db620f833e86cf0a3c144854d01ad0d0e2c8805112f10cf625d838506d505960b2846e843b08741e9810884ab095409e43318bca1bcc06e839d06660ae2196c37901b903061a780c08653005c00d879c8623192426e422187b6031c111831706c2179c2d38629092a063a098c31111350336110841b044604c40668528864f0c9c06e4313832a00642b0864c8623117c44741db818e076a186c46312150bfe10f811885d7229c17b88c0807b0e0c01e40f1851e12fc0fe83a301f203c41b742d985721b5c20f80dc857f04d407b4287822a08e411440c983fa0ea415c82b702d605a423480c9085613aa140c10301ed05fe0bd817f01b509f625e84750e6904fe161842505420d2409f427783e21012137c4bb070200f2128c28b0cda06143078215859a00fa0f7c45b1195073606380d101a6077c1b8863083830af439241a5818e013c18e868c807b00f41b54199936a26dc177867a807b00f41e14193807a07320c5c03d095905de01e878c82e300f4128402f807a00ba0b1c03d0d5d054601e8328828f00f40a3414f807a0fca0a6c03d0659052e01e8386829300f410a4141807a120a09fc03d089d03f601e8438815700f405540df807a105a06ec03d0685036e01e8286815f0afc17f82a0811b0f6c218405b80b60cc2041c059027618aa03fc02703820bc203ac3910b5d01be144810e80cf0e3c159403d82a200f40a6814b01a60e2c068827d04ee02340f74065863a276a031c2890dd100f6031803d089a110c03a831280c70c3401e4061851a270201ec07f05d60694032876500ce1c1c041806300961d6c01e814f01fa1dc4057876905f2018432f80dd01b6037c03786550e3605c43b340fd80ca1d6c03f814b029a0344262803d0186077c2ca83f70dc6087c23e408380ca03f2033c14f0296020a032c07f05d604fa031c06500c501860a5814d0ce6053c0a6867500c2193a032c14f0292052c032867f00c21962032c14f0292052c03380650ca104fe0d286c902c61b02088c39313a9018e0a7814902961a4433e80630cad03f60cd87688113157c4b3408787720d7203fc0fd0c22022413b826f04521b8c13e81490296044c0a8817100aa1be40f7807f010e006c00981770ded01fe383871100fe05dc37540fd8d8e0226308814b029a0e140694087834a00f406186e307aa021c3b987810e4e0bdc3a384d2810f053c0a58223010e1c6c38f82f70d4a1a243334087844600f406186e30bf60f5421d813f089a00942af835d0b5616e431685d9031a063c20284dd03b6143c0c98199035206bc0a082d90112021c3bf839f067902be00d801902c61cea03fc223007a030c2fd856b0b5616e403dc18f00db08f4202403d807a01b401e86ce80db0a04399838b0b9600f403681510e5901de0ca818a80eb015c03a406d80da0b6c0d2814f029614ca036c07b00ee01b416d81a5007a0a04399814f029211342218713090e11d4203830f00fd01ee03b8051029e052403d86e307aa25dc2ef8565031601641c4407b829e052410f80ff00b21ada03bc03d06221bfa036c27704de01b411486e280db0b6c01e8051034a053c0a4814b029a0f544bb85d50bbe15cc2b2807b022603f402a87130dfe044400c8195031613d403686ef00de022c23186910d261cac03b80ae822300f414087330dc21ca203dc1a5043e) (ReplayFast.packedGroup 6 0x45c10f80e308c6213c3ee881d08422482071c46308c221344918431125103861d089d30736038a04dc0e1013604fc1aa80ef091e0d3416380c3025600941f142c790ee21d44158247844606d618f843082570144279855f06ba0f7c2ef85ab0afa210c45781b507720c7c0d783a307aa087c049880b025a0daa077c0ef025620ac00f84670f5d04ae012802108ce1e8a077c6f3025603bc438412b8de6030c1ef88e101df119c19885e508660d1204dc0e105b60d5404d848f048e026c2478355069a03bc1d9802500421682077c355091e0d34077812b0de60d54111841b09760c9c1a4839d01ba0b1c1f082b48837088c379835503ca108c1a2839d05720f8618a8463110610c44164345868a03720f2c4b10bfe06040b440ef891e0d5402882db0186157c1ef85b901de07921bec463109d026e09f809b06fa119c1d9c46306ff18743d9437d86aa0094010837d08ce0cc4193841a86fb0d343d4409b86fa026a095c4631109026e379837f0256026c1a2437f86621174445437d86aa0144061855f0b720f7c0f283270662118c49341e586fa0794231892a86fb030c0ec846108c607cc49440ef88f603ba1a2c12709550c9e1f0837c81c303841d083270b8e033c098432781c20e842e380cf0b9505be1d086f301c70dfc19340e180a218044188865113e00941aa889d098e226418f81af02de182c30383b30abe0d1404980e101c6137a263c13f111e0cc41f0837d098d18063498355051e04fc4e08463108a23cc47a880d035e1a043008076869b09b43bd86090cf1091e2e3851b073a1a8c19f834d048e086a349c3cd0d260cc41f0837d0b9504ae02a843302560f8412a46b580c62272359c7c1002620022f4c5e909fd1abe15483710e111aae18d84da860b118c18246a9818e047a352c45d129d199600c801d0cc91a8623186128d330164091832a8877118c21d469788ba118c48d427186e209c234ac45d06191a4e23188ee8d2321fc0e388828d1311743d34687870e1f82342c38712591a0e22e846111f5172e23085ca8ceb0a0c33a43c9863e276a19ec31b077d00d601a83c9067919fe2308463121919f62308880874b13041d2442d8b4e10b233dc475134519d622e88f88ce711844a5467188ba118442f466d88c61202334c45d08c2253a333c45d10a9199622e88148cc7118448e4661919e1164465465f818e0314432425184a21c2232dc179106510e602684388cb31e244504657846220ea32ac83300361fb2328c8ad00362022327c0131011193622d883a8c9722e422c88b48c93118c31dc45d1221029e05386988c6b118c22e88ec8c63118c318462d88c618b2318c461122918b622e891e8c571174423462388ba1fc2309c45d0fa90c1623087d88543118c230884c81bf0c1434386e501be0a82308c46108ba24fa307c45d1041171623185c48c0b117447b45fb88ba214a2e2c45d120114de23189028a4b118c2308904888700d4221833c8a23013c18e802709b5124e111849289b70e2c2e289b505760bbc39e4443871e110a223c0c30446005422344cd87b60992253c371047d12760d886228927007c00a823c88cf060c33c82cd094e12742374337866e124c2338566897f15bc3544457805208f2223c02104790f7e111823d80a21d6411e808887970584019c77b006619e21dfc1c3088e09921d2c3df0a490c3e0c1878681df12ec0774301877e1d4a088c0290221052e14484b708ae136c29b85110296133210dc6d5130a0f2c10d40078636001a032c2f500c909461b880eb0b9d085627b84b70b8e085421184a1074a05f40c2814b047d085628d8167093a1b520c2c1fb01b60c040b5411f8c2a16fc0d34097830a129c128811f042a025c0ea427384e6269a067c4bb061e033a1aac4bf06a908ce4b0831b046517e60b3863f0ab117be0fe877a8bcf0bbc15d86368ba311b42b789d486d30e841b445cb88c623c22e1c22305cd0a1e143811a8b43118c3d2459d832a192a2cac89108c6239a2c8c45d0fc510e60d780888823171c28d838f062a1a321a8c0270e050cbe028818e864b0c9419742c1936e0a762c88351053a0b0421c8368865b10441964591881a10441b4457783e21dea176c45105d914fe1c1836883a7074c233853e8aeb0b0c12e454d844610c2220c0c70881129625284288a67116c44b452f88c621da294c01d0e91053602e814c8a1f116c22c845d115513f6231881889df13bc00c80130f7513be3fd80150f3d133e25c8527099d13ae1c8824c839708dc06d4041862a010204ac04f0abd01060d4815c8073010401d8095039600e2274c0c50d190b9e013832105ce0ee226ec31d000d09e6063839104f1134e1c1819887930e3c1e440ed872603b2268c28b1395029602c80a4898b088c42344ad82fe059a251c31f035e1992197c32f01b9125622f88ce891707bc45244078ef222b210cc479080d084610c821088d700643f744058aea101221bc3d504f90a6e028874084bb0a6c23541c589ee057c274825d038910962128634879f06c40fd83c281f307f407c422180a20882189c04906250c0e1e78302810710dc0414487818a1b42241c0c50e7d0b1602682c480ef012c03b42e5851a1afa127c0c703b104ce127813285630b94158415f896e057a216c04d0c090ca600e8328866f0cdc15a42b1881a)))) (q (q (q (ReplayFast.packedGroup 6 0xf62180c023018e230c0288557100a004c20b85ab0602237c1a381a9033e2352180c0c709e6174c46184eb07b10b3e32787c882970b3c0a583d710620e7c44b42cf8506052c4494231804e00a4415414b829608c40ba8073059e0b4601380230f450b3e0288383136a179c4db42a9844614b418042318506052c154886b046201cc01480c30f7e05d441b804d035e021c2ab87fe855308c40ba8837070e03c4464854d118d021e009808684630c840ba883683b301441a185410c6505f602487fe8297052c330814b075e0a0c11880730506230402882a7089a031c3e1802302fa23641eb81d9097a0d1c0fe81c9037a14e4276838f0bd107660ec886e846311a41cf83d70461052e141814b117e0c6c039805107661f020a5c3af09720a0c14482a7018e052c460844d00a205f446c81d910de0d1c0fe89d1039220ec0de81990a720dc4276838f0ca507661c986ae82fb2304144839105520dc438a802713a220ea0a5c073029601c405a81a9079a008c19b83470f91052e06384b9054e1efc011817d0ffe076416884f706a60aec167814b071e168c156830b09aa173c06e848912f60eec21341d9918e0e4416881d905ce136441b41d98f7e008c46386cd06160c2406e821f07e214f20bec023018e012420b80130b5616e430d84f3033e174c0d4816b02ce07c40be81d9074a077c463850d0a4e07ea1d7c28308f601cc1de8661077a26b41e382a7118211343ab83d3000e06a41d743c7878e11a418d875707a606a422c834710e50f1e26189a2877b0a240878289077a22fc465839f13a220e21dec3bd07c2008c1e343e18f7e001c3e443c785120f1c46383cd8636014426d43c784460e4400382e713a220da1dec8c90f960c6c02883b38046136a1d7c86f068e23621d0c5ab07410e961c885630db10e86111818f019f033c1de439d80921cda08fc391023d0b4622282d109f609721c5c89b08b2225a1c0c3f507010dfe02e89a886f7200c1a8c459100d0cde01180290f5d0b7e190835085b30e2c4c542c78b6e11ca056c7a5004a0dfa033c0c709e617b42ef852b015a0bbc1b8840300ce0b7a104c19508f901de09f807683a7270440e4151809e007c2e8407788c60dec03b846108ba05441b580c703a60cdc42541d3892624820a8c28b058d01de22e891b0c5a0dec03b845d06d624840638223041101de1b580c708ce0a2c4e0805108ba20541cc866d00b201dc2d585fd0d22163409a80c1036206dc07e80db024a044a03bc19500a200fc03b818d0352087c0b3820102d6074c323813907e20f9c16c815102ba0eba09cc059085e04e21ccc1af003e0c4a1bdc4670c2508261ed852d041215bc1804095803e02521bcc56909e90306060816686db0f5c42c436b827e0daa1b4c36911d501b62d585b900da0a6a195c6f10ef6138418742ff87aa0bfa029c053081a103c195436b807e0dac01f876a86d718ec452436988c622521b2c45f08c623121aac28b13a10d3e22f8463100d00fe0ba803e827307fc09c811a869b01242b5434b8a5e22121a4c1830f950d160d4847f02d50c462968310867f08440844067862a019a01fc02f079a00fa193c8af0036202a191c3230bc10b2623180ca858323bc2318898856b14cc447403f850600fc04d803f0d2904be061802501ef088c21c409b9146025e22d88c0807f04fc04d8097074a13041a48399073a037416482b5069e060c01f40e380e2229a04dc02f0135025e1aa802f01c6025c1d086f081c7025c071809b813614c415940d581aa007400b87b881ab223c00a87cc812f04fc0978097025e03dc06a8326825f0b0409780f701360cce14283298caa007423542c181ee026c1e682c10f4600743d242c1802a005c4194217842e005400c8798842f1e8c00987ec81ef00bc04d80f7042e04fc433801b050a1fca10bc01d002a0064160812f042e1e6a160c2850fe9085e1c184990d160ba410b82c0848f1ddc45640f7813603dc09f8247111e006c14287f8848f007400c8285101903de07b809b079a091c1948331915e006c142880a86530a1400280030ca207cc1118485035e22a400d8804848f007400c8247050a2072123c285003a006440b8247103503de194854901ed0cb64e087f88653026c142846705650c9e193884b08b22132193c45b0ea90ae631684068097012c3f642a18542118c33e42a190e6117c43341318b9604c210dc2a10cb5038e07183c681ef086c05680f709660ae207bc21b096603da181c50f0606198c453430388be118c46b41b381b606cc256408b80be0be40cf808b07d1079601083de81c3038445741418446128a04dc02f0135025e14580970021026e04d84c106920e741aa84670de605042bf834503ca108a163c4e31239020602a80808223031408842b986f20dea15bc43506050ace19484ee853b0a3c204417786ca05da13dc34b084904de00b842a8257086c2ba848d04f612c207bc2b30a560ccc19680ac81c3118449540cb88ba248204dc0cb0135033e0d4897b0809032e06780e105b60e8415b82b901c60c5436b835506da0cfc1b4813701ee032c08b821f02de04ac457845b11b505be2f5883a825703bc22d88d908622352077c8a9086222b2071c3a1053a1262067c3a1019e0d5415c83150dae0b6c14786f10b8e05bc1b6833f06d204dc07b89c10196) (ReplayFast.packedGroup 6 0x5961ea8135018e01644d4800b04060a040f881dd0b7216d44c485a706c20dc434580c103520cbc0638463052d0416286830281bb04d402c81f113060e3c15f8105064a03743db847306ae0d640b24221891e01644d48009117a2284111824910d2068c45883db0442121c1b88373117622e411fc545093a128411f80da849322f411180591352228406389d1051a1154458805107b60884124837106e622ec45c8347093e06a42d4829a8413012410442ad88c6241a155c45d128108e609a8059085e045411c82530451010648b8913008223aa154c05105520144231834b0556249a154c3db05510aae18d820a85531d5c1ef81110636008c3da422f809208ba128c0090d2e118c22e86350c5a21fc1288920838319e40db877b03060b5c0e0847109f207fa153c30303061ae416a85f8853f1174231881510fe00a418942998b32029214bc90f10221dbc474426780520e4c3c8411b8236100408a417d80a205f212ec25d078a0f4212cc86b10ea071c437424d861e1bc43be851d0ef5092e01d821101b5051e1918147056e0b2c12e42498446079c12581a90c5e05ac284827684671eec3fd8087803e021a118c41f07f5010611180510081081e1ed815080830aa402081e6825702bc095851a81ef22c444988371192119c07b801f0f7d0666057812b853e0c1c1cd812a82bb0b1c0ae413185ee1cf2084c3b50dce0992025c04f009503be15e87c681d7232446d805f1015038e00987fe810f011c04340d9862e02d61b88198806f0e44354400b883a0fec21e83aa801304242248009016a0364005810901d6038c077803700360fdc103838f050a16bc17a8802806f08c407180ef00a20c6c1df8037018615e4142838f0ff20bdc2d740ef87ee081c1c7824d0b9a099c45340e384620144415883101860ccc19e400b81d6036411880b500120424077800b00a204c2005c31b00a2038c0d7800b04460a6c33782930b4a25941d4400b86360144071828f10ee030c00589c1064d038e0d78867111e22bc12c822301c503be1188051106620ac42188310186088c1e5800a81b3042400480b501d6036407782970c9a00de0d780270a02014418d835b0af20e3c173897109fe2584119824905e600da14bc50100a20c6c1ad8833004e06bc1fb8207071e0b9c4b884ff12c208cc12483fd006f173401b871681df042400480b501d6069c18d828f01de27041688051088603c41a7821b05ee0e8c33b85d7057a04843e586810f9103be44788af1066088c07880ee852b116c17b880284b3219c061888e8263110c09840b5816a0a0c04b4251872e0a9a109c7850125062e0c5836e81d705d400440e78abe0e8203cc28f00f1038e173861701ce121203fc0610565002600481090891002608480090915011607188ac80130114004810900fe03ac028845b052e21ba0c9c00f0b2503ae18d8867111e00a41c982af0e12173c1b8857701d501fe0048045021201fc141886b08be23143bd81830cf2084c25086b90ab20aec0c984a70e49084e3bd867904b207fc0e083ad05aa18fa0e0c77b0426151a022c0450212122a0dec8d301a3088c0194045808a17bc004404582120024022831b037a03440d3c1030ef6060c33c81f90f2e00ea03ac29900e9034608182bf071e1d343d8838908be069c06d889b024a07ac06841bd80a2095412888ad0d1a038c4574137809a01243f64045808a031c1418892808b02d40048137008a009c1418893106e04d418081a7826a040c07a81f103f207d43d881cd024a036a09bc01b05061ffc4498123026e231c0bdc10303fa0d1c2a8817b071203d409a81bc826f040c1c885770399011614180450bde231a022c39101d201140268049106e1ffc09a81a70576060c2dd40e989e6174c1c8870d052a185205ac10900ff0a0c451400982121124084807f001202d402882c5026e1f0414b87ae816b0cdc028831b114a219c1c9820b055e25c427f82b30b9a0f5417785a70d36104c29e400b863603ea004c07f016a03a43c582d100a20c6c09b8009001620e4063883081d304d402c80e90f1503ee028863305260d0a074c0510636008c09b82bd055618dc2e682f70bb21d4c1ea81150246200406387f8816b042403f80e9106606bc05a88a681d3014409a80590f76008c18d825501d225c40e183d50a260aca074c38f01f2094203fc1090506228c45f87bf0046005c15e807f106e0164156886b018a0e4c0e0858f09060dc42e780490b0e1ffc09180d301f603a409681a680ff0c84026830b00fd0ab60848283114622fc15683090617031c449430980b204d43df82bd002e008c0d342ad826a0c020d3c2ad034e173c02489870ffe0d8c1ea851286030e3c1c880f9118d0b1632f8895018621b2153c2230621002e0d782bd00160aaa053c1350ada080a005c2c50b9a06442be80a70829002600580090602031c3dc87f9054e20c2180c7c1100220e4153c2bd01520c840d7851884ab16044524251914a0e4445641f78f161eea0a5c31d03b104260a581090506230c14489d109a620f2084c14b113201cc0a588cd0506230c18088cd10e20e4c3e28051054e0c2422084e907aa23841eb883d04a2237c25e88d50842201402a812304aa045421a84a503e207dc08481cc84a30e4c01181f304a20dd2180c14b0f8a0a0c1804309863a)) (q (ReplayFast.packedGroup 6 0x256a01dc13f019500a60248561045d001e02c85e3000e01644d483690082016401d81a3000e26a401480b70d321054177819100a6118c484887d1232088c02880c30065014e46988bf0016088c07f81bb014500a6029846311fe242443e89191026088c0618029003208f2029c8b311a622fc45282c510da088c29484568083001c02c89a906d2068c00380591352016c0208463121221f448c84470fa5010609a8239008206ec2ad879504020304158849d0bee072c34d404180b226a411c83d500b6001c0d180990106014c231890900822462041c08302b9016e00380591352122a005c0091165001e02c85e300b226a4005800700220a3401d805b0b2a1a64177828d00b226a405084630cbe227c432808d1125028647a887911d20314046c39303d1016e2ca805b08c6197c44f88650ff2224c0be839305ee023202dc88f11ea21e440688e9018a0e4c014801900920f6c4ea403b81ba016a003c0070a8a00ec4e08123051a014c14b810480a7042c11c403b800e01644d4800b0076165406a82c103761ab436d80c103e21c2c09680a108c621e440680c500a5028632f88650ff2014e1c980490a4100ee02c89a900161654005848f00b226a431a8008800f002c02c89a90076001c16081bb040212741258135047207b42ad85f701b60ac411b869a800f00ec4e0828d00b226a40058595091e002423188f511e6001c474403b801601644d480ed058200ec2ca80ed00121c2c04e81a908c621e440680c5062500ee02c89a90472020c053800b0b2a07e40fa823907aa04d4076800900b226a404e81a90362036c0928113043e118c47a88f3101a01240f3400b80b2002c008828d01ae00ec05b869900a60ac4050403b81ae0f54005803b01ba151402c87b101c21d0c4d480f9001212843bd80db03e204940bb40d78076151400587b101ae02dc29e8415046e05fa06bc05900761514143813b0016037400887b108aa03843a180c7095e10a40f881fb024a046410f823503ba035c2dc8371131205c406380090d62059206ec13503fa03d201dc00b00b200443d8828d01c21d0c02d83b1022a00ec1ea80990b1608c406e4115928a221c4a3892f072a07cc30f40dd8012031c3bd818303e207fc106816502ee0e4c12086450c82054c31e405b80b2004414681350229002e070805b0016151406e89c102460a3414b810b9382115409181350d3a0d1c0fe86db0bee0f3c12b823509ee0a0206ec3d5018e01644d482b3010603740e081bb0d5a159c06081f102da04b408581e503be093c2dc85b10b3e0714101846302b60654407420391421ef4434834d0ff9071615980c704ce0714231834b0b3a1fd20f2c1bb0402269a0e2c8770fe60cdc02486208383151402c89a9095e03e400480591352057c21d4177818e05941c98267130604b42e041658fee167444640dd80b226a409a869d03fa1b6c1e18125022608d411d850d087601f600488b68017016c1ea80dd13820a34005816500fa02640dd824a80fb2704146812300b2162c03e829882cb031c09a81ed040617dc0f8821f045208d40ee868b04e216e206ec05b01c2031c04180ed01ba22dc4a38823128a16740f981f1014e221a06ec0ed00b60374076816481bb020c05380dd013205761fd843f02b903760fc81f5026a0f5402c83e501ba087c0898125093a036a076c1bb013b084409a80c080b7031c02c89a904720414159805b013a094445e87bd10d20794458409d80b608e408280ed013a01642a289a90472041415980c7093a128406d8125023208d411d850d04e5027602c89a90472041415980c700120cdc35681f1013a077410f8119024a050e31281fa813b16e40be855e80b7016411c810501da1514143813b01c2031c02d84af013a07c40a18171916e251c2ce88228287016c0048059135212740fd8125023205c411d850d08750416091853d04a6096a076c0590472038410881a9037626a407680f98a6e22da076c0c7053e0022070c10500b203b40088455049205dc07c8221091e26a433c81c10352050c0e280e08503035c205836681c3118c292867f01c20c6c3ab40ed849215140bb80f9044203b414089c102460a5e12d800f07f610f4205833f05d10a062478545010612bc02c89a90566031c0af827388c2118c292867f01c21c841ef40ed8492151407c80ed0a7a048c12d40ed849205dc07c822101da06a402c89a909420f3c0928119046a08ec28685250566123c06382a90cfd03b602c8545050e04b424e816b03e21c3c4d480db024a046410f82350476143429280c703ba16cc2c284610e4203b41504231816e014c050c0a102760fea04cc33b046101f612d85f7001e02641fd840d00f9096e114823504e5092e0b582010a761bb412d85f68107107c041421182d614ec12d80c082ff05fc125403b80b21dec0c18679036e0a1c0ff8099042200ea128c46311fa241c43d84470f9d05de07c8249020a123c2a283ef095e01640af89a90605057e11f817702bd0416124854500b226a424e84a101b6049408c82350476041204ec16b08520274176424980b226a407c82210b8a123c0b2c05913520942060c059018103e611081a301f1045611c800b050103e609a848f00b212742c681ed01b604940898115043e08d411b816502f603e41d383fb087e0cec206869b02b9) (ReplayFast.packedGroup 6 0xea015c0210086002c04c802b08ba24cc231845d08c2164400a801f07b6013c04a84f304ca1b742d585ed0bbe0c644e782e1076e0ffc1bb85f30a06012417e409992621f7c00a801f009a088c045c55f054616e40aa407780e623fa034c07311f9016625d818b0f1d015e02680d0808700841bf85c48083013434f403b80e60ab2015c02100160aaa010c05706d600ec010802b08ce04fc23188490f4a01dc22380c9105900ae01d802100c2010c191814d018e085c05d8623044606542ce8049005208240f885ab0b5207840f1816b039218e428282fb04d60684122825304c2097c034850b0d1e1a9c32e80e50266166c2cb802b016609a2010c03b007e002c42d804108ce215c3d6805100ee0054064882f0042019c1be404186fa0104045403b86d6002c01d804d018e016400a801f07e60e8202cc00b013200ec233804d08c6031c14580a100ee0f6c20884d700b2174400880550565028609f87d08077118c01d409980160264231814d007e029405080c3018e222409589128143088c021814d009a02840f8816b0352063c2d583f3027e1f5a052c14d124e146c0458461017a257a050c223009a077420c85b9032e0fcc3f4409988c6010c026803f0132088c1dc85ab01420294064813f0fa621f406183f2814b00fc04586488143026411183b90b5225ec2d281210b56010c19181af029a013406381db03ba0fcc4bf81e103c607c40b58169039218e41358181017e09141298261014204fc3ec84f7096e0612050c08b0fb614b422e8497016219aa04cc09908ba2484020c21500810266164808b8646053401f82c3025609b41e884b50c8d010e01f832b0de2060c3bd82cd0f0603cc021846f00c2075202cc0ad01921f6a005c00b00b20ad402c800b027e224202cc00b0c0a002c02bc13f0c69002e02b800b00b2022c04c822b0cb1026e25c83dc813320d445b88b10aba22d2045c05900ae192a02cc05700b217ea041c26f0b89016602c80570aae171202dc2250365016602c80570b89016602b860f00b2002c02b868500e61a1c144805b070e24cc04c842080b7189c374805a80b3015c2e280c700ae016422e882108ba08ac03987e3073224f202cc0570c21002e02b800b0efa22e41bf80588017002c02bc0570106022c09f816e811719b4338821500ee199a041c05701421df410d405786d604fc02b84670516031c0418303097207dc04d89c1003e01341598095001a13cc2d585730bbe022c14a83c904fe1122045c7fb0116229a041c13f00ae119c04180a50516138c34b40a5851611842318923121a1ba403b4083818e01340d780830d42005400f83f3087216ac10f833500aa02941864083818e117423187d50732205202bc057010600fc452838d0929020e02b803f0105015e02b824d029a1df42258061035e031c057871d062a117c11940af835e1f1c4038087062a1c7202bc24d018e053423c80af08c202dc02b814702c502de3be814d08760e6427e40af8efa0c12053c5b90b560d1419740a5803e013c1ae857d0aa60c7c1ea82128147038c3df40a1815e053401f847913460b0c2e3851b033212f412e409987da2142014c0190051001e0ba8006810b189c004400786aa001a02cc45f1141002e3be8610800f0214005800700b2026403186488133021400580590346118c003809907ae027648b81c7122102660038909045619ca042c00b000e01640d1808500c602741814085917e001c4688071838e232a02dc93900e224ca005c05900161924042845d06d9016602c81a3000e016c04c80a10d06225c04f84bd0cf617d2050c22b013a18d404fc897038e227204ec4b908ea159c35681bb0a8a1b6c1a08535041e057c293851481330274449405b80b2016c1eb863480b70024448405980b6026402c88b5135217c204cc3d70b89023611280fd03f61bf202dc08d0346001c04c81bb0ace11d402d84bd0db60d0429a84a913461ba423283390a9e13441e0823f0605016e04e805b0376080402c86ad0ace027c0e8811b07aa029418a84630da6028433c80ec814313640508690813b118422e86950456253a04cc007013212742a284a101b60f5c18184f703d6133a04cc1a3011a001c04c8073018e1a540288033043e03041ea80a2813312740d1808d000e016404e81a9036e02640f88169030203f406d80b709b204a40538118816f12740038169030203f41eb80b90d29026600381a3011a02740d480c7016e0144242821f07ae02e431680510b12026205cc0b90c59030602c811913ae049c13181250992114c4e840b980a2031c04c83d5085e0a7a05bc1a3011a0f5c34a409d893a05ac100809d01fa136409c80a787aa1a5402880a38c5a02661c8844106361a5a02dc1bb00b5023600481bb000e11d42b3849d011a274422a80990a8a1b6c1a0853508ca139422784d1078205241814099800e068c004808d037619e4247809902c2091c4518173114d026600381a3001202344e884550132127435681f10376080407e813907aa028412c83b1072604443218189130502860dd82010f2a02e204cc1bb0cf212741008567018e0acc0be80990db60d0429a833708ca1394279838f0bda03f421b8362813319e404e408d837619e414484d90dd20272041c77d0c61016e09a859880a71df41814049844608ba020c46108ba))) (q (q (ReplayFast.packedGroup 6 0x159401082cf00de0872007c00f001900561c880b50e29003e0058001001208ac007801306f5003e0058001001208ac1c2400d80160004006831d001e00543e088010842232a00ac00b063a013c0138001018e0d742ec82db099a03aa007c00b001a0a240008009091e003c06386e911a205cc465400f80160034027802700020d742ec800f100200e4465400f8016009c006804f09e225940008009063a13ac031800f101210843e4400f80160004004806311b1003600580270002003414188c9117e031c00f400d8016009c000800906fe22fc3ff8047006e018c4634001807e000400a8634800300041428017002a1992000c283002e00740028003001a002c0008015001e034448c400f803a0064002800300560c7400783db05c6176c4bd82770ef5003e40e81d3024619e4019821f0a7a17dc00783fb0df6102c2aa402b803a001400180d1121d0006005800d002e0a0c00a86650086000401589c080031a54332801d013a0c740028003000205640ab862d08fa16b41fc40438016003400b8283002a0a9c34a8649003a010c48f839f1249010e27585cd02ae10b434b402b82461dec25085ef0056064c2fb403f802a19b200bc463002d00ae113805a802f005400b84808053040c0ff4017802a18d400b800b002a0034014846308ba00ac01f80c310fe0a1408187950e9a06cc13a8048807f00ac22e890b004e0f7c313892080571174485802b0186069c43f4039863a017a015c303097601a2014c079002f005431a800b004e005400680290d2a1924028831d018e00cc073801708da070c10f82c90d2e0f541c8827d057100a600a800d05b6019c1648649009a088c06380328047040c01c401580e6003601180150d1200340118015003a184a006c00b00520c7401180150006000426d800c8053008c00c8015001a117401f87e48047008c3158029004618d2014c00b00561444014402b804619d2010c5d30bda0082014c683004700ac22e84631096010c13780290056002c344802300ae014422e885910c21314063808a80af00a4021802b08ba0144115800b0d12008c355885c805300ac021802908ba118c02b826f1091015e1c0884a805300ac021800b08ba118c425845d10aa11743be88590f4e008c063828910c2088c01489c10fe100ae021800b00ae00d40154069863a013c01381088057010c02b84bb001609bc34a805d029e0fd4015836f071e0b242e1869680af010c005805700d214443244069863a009c063846d07b601a41648027063a031c301834280d3009c06386190ba613ac18e846d07aa005c026808b043e076434b827d0c59015e02b80c708ba1924063837f1291015e0058057004e013404582230592019e029869480af002c02680270086015c22e808b044625543be894880af009c30c804d002e1174045822300ae25644a8805d05ca11dc13c895c80af08ac10c894c808719c4021800b00ae134c1814057850619a2021c6710606002c141805708c2031c14487e71382010a02bc46100160a0c013814b0d49012e027831d0999010e4a5882712a60c74021400d88c2003201fc2d90f4100ae14681be804b11dc14e40218e1a16fc1af4017804e031c02684f1132a186430685d3064206bc21c82df0416126c0668092801b11743f5400b801600840068891117a20d400b804d044600940028032804b002c010800d106a005c01588bd11220094434879502061d340d98275007e031c45982850093060c391403f9122015c45e40258186009400f402b850622c445e8891044601f40d784a3063e06d41ed866f117622cc177817b050a126443487fd1142006c0974017801a00843de802b002e004c29188a080570084005800d117a224411187bd0b0620d400f80c711660a3c4e087fd050622c401588a105ee22d401ec39d0ad2066a015c00b0042003444888bd106a1ef42c1801f0506031c459828f13821ff405480c310d203c44d4803d070611444da89b705de00ac29f83eb021a02ac16980d2805700340058021117a22441118835117622c40da807d04f617740d484cb1169007e111804d00910036010800b051600fc006889f1062225400f846711261ee41ed802b13821fe4054813f111e0bdc2a585d50ae60fa444b402b8f72004c196401f8042003402e89a905690036298846700420034035814d06d6031c034804b003e000c01580a2803f007c063820700ce1ffa035c06b018e0daa035c00d0042002c141836b00d2012c03588051186004c103404b809620da035c06b01460f6c0a0406b8ea203da034c7bf0097012c015c02b00d9019e02380e68093033c044400d807e0084005884311a6202c3e580c7008e004c00f855f009223840a6800d11910126023803f11a6031c009801f0abe16ac0d7819f11b500ae1ed8973131212fc171400d814e054410f800d030e124401582f7115d00ae033836a801b0f5400f800d0ae613c44ca80a9010e023c16e812d00d6047408b402180421814010802b0bf5010e02f8507033900ae015802101061842015c0210056031c021846300ed010e010802b018e002c49d87e108c2118c49b88ff054a155c177881f009206541bc403b93820154091803b0a7a003c1fd843f081a073a01dc253045208dc13a80808057010c010802b0076118c034804f01a100ee01580210016) (ReplayFast.packedGroup 5 0x540b080d10022000400680190662003a00ac005000622bc111828500660aca008c00100320a0c007800d0016004400a8017001e0a141118283001a002c000845b012e19e40d4831d0cde0bac4014017802e0c7404b401784460134013801708be0a4c17885c90b9a173c2b885a70c5225ec0c7818d0a1606a40d681ab02ce05ac0b681f103ae08b400d8031040a16f40a2401b8f7e00d43e34017809a009c22d8017006a230200bc45f06ca03bc39e401580220a3c451831d044627043fd8015114d00461478027115e2324026831d002e00b4142880b05ee0d0c1a480c30cf221dc0118010802f0a3c3e582bd138204c4405400f8032000400e800f000600140b081bd00020064141801d001e006c0b080050006002c004877b0cf207c40d481b9002e17bc00f831d008221dc40583930066015409182ff0881007e02088c8802f006c014831d00ea1d5c472400f803a000400c800b003e00ac00780c7058a234c45f8347063a088c0d4866f05ee17bc01d8800801f009c00b800e8057000400f801d001600dc013802b117e0c7407d401f803a000400f8037818e07ba00fc00b0002007400c8027006e007c4694037801211dc1468027006e043c22f801f11c500de0048477004e017430c8279003e239200ec0010032003400588af04aa229400e8003006e228c18e81a509ba0f6c1c988ad05c6219c1a385df0352159414d4037801600040068019003a000c4578223006601fa00ec02700390086013804a803b007c4574019801600040048627001600040068053003222fc00480710042234200cc00b0002002423a8019006e058400d877b0cf218940dc8039097a14d400e85ef03f6023428f851707e2090c09e811300aa1db201cc00b000200340298019006e058400d80090cf206e40d4877b0006031c0138029063a00cc10f80750ca223642fb8065025a15ea014c1f1118e1ffc1c88123039a041c01440378032031c0058001001a014c00480210057005c01388c7009a03a200cc00b00020034004801900430c0c00ec535097a11d427b809b0286139a00cc053008a228a00bc31d004e03ea006c0730019005617c8100801b0054142800c802b0a0c00a800d0016000426987bf11921ffc46082230a8600f200ac00d001600040424013863a009c00a400f803e2322006c5570016000400686b3001e005c051831d003a004c40581a509ba0e4c16780190fe5007618e87cb034a13741c982cf0f5e00661a381a90ead005e0058001001211dc0028003004e005c405880300320b3c03783508033088c01085650a1201ea00bc00b0002002423b800500261f2c3e18223073a)) (q (ReplayFast.packedGroup 3 0x27a001c001000619340008003106601cc0068003000220cc14489c1042d003600080031066003441c826f0cad003603980c705120004001800d106e002c00482d100a20f7c42186e9023e2102006c003001a003c0308328801f0004001800d0016002423b80df00e6085a006c00b0002002423b8003001a0a4400788430022005c41c805d0029005e0008223018e018409b80328023000c000800b00120034148847700ba004400ac3f500b2086a008c0030002002c007884305a220e406380e700c204da007c001001600340048477051a000c4e38178801b000c000837f1065000e00880050006000400c800f001a) (q (ReplayFast.packedGroup 2 0x2c0048025071500160008003056a00040018831009a2254005837f11260c740068005001e036444f400f80160004001883106fe224c0068005112a002400986b4801b225418e804d004e003444f802107b613741628753113a155c0fe83470bae1fe40d489950126024409680a901ea1ee2006c00900c6) (ReplayFast.packedGroup 1 0x2f000e000400185330002000c004800b1062001444784d3112500260008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17438 : (runProg 6 (evenMask 217) (s17438,get4 s17438 0) p17438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s17438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6952,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1414 32),(R u48 Z2360 48),Z3813⟩,⟨⟨(R Z298 u66 66),Z7359,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1655 96),(R u50 Z2747 50),Z5065⟩,⟨⟨(R Z591 u10 10),(R Z7736 u118 118),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1954,Z3105,Z6040⟩,⟨(R u116 (R u83 Z1024 83) 116),Z2170,Z3393,Z6626⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7004 u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1477 21),(R u112 Z2430 112),Z3861⟩,⟨⟨(R Z348 u67 67),Z7522,(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1761 u66 66) u114 114),(R Z2834 u115 115),Z5422⟩,⟨⟨(R Z697 u10 10),(R Z7762 u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1996,Z3158,(R Z6152 u118 118)⟩,⟨(R Z1142 u85 85),Z2230,Z3510,(R Z6726 u118 118)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z7093,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1559 96),(R u112 Z2479 112),Z4348⟩,⟨⟨Z405,(R Z7541 u118 118),Z405,Z405⟩,Z1846,(R u113 Z2936 113),Z5686⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7790 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2028,Z3262,Z6368⟩,⟨(R u32 Z1218 32),(R u112 Z2269 112),Z3613,Z6799⟩⟩,⟨⟨⟨Z261,(R Z7166 u118 118),Z261,Z261⟩,(R u96 Z1607 96),(R u50 (R u49 Z2531 49) 50),Z4805⟩,⟨⟨Z524,Z7563,Z524,Z524⟩,(R (R Z1896 u33 33) u53 53),Z3035,Z5868⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z2108 u33 33) u57 57),Z3326,(R (R Z6514 u89 89) u118 118)⟩,⟨Z1309,(R u77 Z2328 77),Z3675,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1431 32),(R u48 Z2364 48),Z3823⟩,⟨⟨Z309,Z7379,Z309,Z309⟩,(R u113 (R u65 Z1695 65) 113),(R u50 Z2753 50),Z5139⟩,⟨⟨Z616,Z7741,Z616,Z616⟩,Z1963,Z3121,Z6064⟩,⟨(R u21 Z1056 21),Z2179,Z3433,Z6640⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1514 u85 85) u89 89),(R u112 Z2434 112),Z3869⟩,⟨⟨Z354,Z7527,Z354,Z354⟩,(R (R Z1786 u33 33) u51 51),(R Z2839 u115 115),Z5484⟩,⟨⟨(R u77 Z705 77),Z7766,(R u77 Z705 77),(R u77 Z705 77)⟩,Z2010,(R Z3210 u118 118),Z6238⟩,⟨Z1148,Z2235,Z3522,Z6744⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z7129,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u32 Z1576 32),(R u112 Z2483 112),Z4620⟩,⟨⟨(R u74 Z497 74),Z7545,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1851,Z2959,Z5706⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7798 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),(R u48 (R u32 Z3283 32) 48),(R Z6382 u118 118)⟩,⟨(R u96 Z1232 96),(R u112 Z2279 112),Z3642,Z6804⟩⟩,⟨⟨⟨Z268,Z7311,Z268,Z268⟩,(R u32 Z1642 32),(R u116 Z2674 116),Z4853⟩,⟨⟨Z534,(R Z7689 u89 89),Z534,Z534⟩,Z1920,(R Z3049 u115 115),(R Z5934 u118 118)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z2131 u73 73),Z3333,(R Z6550 u118 118)⟩,⟨Z1348,Z2333,Z3703,(R Z6874 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z6993,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u96 Z1445 96),(R u112 Z2385 112),Z3829⟩,⟨⟨Z323,(R Z7513 u89 89),Z323,Z323⟩,Z1712,Z2796,Z5213⟩,⟨⟨(R u77 Z664 77),(R Z7749 u118 118),(R u77 Z664 77),(R u77 Z664 77)⟩,(R Z1974 u118 118),Z3133,Z6098⟩,⟨Z1095,Z2203,Z3452,(R Z6678 u118 118)⟩⟩,⟨⟨⟨Z165,(R Z7084 u89 89),Z165,Z165⟩,(R u32 Z1534 32),(R u48 Z2471 48),Z3875⟩,⟨⟨Z360,Z7531,Z360,Z360⟩,Z1796,(R Z2866 u52 52),Z5508⟩,⟨⟨(R Z747 u13 13),Z7775,(R Z747 u13 13),(R Z747 u13 13)⟩,Z2019,Z3235,Z6278⟩,⟨(R u83 Z1180 83),Z2239,Z3553,(R Z6768 u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z7138,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R u96 Z1599 96),(R u113 Z2515 113),Z4751⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z7550,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u116 Z1858 116),(R Z2996 u114 114),Z5815⟩,⟨⟨Z883,(R Z7811 u118 118),Z883,Z883⟩,(R u112 Z2067 112),(R u112 (R u96 Z3309 96) 112),Z6388⟩,⟨(R u96 Z1244 96),(R u112 Z2286 112),Z3649,Z6840⟩⟩,⟨⟨⟨Z276,Z7316,Z276,Z276⟩,(R u96 Z1647 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4903⟩,⟨⟨Z545,(R Z7694 u89 89),Z545,Z545⟩,Z1927,Z3075,Z5974⟩,⟨(R Z1015 u52 52),Z2136,Z3351,Z6558⟩,⟨Z1360,(R u77 Z2337 77),Z3710,(R Z6896 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6998,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1456 96),(R u48 Z2409 48),Z3855⟩,⟨⟨Z334,(R Z7518 u89 89),Z334,Z334⟩,(R u50 Z1731 50),(R (R Z2810 u51 51) u53 53),Z5309⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z7753,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,Z1981,Z3154,(R Z6126 u89 89)⟩,⟨(R u21 Z1103 21),Z2217,Z3462,Z6713⟩⟩,⟨⟨⟨Z187,Z7088,Z187,Z187⟩,(R u96 Z1548 96),(R u112 Z2475 112),Z3885⟩,⟨⟨Z382,Z7536,Z382,Z382⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2924 113),Z5624⟩,⟨⟨(R u77 Z764 77),Z7780,(R u77 Z764 77),(R u77 Z764 77)⟩,Z2023,Z3250,(R Z6358 u89 89)⟩,⟨(R u83 Z1192 83),(R u48 Z2248 48),Z3560,(R Z6795 u89 89)⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z7153 u118 118),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,(R u96 Z1603 96),(R u50 (R u49 Z2527 49) 50),Z4775⟩,⟨⟨Z512,(R Z7559 u118 118),Z512,Z512⟩,Z1866,Z3009,Z5849⟩,⟨⟨(R u50 Z903 50),(R Z7845 u118 118),(R u50 Z903 50),(R u50 Z903 50)⟩,(R u112 Z2076 112),Z3320,Z6400⟩,⟨(R (R Z1278 u17 17) u57 57),Z2306,Z3665,Z6845⟩⟩,⟨⟨⟨Z293,(R Z7343 u89 89),Z293,Z293⟩,(R u96 Z1651 96),(R u113 Z2724 113),Z5053⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7707 u89 89) u118 118),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1934,(R u116 Z3086 116),Z5992⟩,⟨(R u116 (R u83 Z1019 83) 116),Z2164,Z3380,Z6586⟩,⟨(R u83 Z1403 83),(R u77 Z2341 77),Z3759,(R Z6948 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6954 u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1420 32),(R u48 Z2361 48),Z3820⟩,⟨⟨(R Z299 u66 66),Z7360,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1656 96),Z2748,Z5106⟩,⟨⟨(R u74 Z593 74),Z7737,(R u74 Z593 74),(R u74 Z593 74)⟩,Z1955,Z3108,Z6048⟩,⟨(R u116 (R u83 Z1025 83) 116),(R u74 Z2171 74),Z3394,(R Z6634 u118 118)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7005,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1484 21),(R u112 Z2431 112),Z3862⟩,⟨⟨(R Z349 u67 67),Z7523,(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1762 u66 66) u114 114),(R Z2835 u115 115),Z5453⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z7763,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,Z2004,Z3184,Z6156⟩,⟨(R (R Z1143 u85 85) u118 118),Z2231,Z3514,Z6734⟩⟩,⟨⟨⟨(R Z193 u66 66),Z7094,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1561 96),(R u112 Z2480 112),Z4400⟩,⟨⟨(R u1 Z420 1),Z7542,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u116 Z1847 116),(R Z2942 u89 89),Z5692⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7791,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2038 48),Z3264,Z6372⟩,⟨(R u32 Z1219 32),(R u112 Z2273 112),Z3614,(R Z6801 u118 118)⟩⟩,⟨⟨⟨Z262,Z7167,Z262,Z262⟩,(R u96 Z1608 96),(R u50 (R u49 Z2532 49) 50),Z4817⟩,⟨⟨Z525,Z7565,Z525,Z525⟩,(R (R Z1897 u33 33) u53 53),Z3044,Z5870⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z2109 u33 33) u57 57),Z3327,(R Z6522 u89 89)⟩,⟨Z1312,Z2329,Z3677,(R Z6851 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6958,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u32 Z1432 32),(R u112 Z2375 112),Z3824⟩,⟨⟨Z310,(R Z7388 u118 118),Z310,Z310⟩,(R u113 (R u65 Z1701 65) 113),Z2754,Z5189⟩,⟨⟨(R u77 Z648 77),(R Z7743 u118 118),(R u77 Z648 77),(R u77 Z648 77)⟩,Z1968,(R (R Z3127 u53 53) u57 57),Z6070⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u74 Z2182 74),Z3434,Z6642⟩⟩,⟨⟨⟨(R Z113 u19 19),Z7054,(R Z113 u19 19),(R Z113 u19 19)⟩,(R u32 Z1523 32),(R u112 Z2435 112),Z3870⟩,⟨⟨Z356,Z7528,Z356,Z356⟩,(R (R Z1788 u33 33) u51 51),Z2840,Z5486⟩,⟨⟨(R u77 Z706 77),Z7767,(R u77 Z706 77),(R u77 Z706 77)⟩,Z2014,Z3211,Z6254⟩,⟨(R u21 Z1151 21),Z2236,Z3524,Z6745⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7132 u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1578 32),(R u112 Z2484 112),Z4720⟩,⟨⟨(R u74 Z498 74),(R Z7547 u118 118),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u116 Z1852 116),Z2962,Z5707⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7800,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),(R u48 (R u32 Z3284 32) 48),(R Z6384 u118 118)⟩,⟨(R u96 Z1235 96),(R u112 Z2280 112),Z3644,Z6805⟩⟩,⟨⟨⟨Z269,Z7312,Z269,Z269⟩,(R u96 Z1643 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4858⟩,⟨⟨Z536,(R Z7690 u89 89),Z536,Z536⟩,Z1922,(R Z3050 u115 115),Z5954⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z2133 u73 73),Z3337,(R Z6552 u118 118)⟩,⟨(R u74 Z1352 74),(R u77 Z2334 77),Z3704,(R Z6875 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6994,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1446 96),(R u48 Z2405 48),Z3830⟩,⟨⟨Z326,(R Z7514 u89 89),Z326,Z326⟩,(R u50 Z1724 50),Z2797,Z5214⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z7750,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,(R Z1976 u118 118),Z3139,Z6106⟩,⟨(R u21 Z1098 21),Z2204,Z3454,(R Z6680 u118 118)⟩⟩,⟨⟨⟨Z184,Z7085,Z184,Z184⟩,(R u32 Z1535 32),(R u112 Z2472 112),Z3878⟩,⟨⟨Z365,Z7532,Z365,Z365⟩,(R Z1812 u115 115),(R u116 Z2872 116),Z5536⟩,⟨⟨Z749,(R Z7777 u118 118),Z749,Z749⟩,Z2020,Z3236,Z6282⟩,⟨(R u83 Z1181 83),Z2240,Z3555,Z6769⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7140 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1600 96),(R u113 Z2516 113),Z4754⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z7551,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u116 Z1860 116),(R Z2997 u114 114),Z5816⟩,⟨⟨Z894,(R Z7824 u118 118),Z894,Z894⟩,(R u112 Z2070 112),(R u112 (R u96 Z3310 96) 112),Z6389⟩,⟨(R u96 Z1245 96),(R u112 Z2287 112),Z3651,Z6841⟩⟩,⟨⟨⟨Z277,Z7317,Z277,Z277⟩,(R u96 Z1648 96),(R u116 (R Z2680 u114 114) 116),Z4912⟩,⟨⟨Z548,(R Z7695 u89 89),Z548,Z548⟩,Z1929,(R Z3077 u52 52),Z5976⟩,⟨(R u83 Z1016 83),Z2144,Z3372,Z6566⟩,⟨Z1376,Z2338,Z3712,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6999,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1457 96),(R u48 Z2411 48),Z3856⟩,⟨⟨Z336,(R Z7519 u89 89),Z336,Z336⟩,(R u50 Z1732 50),(R (R Z2813 u51 51) u53 53),Z5362⟩,⟨⟨(R u77 (R Z670 u73 73) 77),(R Z7759 u118 118),(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,Z1989,Z3155,Z6130⟩,⟨(R u21 Z1105 21),Z2224,Z3463,Z6715⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7090 u118 118),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1549 96),(R u112 Z2476 112),Z3886⟩,⟨⟨Z401,Z7537,Z401,Z401⟩,Z1818,(R u113 Z2927 113),Z5649⟩,⟨⟨(R u77 Z765 77),Z7781,(R u77 Z765 77),(R u77 Z765 77)⟩,Z2024,Z3252,Z6362⟩,⟨(R u83 Z1193 83),(R u48 Z2254 48),Z3561,Z6796⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7157,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1604 96),(R u50 (R u49 Z2528 49) 50),Z4799⟩,⟨⟨Z517,(R Z7560 u118 118),Z517,Z517⟩,Z1871,Z3018,Z5852⟩,⟨⟨(R Z904 u17 17),(R Z7847 u118 118),(R Z904 u17 17),(R Z904 u17 17)⟩,Z2083,Z3321,(R Z6494 u89 89)⟩,⟨(R (R Z1279 u17 17) u57 57),Z2312,Z3666,Z6846⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7353,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1652 96),(R (R Z2731 u85 85) u118 118),Z5056⟩,⟨⟨Z565,(R (R Z7724 u89 89) u118 118),Z565,Z565⟩,Z1943,(R u116 Z3092 116),(R Z6012 u118 118)⟩,⟨(R u83 Z1021 83),Z2167,Z3384,Z6588⟩,⟨(R u83 Z1404 83),Z2342,Z3762,Z6949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1425 32),(R u48 Z2362 48),Z3821⟩,⟨⟨Z300,Z7361,Z300,Z300⟩,(R u96 Z1657 96),Z2749,Z5107⟩,⟨⟨(R u74 Z595 74),Z7738,(R u74 Z595 74),(R u74 Z595 74)⟩,Z1957,Z3109,(R Z6058 u89 89)⟩,⟨(R u116 Z1031 116),(R u74 Z2172 74),Z3424,(R Z6636 u118 118)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u77 Z1502 77),(R u112 Z2432 112),Z3866⟩,⟨⟨(R Z352 u67 67),Z7524,(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1763 u66 66) u114 114),(R Z2836 u115 115),Z5455⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z7764,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,Z2007,Z3190,Z6160⟩,⟨(R (R Z1145 u85 85) u118 118),Z2232,Z3519,Z6738⟩⟩,⟨⟨⟨Z194,(R Z7118 u89 89),Z194,Z194⟩,Z1572,(R u112 Z2481 112),Z4448⟩,⟨⟨(R u1 Z421 1),Z7543,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1848,Z2946,Z5697⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7792,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2044 48),(R u48 (R u32 Z3274 32) 48),Z6374⟩,⟨(R u32 Z1221 32),(R u112 Z2274 112),Z3615,Z6802⟩⟩,⟨⟨⟨Z263,(R Z7309 u89 89),Z263,Z263⟩,(R u32 Z1628 32),(R u116 Z2672 116),Z4848⟩,⟨⟨Z529,Z7566,Z529,Z529⟩,Z1899,(R Z3046 u115 115),Z5871⟩,⟨(R u83 Z967 83),Z2110,Z3328,Z6538⟩,⟨Z1316,(R u77 Z2330 77),Z3699,(R Z6858 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6982 u89 89),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u96 Z1440 96),(R u112 Z2376 112),Z3825⟩,⟨⟨Z320,Z7394,Z320,Z320⟩,(R u113 (R u65 Z1704 65) 113),(R Z2758 u53 53),Z5192⟩,⟨⟨(R u77 Z653 77),Z7745,(R u77 Z653 77),(R u77 Z653 77)⟩,(R Z1971 u118 118),(R (R Z3130 u53 53) u57 57),(R Z6084 u118 118)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z2183,Z3436,Z6644⟩⟩,⟨⟨⟨Z141,Z7058,Z141,Z141⟩,(R u32 Z1530 32),(R u112 Z2437 112),Z3871⟩,⟨⟨Z357,Z7529,Z357,Z357⟩,(R (R Z1789 u33 33) u51 51),(R Z2862 u52 52),Z5487⟩,⟨⟨Z724,Z7769,Z724,Z724⟩,Z2015,Z3222,Z6262⟩,⟨(R u21 Z1162 21),Z2237,Z3525,Z6747⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z7134,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1579 32),(R u112 Z2485 112),Z4732⟩,⟨⟨(R u74 Z501 74),Z7548,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u116 Z1854 116),(R Z2993 u114 114),Z5785⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7808 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3300 96) 112),Z6385⟩,⟨(R u96 Z1236 96),(R u112 Z2281 112),Z3645,(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z270,Z7313,Z270,Z270⟩,(R u96 Z1645 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4868⟩,⟨⟨Z538,(R (R Z7692 u89 89) u118 118),Z538,Z538⟩,Z1923,(R Z3051 u115 115),Z5956⟩,⟨Z989,(R Z2134 u73 73),Z3339,Z6554⟩,⟨(R u74 Z1353 74),Z2335,Z3706,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6996 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1450 96),(R u48 Z2407 48),Z3852⟩,⟨⟨Z329,(R Z7515 u89 89),Z329,Z329⟩,(R u50 Z1726 50),Z2807,Z5262⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z7751,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,Z1977,Z3152,Z6114⟩,⟨(R u21 Z1101 21),Z2205,Z3456,(R Z6684 u118 118)⟩⟩,⟨⟨⟨Z185,Z7086,Z185,Z185⟩,(R u96 Z1546 96),(R u112 Z2473 112),Z3880⟩,⟨⟨Z379,(R Z7534 u118 118),Z379,Z379⟩,(R (R Z1814 u67 67) u115 115),(R Z2890 u118 118),Z5586⟩,⟨⟨(R u77 Z761 77),Z7778,(R u77 Z761 77),(R u77 Z761 77)⟩,Z2021,Z3248,Z6284⟩,⟨Z1184,Z2241,Z3557,Z6775⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R Z7147 u118 118),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u96 Z1601 96),(R u113 Z2518 113),Z4760⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z7557 u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u116 Z1863 116),(R Z2998 u114 114),Z5833⟩,⟨⟨(R u50 Z901 50),(R Z7826 u118 118),(R u50 Z901 50),(R u50 Z901 50)⟩,(R u112 Z2071 112),Z3317,Z6396⟩,⟨(R u96 Z1247 96),Z2295,Z3661,(R Z6843 u118 118)⟩⟩,⟨⟨⟨Z283,Z7318,Z283,Z283⟩,(R u96 Z1649 96),(R u113 Z2718 113),Z4957⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7696 u89 89),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1930,(R Z3078 u52 52),(R Z5986 u89 89)⟩,⟨(R u83 Z1017 83),(R Z2158 u10 10),Z3375,Z6574⟩,⟨(R u83 Z1394 83),(R u77 Z2339 77),Z3741,Z6922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7000,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1458 96),(R u112 Z2428 112),Z3859⟩,⟨⟨Z346,(R Z7520 u89 89),Z346,Z346⟩,Z1749,Z2823,Z5414⟩,⟨⟨Z671,(R Z7760 u118 118),Z671,Z671⟩,Z1990,Z3156,Z6132⟩,⟨Z1114,Z2226,Z3467,Z6717⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z7091,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1556 96),(R u112 Z2477 112),Z4292⟩,⟨⟨Z403,Z7538,Z403,Z403⟩,Z1822,(R u113 Z2930 113),Z5652⟩,⟨⟨Z775,(R Z7787 u118 118),Z775,Z775⟩,Z2025,Z3260,Z6364⟩,⟨(R Z1198 u85 85),(R u48 Z2259 48),Z3564,Z6797⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z7163 u118 118),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u96 Z1605 96),(R u50 (R u49 Z2529 49) 50),Z4802⟩,⟨⟨Z518,Z7561,Z518,Z518⟩,Z1873,(R (R Z3023 u51 51) u57 57),Z5859⟩,⟨⟨Z920,(R Z7848 u118 118),Z920,Z920⟩,Z2084,Z3323,(R Z6498 u89 89)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z2318 u13 13),Z3668,Z6847⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7355,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1653 96),(R u50 Z2745 50),Z5058⟩,⟨⟨(R Z588 u10 10),Z7733,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1950,(R u116 Z3093 116),Z6020⟩,⟨(R u116 (R u83 Z1022 83) 116),Z2168,Z3385,(R Z6612 u118 118)⟩,⟨(R u83 Z1406 83),(R u48 Z2350 48),Z3763,Z6950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6956,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u32 Z1426 32),(R u48 Z2363 48),Z3822⟩,⟨⟨Z308,Z7366,Z308,Z308⟩,(R u96 Z1658 96),Z2750,Z5137⟩,⟨⟨(R u74 Z605 74),Z7740,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1959,Z3115,Z6062⟩,⟨(R u21 Z1044 21),Z2176,Z3427,Z6638⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7019,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u77 Z1508 77),(R u112 Z2433 112),Z3868⟩,⟨⟨Z353,(R Z7526 u118 118),Z353,Z353⟩,Z1765,(R Z2838 u115 115),Z5463⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z7765,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z2009,Z3191,Z6166⟩,⟨(R Z1147 u118 118),Z2234,Z3521,(R Z6743 u118 118)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7123 u89 89) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1574 32),(R u112 Z2482 112),Z4512⟩,⟨⟨(R u1 Z426 1),Z7544,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u116 Z1850 116),Z2958,Z5704⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7793,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3280 32) 48),Z6376⟩,⟨(R u96 Z1229 96),(R u112 Z2275 112),Z3617,Z6803⟩⟩,⟨⟨⟨Z267,Z7310,Z267,Z267⟩,(R u32 Z1629 32),(R u116 Z2673 116),Z4850⟩,⟨⟨Z531,(R Z7688 u89 89),Z531,Z531⟩,Z1906,(R Z3047 u115 115),Z5872⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z2112,Z3331,Z6542⟩,⟨(R Z1333 u10 10),(R u77 Z2331 77),Z3701,Z6866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6992,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1444 96),(R u112 Z2378 112),Z3828⟩,⟨⟨Z321,(R Z7512 u89 89),Z321,Z321⟩,(R u113 (R u65 Z1705 65) 113),Z2787,Z5211⟩,⟨⟨(R u77 Z659 77),Z7747,(R u77 Z659 77),(R u77 Z659 77)⟩,Z1972,(R (R Z3131 u53 53) u57 57),Z6092⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z2189,Z3437,(R Z6676 u118 118)⟩⟩,⟨⟨⟨Z158,Z7067,Z158,Z158⟩,(R u32 Z1533 32),(R u48 Z2457 48),Z3872⟩,⟨⟨Z359,Z7530,Z359,Z359⟩,(R (R Z1791 u33 33) u51 51),(R Z2865 u52 52),Z5505⟩,⟨⟨(R Z746 u13 13),Z7772,(R Z746 u13 13),(R Z746 u13 13)⟩,Z2018,Z3234,(R Z6274 u118 118)⟩,⟨(R u21 Z1164 21),Z2238,Z3533,Z6765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z7136,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1582 32),(R u112 Z2487 112),Z4742⟩,⟨⟨(R u74 Z504 74),Z7549,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u116 Z1856 116),(R Z2994 u114 114),Z5813⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7809 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),(R u112 (R u96 Z3306 96) 112),Z6386⟩,⟨(R u96 Z1241 96),(R u112 Z2285 112),Z3647,Z6839⟩⟩,⟨⟨⟨Z275,(R Z7315 u118 118),Z275,Z275⟩,(R u96 Z1646 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4900⟩,⟨⟨Z544,(R Z7693 u89 89),Z544,Z544⟩,Z1924,Z3052,Z5966⟩,⟨(R (R Z1014 u19 19) u52 52),(R Z2135 u73 73),Z3343,Z6556⟩,⟨(R Z1355 u89 89),(R u77 Z2336 77),Z3708,Z6891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6997,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1451 96),(R u48 Z2408 48),Z3854⟩,⟨⟨Z330,(R (R Z7517 u89 89) u118 118),Z330,Z330⟩,(R u50 Z1728 50),(R (R Z2809 u51 51) u53 53),Z5277⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z7752,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,Z1978,Z3153,Z6116⟩,⟨(R u21 Z1102 21),Z2209,Z3460,(R Z6688 u118 118)⟩⟩,⟨⟨⟨Z186,Z7087,Z186,Z186⟩,(R u96 Z1547 96),(R u112 Z2474 112),Z3881⟩,⟨⟨Z380,Z7535,Z380,Z380⟩,(R (R Z1815 u67 67) u115 115),(R u113 Z2921 113),Z5597⟩,⟨⟨(R u77 Z763 77),Z7779,(R u77 Z763 77),(R u77 Z763 77)⟩,Z2022,Z3249,Z6288⟩,⟨(R u83 Z1191 83),(R u48 Z2243 48),Z3559,Z6776⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7151,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1602 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4769⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z7558 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u116 Z1864 116),Z2999,Z5837⟩,⟨⟨(R u50 Z902 50),Z7827,(R u50 Z902 50),(R u50 Z902 50)⟩,(R u112 Z2074 112),Z3319,Z6398⟩,⟨(R (R Z1276 u17 17) u57 57),Z2300,Z3663,Z6844⟩⟩,⟨⟨⟨Z289,Z7319,Z289,Z289⟩,(R u96 Z1650 96),(R u113 Z2719 113),Z5001⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7700 u89 89) u118 118),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1931,(R u116 Z3080 116),Z5990⟩,⟨(R u83 Z1018 83),(R Z2162 u10 10),Z3378,(R Z6584 u118 118)⟩,⟨(R u83 Z1395 83),(R u77 Z2340 77),Z3756,Z6928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z7002,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1466,(R u112 Z2429 112),Z3860⟩,⟨⟨(R Z347 u67 67),(R Z7521 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,(R Z1759 u114 114),Z2833,Z5417⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z7761 u118 118),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1993,Z3157,Z6138⟩,⟨Z1121,Z2229,Z3488,Z6721⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z7092,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1558 96),(R u112 Z2478 112),Z4340⟩,⟨⟨Z404,Z7539,Z404,Z404⟩,Z1845,(R u113 Z2933 113),Z5679⟩,⟨⟨Z777,(R Z7788 u118 118),Z777,Z777⟩,Z2027,Z3261,Z6366⟩,⟨(R u32 Z1203 32),(R u48 Z2261 48),Z3566,Z6798⟩⟩,⟨⟨⟨Z247,(R Z7164 u118 118),Z247,Z247⟩,(R u96 Z1606 96),(R u50 (R u49 Z2530 49) 50),Z4804⟩,⟨⟨Z519,Z7562,Z519,Z519⟩,(R (R Z1894 u33 33) u53 53),(R (R Z3025 u51 51) u57 57),Z5862⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7850,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z2107 u33 33) u57 57),Z3325,(R Z6502 u89 89)⟩,⟨Z1307,Z2327,Z3670,Z6848⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7357 u118 118),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1654 96),(R u50 Z2746 50),Z5064⟩,⟨⟨Z590,Z7734,Z590,Z590⟩,Z1951,Z3101,Z6038⟩,⟨(R u83 Z1023 83),(R u74 Z2169 74),Z3388,Z6622⟩,⟨(R Z1409 u89 89),(R u48 Z2359 48),Z3810,Z6951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17438 ok17438)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s33320 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 9002956971651933814852) (lf 1106053)) (node (lf 161631296618535) (lf 7600842268271616311320) (lf 161631296618535) (lf 161631296618535)) (node (lf 125907840311429) (lf 9298122900026426048596) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604047) (lf 115457848393736) (lf 8523604047) (lf 8523604047))) (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 738678859104550926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 7748326143371455447054) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849072140) (lf 927851487487967304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 9150485872852442087464) (lf 16577454263) (lf 16577454263)) (node (lf 50033618231379) (lf 909818389160312865) (lf 50033618231379) (lf 50033618231379)) (node (lf 13798732086116386258998) (lf 9224137733462011756570) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6107389979) (lf 9371783738148436525072) (lf 6107389979) (lf 6107389979)) (node (lf 16980091053) (lf 7822320302841473335342) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 17248698450) (lf 16711885013) (lf 16711885013)) (node (lf 17114783967) (lf 7231889380094826070054) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 9224317901636362715206) (lf 13221798021)) (node (lf 10920724719606218129416) (lf 9371846792941266337816) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127008023109831) (lf 2105377) (lf 127008023109831) (lf 127008023109831)) (node (lf 778273) (lf 7231817308207136849932) (lf 778273) (lf 778273))) (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719405) (lf 8043618172535514284062) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 17248141326) (lf 14832738445) (lf 14832738445)) (node (lf 17114734767) (lf 7305676343195658960910) (lf 17114734767) (lf 17114734767))) (node (node (lf 14295474329) (lf 7822104113566684741648) (lf 14295474329) (lf 14295474329)) (node (lf 12416639157) (lf 9372062974519473537064) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045637) (lf 882798996258062378) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 137449289236506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478020867438799962124) (lf 6198808653873847435288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 7748263089678137262088) (lf 121510733439179) (lf 121510733439179)) (node (lf 3416479) (lf 108862791794726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188972293469110281) (lf 3178821) (lf 9224480033421971603530) (lf 1188972293469110281)) (node (lf 1342130966965370923) (lf 7600770212876601507868) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125765) (lf 9127075848) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 7748380185467472363532) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 9372026940224896368670) (lf 11879653521) (lf 11879653521)) (node (lf 14027448463) (lf 1157540563290570778) (lf 14027448463) (lf 14027448463)) (node (lf 7986913395) (lf 9002920913168100835342) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175623) (lf 6862900443329807499280) (lf 12282175623) (lf 12282175623)) (node (lf 12685107371) (lf 7822257251347178405932) (lf 12685107371) (lf 12685107371)) (node (lf 1761367) (lf 891820483057057825) (lf 1761367) (lf 1761367)) (node (lf 67627146502203) (lf 93469494558756) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 122606218076303) (lf 7379409281792660979736) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 9371900852629469298742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 7231817306008113594376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326223) (lf 7453367404769078444074) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068316686594672508940) (lf 7822203199355556839452) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486237360290627659) (lf 1157532865769537548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876133) (lf 108861046964236) (lf 1876133) (lf 1876133))) (node (node (lf 113811198697607) (lf 3539325) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443187381) (lf 9371729708147047514152) (lf 16443187381) (lf 16443187381)) (node (lf 7583965261) (lf 1157532867380150308) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205941) (lf 7748371185964799000602) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1253513) (lf 7527046280379342618640) (lf 1253513) (lf 1253513)) (node (lf 4094124061) (lf 9372062976718496792620) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 13288874054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 9224263839749136498724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1315079681447624741) (lf 7895963151853741735960) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9371864833728054919240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 7453250292487068925960) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 115460130095146) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 135253084520516) (lf 1597575)) (node (lf 96218610196615) (lf 7527082313574408159256) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 9372026969911710318676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 134149546344456) (lf 14967070927) (lf 14967070927))) (node (node (lf 1206988891270283277) (lf 3539287) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11142112670088899641358) (lf 6420241643651337650206) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082829) (lf 1157518572252381198) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980418733) (lf 9224065669270903930894) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316511015053) (lf 1144050657881211000) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577388711) (lf 7896125290236420390952) (lf 16577388711) (lf 16577388711)) (node (lf 7718215763) (lf 945847192018108454) (lf 7718215763) (lf 7718215763)) (node (lf 140204310192311) (lf 9224254827052323602458) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102814874558603) (lf 7896107262643771342864) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 8043735274921919152174) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 16375881844) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 93469628776486) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 9076897071433748742214) (lf 13355786375)) (node (lf 828759099802173604) (lf 7822347312344609701912) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486430125394151096454) (lf 725157614459142152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 729169) (lf 9224065668171392303116) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 9371846796239801221150) (lf 3288702993) (lf 3288702993)) (node (lf 44535523106831) (lf 738678859909857306) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114456239) (lf 7453367389375915655182) (lf 17114456239) (lf 17114456239))) (node (node (lf 12147990661) (lf 5829873768000938803216) (lf 12147990661) (lf 12147990661)) (node (lf 12416622761) (lf 7527055302971760164908) (lf 12416622761) (lf 12416622761)) (node (lf 119311307530437) (lf 909820594022334506) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 7231871364596804927524) (lf 2056315) (lf 2056315))) (node (node (lf 10537361549) (lf 6862891440528599253016) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 8043699249423435006004) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 9224002615577585745928) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 9076897078030818508882) (lf 84122371432583)) (node (lf 102816082649227) (lf 7379454319987958022172) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502109321) (lf 1107974028146950152) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 7305676342096147333132) (lf 1777825) (lf 1777825))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550856885) (lf 7379472340983537303592) (lf 12550856885) (lf 12550856885)) (node (lf 14966972619) (lf 1098966830100152346) (lf 14966972619) (lf 14966972619)) (node (lf 7986896979) (lf 9076743918260092289038) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429708423) (lf 7822131135164449013776) (lf 14429708423) (lf 14429708423)) (node (lf 138001394393243) (lf 9371846803936382615596) (lf 138001394393243) (lf 138001394393243)) (node (lf 12617996333166656897094) (lf 1157540566109143108) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204713140411) (lf 7305793448880598712356) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1318945) (lf 8043492068447412797464) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 9372062982216054931510) (lf 1564833) (lf 1564833)) (node (lf 9224371956382669815962) (lf 9224065665972369047560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490065) (lf 9076680883258471776298) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 7896044218846057807900) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 945832896219463692) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 111060070252556) (lf 2023655) (lf 2023655))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154597) (lf 7822230227550390878248) (lf 16443154597) (lf 16443154597)) (node (lf 7583965201) (lf 11006148641) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982748884) (lf 7231871359099246788634) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14563877001) (lf 9371720687753653223440) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 7600869301964008489006) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1126008769299300422) (lf 5973401625) (lf 5973401625)) (node (lf 16980598973) (lf 9076707901557701165092) (lf 16980598973) (lf 16980598973))) (node (node (lf 99517413531813) (lf 6862963498122637312024) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 9371900862525073948744) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 9076563770976462258184) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 134151828045866) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1122437) (lf 3309867) (lf 9224480030123436720196) (lf 1122437)) (node (lf 1035927981128999046) (lf 7379517368183718068248) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762757857351) (lf 9372081014206750490710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 9224470989938833129480) (lf 17114587351) (lf 17114587351))) (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702671) (lf 7379481342685233922078) (lf 11879702671) (lf 11879702671)) (node (lf 14832738507) (lf 909805195020738574) (lf 14832738507) (lf 14832738507)) (node (lf 138554573095084) (lf 7231871352502177021966) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 7674566190327676371080) (lf 6198790635077291409424) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 7896134297435675148328) (lf 3825655833) (lf 3825655833)) (node (lf 12470512453668972429395) (lf 11141390374) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1117028512710705334) (lf 9224263834251578359834) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120407194820747) (lf 7896134284241535614992) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 9372062977818008420398) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 17249026170) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105597) (lf 7305793449980110340134) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1368199) (lf 3350935) (lf 9002956974950468698186) (lf 1368199)) (node (lf 828759099802157192) (lf 9371900836136794882072) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120453701) (lf 747686057956655112) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 7748371178268217606156) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 9150512888952648220702) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 1157518573057687578) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654084542638) (lf 7453376396575170412558) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 98966516727940) (lf 7379400270195359711248) (lf 98966516727940) (lf 98966516727940)) (node (lf 16711622825) (lf 9371729710346070769708) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 1157540564364312618) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732068411) (lf 91270471270436) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 12684861581) (lf 7895909108658213191704) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 9371873829932193398836) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 7305550239107557474312) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 9224317884044176670758) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 137455329034356) (lf 92918464454789)) (node (lf 102266125508746) (lf 6420241642551826022428) (lf 102266125508746) (lf 102266125508746)) (node (lf 972888033719779464) (lf 725164211797442572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 942187) (lf 9224137725765430362124) (lf 942187) (lf 942187))) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (node (lf 1523894) (lf 7895981175048344272936) (lf 1523894) (lf 1523894)) (node (lf 13893165199) (lf 1125988427864424474) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 137448483930126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117658348617862) (lf 6346436645261274316816) (lf 117658348617862) (lf 117658348617862)) (node (lf 138001528610971) (lf 9371864818334892130348) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384979) (lf 17248583748) (lf 14564384979) (lf 14564384979)) (node (lf 139654890217658) (lf 9002893903664964468772) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 270353) (lf 6346436649659320827928) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 9371900854828492554298) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 7231871349203642138632) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 108863060230186) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 12684992683) (lf 9371846795140289593372) (lf 12684992683) (lf 12684992683)) (node (lf 981897982156300482) (lf 17248124940) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 878287699444989976) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7822239234749645635624) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1125990075454144548) (lf 14027448465) (lf 14027448465)) (node (lf 1135041811574325428) (lf 91269800181786) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 32437673631771) (lf 7895990169053459496976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 7896026214343152943150) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 13557309514) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 9076743930354720194596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810742502202318980) (lf 7822194189957278826520) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 9372081006510169096264) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 9224254817156718952456) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 9224480015829785559082) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074117765) (lf 3457325) (lf 9224281872839343685702) (lf 11074117765)) (node (lf 31338833174565) (lf 9371765728147973521432) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167328839) (lf 9372063014101892137072) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 78074720927756) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 7379517371482252951582) (lf 11745452175) (lf 11745452175)) (node (lf 14027432077) (lf 945833992576573454) (lf 14027432077) (lf 14027432077)) (node (lf 17114734823) (lf 9002758783581515202574) (lf 17114734823) (lf 17114734823))) (node (node (lf 679963) (lf 6862873421732043227152) (lf 679963) (lf 679963)) (node (lf 8120639541) (lf 8043735271623384268840) (lf 8120639541) (lf 8120639541)) (node (lf 119860996235458) (lf 1107976776456257574) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528440393785) (lf 9076743924857162055706) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 981886983952629915) (lf 9372026932528314974224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 7600896326860307644468) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 5682227753418909384712) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 9076680881059448520742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 135253487173706) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 9372080980121890029592) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166948361) (lf 882780302412906504) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105567) (lf 9224110704167666089996) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 8855419026968287068190) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 1157533966220705818) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200477232) (lf 9076689875064563744782) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 116560313417860) (lf 6198817656675055681552) (lf 116560313417860) (lf 116560313417860)) (node (lf 34638576050203) (lf 7822230229749414133804) (lf 34638576050203) (lf 34638576050203)) (node (lf 16443449557) (lf 1157559256062263338) (lf 16443449557) (lf 16443449557)) (node (lf 69827243696187) (lf 7231889378995314442276) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 86441664369572614550798350) (lf 6346391613663047041048) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466977) (lf 9372026952319524274228) (lf 466977) (lf 466977)) (node (lf 120410684874907) (lf 9002650693891923230728) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 9076897053841562697766) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 9371720694350722990108) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081294923) (lf 765700456734605324) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 9076680866765797359628) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 1387172460931514421) (lf 7527055300772736909352) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436465225) (lf 765702107411333156) (lf 5436465225) (lf 5436465225)) (node (lf 13724936101522781667380) (lf 6125057707475405668378) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1253401) (lf 7600815242275805528080) (lf 1253401) (lf 1253401)) (node (lf 138001260044443) (lf 8043735273822407524396) (lf 138001260044443) (lf 138001260044443)) (node (lf 14430134471) (lf 1157536168196784198) (lf 14430134471) (lf 14430134471)) (node (lf 139654822838458) (lf 7748524313849688014884) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1319057) (lf 7379454317788934766616) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 9372026955618059157562) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 9076545756577952743432) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 111062083518506) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 9298140883638609985564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1157562552583929868) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 9224470992137856385036) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 878304192119652376) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577405111) (lf 7527172394363048755240) (lf 16577405111) (lf 16577405111)) (node (lf 16174948553) (lf 882796797234806822) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 7231889373497756303386) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 7379517363785671557136) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9297996778346138517550) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1157560357721391178) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 137449960325156) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1026919682631049348) (lf 6715398552731947221016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 9372026966613175435342) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 9002902895471056437256) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 9224263857341322543172) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1138821) (lf 3326247) (lf 9076743947946906239044) (lf 1138821)) (node (lf 161631833489447) (lf 7822203197156533583896) (lf 161631833489447) (lf 161631833489447)) (node (lf 8412670172896167502018) (lf 9371909876321398472788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 9002956938666584981512) (lf 6375989279) (lf 6375989279))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637770743847) (lf 6346436652957855711262) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493409292) (lf 747686058359308302) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 84671925010446) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849072136) (lf 1080973874818842696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499303) (lf 9371846801737359360040) (lf 1499303) (lf 1499303)) (node (lf 63227757764691) (lf 909818394999078950) (lf 63227757764691) (lf 63227757764691)) (node (lf 140204444672215) (lf 7305793443383040573466) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769739) (lf 7527172381168909221904) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1157560358258262098) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 7305676356389798494246) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 134153707094086) (lf 9597689991)) (node (lf 92919941079177) (lf 7600977376260437671960) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007486173319) (lf 141303619682337) (lf 127007486173319) (lf 127007486173319)) (node (lf 761945) (lf 7748326142271943819276) (lf 761945) (lf 761945))) (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 9371783745845017919518) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1157559254183215118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174932143) (lf 7748398200965493506062) (lf 16174932143) (lf 16174932143))) (node (node (lf 12147957893) (lf 7895891089861657165840) (lf 12147957893) (lf 12147957893)) (node (lf 12416639145) (lf 9372080988917983051816) (lf 12416639145) (lf 12416639145)) (node (lf 12544200349672429731908) (lf 1157532867782803498) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445854497302812229816) (lf 9224470999834437779482) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958042) (lf 6346382606463792283672) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 9371846808334429126708) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 76974940848136) (lf 138003542139091) (lf 138003542139091)) (node (lf 3449251) (lf 9076689888258703278118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989885655154697) (lf 3195205) (lf 134154512400466) (lf 1188989885655154697)) (node (lf 102816082665643) (lf 8043492070646436053020) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 10805641224) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 91268860657676) (lf 1810593) (lf 1810593))) (node (node (lf 1215997190170869775) (lf 3277175) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686377) (lf 9372062969021915398174) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 10335035418) (lf 122609439695047) (lf 122609439695047)) (node (lf 8255348851) (lf 9224281842053018107918) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429659271) (lf 7379409277394614468624) (lf 14429659271) (lf 14429659271)) (node (lf 12685107355) (lf 7527172396562072010796) (lf 12685107355) (lf 12685107355)) (node (lf 65426915254343) (lf 891820489163980868) (lf 65426915254343) (lf 65426915254343)) (node (lf 114248065300118170422165562) (lf 9002776810074652622884) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12819095695) (lf 7526983234382605828120) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 7305604282303086018568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375377) (lf 7748515309948968140842) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7379454317793297612932) (lf 3293515) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068316686594672459788) (lf 7895990175650529263644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649867) (lf 891801246301208588) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443547845) (lf 9002902897670079692812) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548469) (lf 7379508369780556333096) (lf 1548469) (lf 1548469)) (node (lf 5436448785) (lf 891802896977936420) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 90170288537626) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1515673) (lf 7600833256674315042832) (lf 1515673) (lf 1515673)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 17248600134) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824769596) (lf 7748542328248197529636) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 160531650773029) (lf 9371702677753190219800) (lf 160531650773029) (lf 160531650773029)) (node (lf 1614019) (lf 9371873840927309676616) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 7748398197666958622728) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 9002956957358282653738) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 137452107808836) (lf 1597579)) (node (lf 127005875314855) (lf 7600869289869380583448) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9372081013107238862932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 135249057988616) (lf 17114587355) (lf 17114587355))) (node (node (lf 1207006483456327693) (lf 3359067) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 97318524510351) (lf 6862963501421172195358) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849541) (lf 882794047180668942) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369609389) (lf 7748371179367729233934) (lf 15369609389) (lf 15369609389))) (node (node (lf 97316511015049) (lf 1144052856904466556) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 8043699242826365239336) (lf 1515577) (lf 1515577)) (node (lf 6107619411) (lf 945847189870624806) (lf 6107619411) (lf 6107619411)) (node (lf 1144050661371723990) (lf 7748524308352129875994) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120407060603019) (lf 9371846788543219826704) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341883) (lf 9371900848231422787630) (lf 8523341883) (lf 8523341883)) (node (lf 9150562459341049888920) (lf 17248977012) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 9002776811174164250662) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1171591) (lf 3359035) (lf 9224471024023693590598) (lf 1171591)) (node (lf 792726454291169416) (lf 7896134288639582126104) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466154191170060422) (lf 725164211529007112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1056857) (lf 6125057699778824273932) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 7600977379558972555294) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534087) (lf 747686059164614682) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654084739278) (lf 107761669537806) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 14295474309) (lf 6198808649475800924176) (lf 14295474309) (lf 14295474309)) (node (lf 12416622745) (lf 7600842279266732589100) (lf 12416622745) (lf 12416622745)) (node (lf 14564368595) (lf 909820591874850858) (lf 14564368595) (lf 14564368595)) (node (lf 69827377979499) (lf 7305658340891777351716) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12684861595) (lf 7379400274593406222360) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139035) (lf 5682236760618164142088) (lf 138003542139035) (lf 138003542139035)) (node (lf 3383707) (lf 9224281855247157641254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 3342661) (lf 9224471030620763357266) (lf 92918464454791)) (node (lf 837765199746654346) (lf 7527028272577902870556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972891882211819716) (lf 1157560353292206088) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105553) (lf 7453250294686092181516) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3473785) (lf 96216999387275) (lf 96216999387275)) (node (lf 12483739828) (lf 7527046293573482151976) (lf 12483739828) (lf 12483739828)) (node (lf 122609439694991) (lf 1157559254988521498) (lf 122609439694991) (lf 122609439694991)) (node (lf 8255332435) (lf 9224317870850037137422) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429905055) (lf 7895918111459421437968) (lf 14429905055) (lf 14429905055)) (node (lf 12819325099) (lf 7600977387255553949740) (lf 12819325099) (lf 12819325099)) (node (lf 12618104422856315822162) (lf 13153894433) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067032763) (lf 7453367401470543560740) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 8855148807692109463576) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 9372080996614564446262) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 6125057697579801018376) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 9224254835848416624682) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 8043618171436002656284) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455051) (lf 1157540562351046668) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892551) (lf 115458116829196) (lf 1892551) (lf 1892551))) (node (node (lf 7600842271574581174410) (lf 3539327) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2007221) (lf 7896017203845363302440) (lf 2007221) (lf 2007221)) (node (lf 14027448525) (lf 11007172644) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982748852) (lf 7305658335394219212826) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416393353) (lf 6862972500923845558288) (lf 12416393353) (lf 12416393353)) (node (lf 4094009373) (lf 7822230230848925761582) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1157562556476244038) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 9224281854147646013476) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9371909869724328706120) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 7453367386077380771848) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 135251339690026) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074084997) (lf 3326251) (lf 7748542346939895201862) (lf 11074084997)) (node (lf 1035927981531652230) (lf 7527091320773662916632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468220762757857351) (lf 9372026973210245202010) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 9224479997138087886856) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452199) (lf 7895990176750040891422) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849485) (lf 909815644944941070) (lf 121509793849485) (lf 121509793849485)) (node (lf 131956697825452) (lf 7305658328797149446158) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 7674638256168252850316) (lf 6346364587667236257808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 9150512894450206359592) (lf 8120639543) (lf 8120639543)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050110474928310) (lf 111061009776666) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 120409073901723) (lf 9150512881256066826256) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 1157560360539963508) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105593) (lf 7453367402570055188518) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1630343) (lf 3375425) (lf 9076743951245441122378) (lf 1630343)) (node (lf 1400875) (lf 9371909843336049639448) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 765700456466169864) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 9371873817837565493278) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623686) (lf 882794047985975322) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139653413453998) (lf 7748524301755060109326) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 116558702772356) (lf 7600761199080276983824) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622809) (lf 7379508371979579588652) (lf 16711622809) (lf 16711622809)) (node (lf 14295916741) (lf 11408850977) (lf 14295916741) (lf 14295916741)) (node (lf 68727732002907) (lf 9002758795676143108132) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8117414157133615939724) (lf 8043483061248158040088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516129) (lf 8043735278220454035508) (lf 516129) (lf 516129)) (node (lf 138003676356811) (lf 7453124191697502322696) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499205) (lf 3260743) (lf 137455463252086) (lf 110510650499205)) (node (lf 102266259726474) (lf 7379472334386467536924) (lf 102266259726474) (lf 102266259726474)) (node (lf 972891882211819656) (lf 738678858970333196) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 23757471850) (lf 7453367388276404027404) (lf 23757471850) (lf 23757471850))) (node (node (lf 113809185431687) (lf 3244411) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 8043555127638289121320) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 1157562553523453978) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959279768) (lf 6420223621556246741008) (lf 117659959279768) (lf 117659959279768)) (node (lf 12550758555) (lf 7822347323339725979692) (lf 12550758555) (lf 12550758555)) (node (lf 14564384967) (lf 1107993268392067105) (lf 14564384967) (lf 14564384967)) (node (lf 1144052860663316666) (lf 9076680879959936892964) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319071) (lf 6420223625954293252120) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 9150566947541339553850) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 7305658325498614562824) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 9076689890457726533674) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11476787339) (lf 3162451) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 8043699236229295472668) (lf 11611234445) (lf 11611234445)) (node (lf 927853687049044106) (lf 1157559254048997388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15503777959) (lf 135249326424076) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396180759832100919) (lf 9371765736944066543656) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027432137) (lf 765703206922960934) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9002758790178584969242) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 9297942718657935556624) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 9150404811357684154414) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 17248632906) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 9224317882944665042980) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631073957) (lf 7895981166252251250712) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178125984563269) (lf 9372062994310682837068) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 7453376393276635529224) (lf 6376087639) (lf 6376087639)) (node (lf 3260709) (lf 7748524331441874059332) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 13221601413) (lf 3506477) (lf 115462009143366) (lf 13221601413)) (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 9372081028500401651824) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 9002650696090946486284) (lf 778333) (lf 778333))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745419407) (lf 8043600158137004769310) (lf 11745419407) (lf 11745419407)) (node (lf 14832738501) (lf 945844441963970574) (lf 14832738501) (lf 14832738501)) (node (lf 16175128783) (lf 9076545759876487626766) (lf 16175128783) (lf 16175128783))) (node (node (lf 18388500506) (lf 7379382255796850196496) (lf 18388500506) (lf 18388500506)) (node (lf 3825541145) (lf 9371900844932887904296) (lf 3825541145) (lf 3825541145)) (node (lf 119861130453186) (lf 1157560355305472038) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445950812216) (lf 9224317877447106904090) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983818403978) (lf 9372062961325334003728) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 7822257255745224917044) (lf 12819325103) (lf 12819325103)) (node (lf 104575551798932480008470554) (lf 6124949611188743929864) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3252619) (lf 9224254833649393369126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 137452510462026) (lf 40133852274697)) (node (lf 10994736881380318609451) (lf 6346391615862070296604) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 99135164195684672269221896) (lf 891801246032773128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1826977) (lf 6272640659568023879692) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3277173) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 9150566932148176764958) (lf 11879686313) (lf 11879686313)) (node (lf 14027448523) (lf 909815645750247450) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 9224263827654508593166) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10671562887) (lf 6346391609265000529936) (lf 10671562887) (lf 10671562887)) (node (lf 67624193450011) (lf 9371756731943835041836) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832804037) (lf 1107978977626996778) (lf 14832804037) (lf 14832804037)) (node (lf 69827243630683) (lf 7305676355290286866468) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10551960982613844549646) (lf 6420178589958019465240) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1056825) (lf 9372062981116543303732) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 9076437670186895654920) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211535) (lf 9224471006431507546150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 6862972507520915324956) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 882782497342234636) (lf 58829174317131) (lf 58829174317131)) (node (lf 15436906690) (lf 9224254819355742208012) (lf 15436906690) (lf 15436906690))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950966136868) (lf 7600842277067709333544) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 882795691481792545) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 6272631660065350516762) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056277933719577) (lf 8043537100045640073232) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 9224227824150619963546) (lf 9371900847131911159852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577650899) (lf 945864784204152902) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 7527028270378879615000) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 9372062984415078187066) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 9224119709167897591816) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 9002920928561263624234) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624500363) (lf 3293523) (lf 13624500363) (lf 13624500363)) (node (lf 11611185293) (lf 9371927859933582409756) (lf 11611185293) (lf 11611185293)) (node (lf 51132458688581) (lf 725164211931660302) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517093) (lf 9224479999337111142412) (lf 16980517093) (lf 16980517093))) (node (node (lf 44531361898505) (lf 900827138461597726) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639143) (lf 7600959370658021179432) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 882796795087323174) (lf 14027399313) (lf 14027399313)) (node (lf 65428660084791) (lf 7305676349792728727578) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3959676955) (lf 9371765723749927010320) (lf 3959676955) (lf 3959676955)) (node (lf 12685058205) (lf 9371783754641110941742) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1126010965704917025) (lf 16711885015) (lf 16711885015)) (node (lf 17114816759) (lf 9076897052742051069988) (lf 17114816759) (lf 17114816759))) (node (node (lf 1368103) (lf 6862972505321892069400) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9372062995410194464846) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 7748542312855034740744) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 111063828348996) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1597573) (lf 3424553) (lf 9224317900536851087428) (lf 1597573)) (node (lf 161631833538599) (lf 9371729699350954491928) (lf 161631833538599) (lf 161631833538599)) (node (lf 7822338331541218279556) (lf 9298140914424935563348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523603999) (lf 9076743914961557405704) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 7379454321087469649950) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 1157516373229092878) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174915757) (lf 9002704740385986658318) (lf 16174915757) (lf 16174915757))) (node (node (lf 82209907429036952849055752) (lf 1144024269602144328) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 7600977385056530694184) (lf 16577388711) (lf 16577388711)) (node (lf 5839167571) (lf 1157536166049300518) (lf 5839167571) (lf 5839167571)) (node (lf 140204444672183) (lf 7748515301152875118618) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 7600959357463881646096) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 7822338317239982850094) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 1126015364221583442) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 7453250308979743342630) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122439) (lf 3506485) (lf 135253218738246) (lf 1122439)) (node (lf 97318121808009) (lf 7896125281440327368728) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 725156514947497992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761937) (lf 84671790792716) (lf 761937) (lf 761937))) (node (node (lf 112710479126669) (lf 3260771) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 7600959365160463040542) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 1107974028549603342) (lf 1695823) (lf 1695823)) (node (lf 17114652879) (lf 93468018163726) (lf 17114652879) (lf 17114652879))) (node (node (lf 14295441541) (lf 8043465042451602014224) (lf 14295441541) (lf 14295441541)) (node (lf 12416639129) (lf 6641611587432091074604) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262711230546) (lf 891806195512819754) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058410315055288) (lf 9224480007033692536858) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280076) (lf 6420169582758764707864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 7600977391653600460852) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 9002641686692668473352) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 9224263840848648126502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989886728896521) (lf 3227973) (lf 135254024044626) (lf 1188989886728896521)) (node (lf 96218878664843) (lf 9371657643955939688476) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 17248092168) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 9076545758776975998988) (lf 1777873) (lf 1777873))) (node (node (lf 1216014783430656015) (lf 3408249) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686353) (lf 9372080983420424912926) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 10805788698) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 115458251046926) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905049) (lf 7526983229984559317008) (lf 14429905049) (lf 14429905049)) (node (lf 16845873339) (lf 7600959372857044434988) (lf 16845873339) (lf 16845873339)) (node (lf 65426781003847) (lf 1157533969039278148) (lf 65426781003847) (lf 65426781003847)) (node (lf 114248139087094465260372026) (lf 9076563786369625047076) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 14966579343) (lf 7600770210677578252312) (lf 14966579343) (lf 14966579343)) (node (lf 1564857) (lf 9371927874227233570870) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 7748326140072920563720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440913) (lf 107763548586026) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793767399558) (lf 3342667) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 9371765730346996776988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246157188956235) (lf 909815644810723340) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16443547813) (lf 9224263826554996965388) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443220149) (lf 7527082322370501181480) (lf 16443220149) (lf 16443220149)) (node (lf 7583965257) (lf 909817295487451172) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461493) (lf 9224110711864247484442) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1777817) (lf 7822194185559232315408) (lf 1777817) (lf 1777817)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1157559257941311558) (lf 5973401685) (lf 5973401685)) (node (lf 16980599029) (lf 111061680865316) (lf 16980599029) (lf 16980599029))) (node (node (lf 160532187643941) (lf 6420241640352802766872) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630403) (lf 7896161336625625464904) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 93467615510536) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 9076743933653255077930) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 106661890015364) (lf 3195179) (lf 9076897070334237114436) (lf 106661890015364)) (node (lf 127004935774343) (lf 7822230218754297856024) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9372026971011221946454) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 137448081276936) (lf 14967070879) (lf 14967070879))) (node (node (lf 1207006484530069517) (lf 3539291) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879702699) (lf 7527046288075924013086) (lf 11879702699) (lf 11879702699)) (node (lf 13758980293) (lf 891801246435426318) (lf 13758980293) (lf 13758980293)) (node (lf 16980222125) (lf 90169483231246) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316510998665) (lf 5756068777307456864272) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655861) (lf 9371864816135868874792) (lf 3825655861) (lf 3825655861)) (node (lf 7718232147) (lf 1157540564095877158) (lf 7718232147) (lf 7718232147)) (node (lf 1144050661371723958) (lf 108861986488346) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120409073885339) (lf 7600977371862391160848) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 9150548926545760272430) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 17248993398) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9076563787469136674854) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 9224480031222948347974) (lf 11208351879)) (node (lf 828755251310133384) (lf 9371873814539030609944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466157489704943750) (lf 1157509775756574728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 729121) (lf 6272631652368769122316) (lf 729121) (lf 729121))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 8043699237328807100446) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 1157516374034399258) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084739246) (lf 9002893891570336563214) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14295670941) (lf 6420169578360718196752) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 7822203208151649861676) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 1157536166317735978) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 7453232293481722200100) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832345243) (lf 7526974227183351070744) (lf 14832345243) (lf 14832345243)) (node (lf 516157) (lf 7822347327737772490804) (lf 516157) (lf 516157)) (node (lf 122610245066955) (lf 6272532570977943535624) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 115459861659686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499207) (lf 3162439) (lf 9224480037820018114642) (lf 110510650499207)) (node (lf 102266259734699) (lf 7600815248872875294748) (lf 102266259734699) (lf 102266259734699)) (node (lf 7969930299079227113608) (lf 1125988426656464904) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 7748398199865981878284) (lf 1712289) (lf 1712289))) (node (node (lf 113809185431691) (lf 3506553) (lf 113809185431691) (lf 113809185431691)) (node (lf 1491124) (lf 7600833269868454576168) (lf 1491124) (lf 1491124)) (node (lf 13893197967) (lf 1107974029354909722) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 134149948997646) (lf 2007157) (lf 2007157))) (node (node (lf 14429905031) (lf 8043492064049366286352) (lf 14429905031) (lf 14429905031)) (node (lf 12819325083) (lf 7822338316140471222316) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748167) (lf 13154656324) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 7748515306650433257508) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 9297870665461944008728) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 8043699252721969889338) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 6272631650169745866760) (lf 6241869901) (lf 6241869901)) (node (lf 3391763) (lf 7453376411968333201450) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 9371783744745506291740) (lf 11611234469) (lf 11611234469)) (node (lf 120410282221707) (lf 9395511308) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892519) (lf 9076743917160580661260) (lf 1892519) (lf 1892519))) (node (node (lf 7600842271574581174406) (lf 878285499884830736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622757) (lf 7379517376979811090472) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 17248321572) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982617780) (lf 7453232287984164061210) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1269787) (lf 7379481334988652527632) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9371756733043346669614) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 945866983227408458) (lf 8120901717) (lf 8120901717)) (node (lf 16980549821) (lf 115459727441956) (lf 16980549821) (lf 16980549821))) (node (node (lf 125906229502117) (lf 7527046284777389129752) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 9372026963314640552008) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 107761266884616) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 137450362978346) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221568645) (lf 3391789) (lf 111063962566726) (lf 13221568645)) (node (lf 1384489) (lf 7600878297068635340824) (lf 1384489) (lf 1384489)) (node (lf 179225630408775) (lf 9372063002007264231514) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 7453124193896525578252) (lf 17114587343) (lf 17114587343))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105904783) (lf 8043564129339985739806) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 909805198712061966) (lf 13758980237) (lf 13758980237)) (node (lf 138554572898476) (lf 7748380186566983991310) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674638256168252850312) (lf 6420151563962208682000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 9371873823335123632168) (lf 3825639465) (lf 3825639465)) (node (lf 981902380739748034) (lf 1107976775717404705) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2039929) (lf 115459056353306) (lf 2039929) (lf 2039929))) (node (node (lf 837756402579759242) (lf 9371873810140984098832) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 1157562559563251828) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 7748515307749944885286) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 9224317903835385970762) (lf 13356032135)) (node (lf 32438747504683) (lf 9372026936926361485336) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 882780298318979080) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 9002749775282748817420) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 8043735266125826129950) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623630) (lf 1157532866709061658) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 202318730371152) (lf 108861181181966) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 116560313417880) (lf 7895909104260166680592) (lf 116560313417880) (lf 116560313417880)) (node (lf 9150418326558640242840) (lf 7527082324569524437036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443416787) (lf 11409825834) (lf 16443416787) (lf 16443416787)) (node (lf 68727732002875) (lf 9076545771971115532324) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1302559) (lf 8855139800492854706200) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 9371900851529957670964) (lf 499745) (lf 499745)) (node (lf 138003676356763) (lf 7748272096877392019464) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178765) (lf 135251071254566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3293511) (lf 9224480056511715786868) (lf 92919001391241)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 1157515273583230988) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1892581) (lf 7748515293456293724172) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3277179) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 6715398561528040243240) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 747687700647411745) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 9224470993237368012814) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117659959230598) (lf 7379454313390888255504) (lf 117659959230598) (lf 117659959230598)) (node (lf 16845856939) (lf 8043708252224643252268) (lf 16845856939) (lf 16845856939)) (node (lf 14967038163) (lf 1157562556342026308) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 9224254832549881741348) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 6641584554839210524696) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 9298140900131284402234) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 7748380183268449107976) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 9224263843047671382058) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 8855419025868775440412) (lf 97318390243469) (lf 97318390243469)) (node (lf 981896882577490058) (lf 1107974028415385612) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8255266891) (lf 137448349712396) (lf 8255266891) (lf 8255266891))) (node (node (lf 26939175854093) (lf 878296495538143256) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639143) (lf 7379535391378320605224) (lf 12416639143) (lf 12416639143)) (node (lf 16174948557) (lf 1157518573862993958) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 9076545766473557393434) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959660571) (lf 9371729694952907980816) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 7822257252446690033710) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 1157559258209747018) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 134151425392676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026915284316102788) (lf 9371720692151699734552) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521434181) (lf 9372081008709192351820) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 7748524298456525225992) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1351813) (lf 3359023) (lf 9002956972751445442630) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 7600959361861928157208) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113812943986823) (lf 9372081032898448162936) (lf 113812943986823) (lf 113812943986823)) (node (lf 778329) (lf 9224011624975863758860) (lf 778329) (lf 778329))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226767) (lf 7600896314765679738910) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 945833995731091470) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175128751) (lf 9224119712466432475150) (lf 16175128751) (lf 16175128751))) (node (node (lf 10537345157) (lf 7526956208386795044880) (lf 10537345157) (lf 10537345157)) (node (lf 8120639529) (lf 9371909852132142661672) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 1125991177113255974) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125068344) (lf 134150754304026) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 981886983952621706) (lf 9372080975723843518480) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 7527172400960118521908) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 7231754255613330292744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 9076897073632771997770) (lf 40134926016521)) (node (lf 1342130966160048171) (lf 6862900449926877265948) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12101460473106039095304) (lf 909815644542287880) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810649) (lf 7231871351402665394188) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3309941) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 9298140884738121613342) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 1157536165243994138) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974481) (lf 7748542316153569624078) (lf 1974481) (lf 1974481))) (node (node (lf 12282224793) (lf 6420178585559972954128) (lf 12282224793) (lf 12282224793)) (node (lf 67623924883483) (lf 7527109346167288709164) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443416773) (lf 1157560355573907498) (lf 16443416773) (lf 16443416773)) (node (lf 69827243630651) (lf 7453250307880231714852) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10671579279) (lf 6641539518842936737816) (lf 10671579279) (lf 10671579279)) (node (lf 401441) (lf 9372080995515052818484) (lf 401441) (lf 401441)) (node (lf 138003407790235) (lf 9224011622776840503304) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244303) (lf 9224480013630762303526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 7527055294175667142684) (lf 33538124849165) (lf 33538124849165)) (node (lf 58829979623499) (lf 882794047046451212) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 7453376395475658784780) (lf 2007269) (lf 2007269))) (node (node (lf 113811198697611) (lf 3441021) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622757) (lf 7822203205952626606120) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 882795697723179044) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 7305649328194964455450) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030774792) (lf 6420241635954756255760) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124085) (lf 9371909854331165917228) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 1157540566243360838) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025499227619420) (lf 9002902910864219226148) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 29140078370853) (lf 7600815246673852039192) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 9372080998813587701818) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 9076707904856236048426) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 9372026939125384740892) (lf 12684992653) (lf 12684992653)) (node (lf 42336231399437) (lf 1157509776159227918) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112397) (lf 6272586617472006963214) (lf 16175112397) (lf 16175112397))) (node (node (lf 44533509398537) (lf 900827139132686376) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405111) (lf 7822320299542938452008) (lf 16577405111) (lf 16577405111)) (node (lf 16174948497) (lf 891803996489564198) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 7748398207562563272730) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107160603) (lf 7896044212248988041232) (lf 6107160603) (lf 6107160603)) (node (lf 16980091061) (lf 7527172397661583638574) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157562556744679498) (lf 14564384921) (lf 14564384921)) (node (lf 17114816735) (lf 9224471005331995918372) (lf 17114816735) (lf 17114816735))) (node (node (lf 30239724216359) (lf 7379481339386699038744) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9372081009808703979598) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 111059801817096) (lf 8523604055) (lf 8523604055)) (node (lf 3227943) (lf 9224281871739832057924) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1138823) (lf 3457321) (lf 134153572876356) (lf 1138823)) (node (lf 100617059377319) (lf 7379508360984463310872) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 9371927890719907987540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 9224317867551502254088) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 8043537107742221467678) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432139) (lf 765700456868823054) (lf 14027432139) (lf 14027432139)) (node (lf 16980418765) (lf 9076491716680959082510) (lf 16980418765) (lf 16980418765))) (node (node (lf 79724190736521) (lf 1144046259834699888) (lf 79724190736521) (lf 79724190736521)) (node (lf 2023607) (lf 7822338313941447966760) (lf 2023607) (lf 2023607)) (node (lf 6107603027) (lf 945847186716147745) (lf 6107603027) (lf 6107603027)) (node (lf 136905775308983) (lf 107762474844186) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194837147) (lf 7822320286348798918672) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 7822347324439237607470) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 1157562557281550418) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 7748398214159633039398) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 137452242026566) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9371864807339775852568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7896134315035445444742) (lf 1157502079175065608) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761889) (lf 9002704739286475030540) (lf 761889) (lf 761889))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 7896107270340352737310) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139655) (lf 738675003700289562) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503843503) (lf 9002776797980024717326) (lf 15503843503) (lf 15503843503))) (node (node (lf 14295670937) (lf 9297843639466133225488) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 7379481350381815316524) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230532) (lf 1157533967294447658) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153058410180837560) (lf 6272640672762163413028) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478164998020239958028) (lf 6641530511643681980440) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 7822338320538517733428) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 9076428662987640897544) (lf 138003542139083) (lf 138003542139083)) (node (lf 3514795) (lf 7748542329347709157414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728962057) (lf 3260741) (lf 137453047332946) (lf 1188989886728962057)) (node (lf 102815948431499) (lf 6346436651858344083484) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 1157559253780561928) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 7231889365801174908940) (lf 2105561) (lf 2105561))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8855234388183685070992) (lf 6420241649148895789096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813078204559) (lf 17248239642) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255365235) (lf 9002956941965119864846) (lf 8255365235) (lf 8255365235))) (node (node (lf 12282224775) (lf 7600770206279531741200) (lf 12282224775) (lf 12282224775)) (node (lf 103916399583387) (lf 7822320301741961707564) (lf 103916399583387) (lf 103916399583387)) (node (lf 65427317907527) (lf 909834887673495620) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140443) (lf 9224137738959569895460) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8191210140627843104910) (lf 7895918115857467949080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9372026953419035902006) (lf 1564849) (lf 1564849)) (node (lf 9224362949183415074970) (lf 84671522357256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457297) (lf 9002893906963499352106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793767399556) (lf 3391821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686315) (lf 7600896313666168111132) (lf 11879686315) (lf 11879686315)) (node (lf 1486246157188972619) (lf 945844441829752844) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15369543845) (lf 7748542315054057996300) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482917) (lf 7600869298665473605672) (lf 1482917) (lf 1482917)) (node (lf 5436416017) (lf 945846092506480676) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 6272640667264605274138) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393353) (lf 7895981161854204739600) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 7527082325669036064814) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 1157560357452955718) (lf 8120901719) (lf 8120901719)) (node (lf 16980599005) (lf 9002920925262728740900) (lf 16980599005) (lf 16980599005))) (node (node (lf 160532187676709) (lf 6641602569237720039448) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663171) (lf 8043735289215570313288) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 9002776794681489833992) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 9224317886243199926314) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 9463472261) (lf 3244331) (lf 9224471022924181962820) (lf 9463472261)) (node (lf 819750800968704134) (lf 9371756720948718764056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 9372062999808240975958) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 9076897037348888281096) (lf 14967038159) (lf 14967038159))) (node (node (lf 1207006484530167821) (lf 3318163) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 97318524477583) (lf 8043555122140730982430) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1157533965415399438) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554573095116) (lf 6272640660667535507470) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 114910844559501) (lf 5829855753602429288464) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825655849) (lf 7822347321140702724136) (lf 3825655849) (lf 3825655849)) (node (lf 7718264915) (lf 11140382753) (lf 7718264915) (lf 7718264915)) (node (lf 1144050661371592886) (lf 9002902905366661087258) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 102815008776331) (lf 7896125277042280857616) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 9371909855430677545006) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195859) (lf 16778535034) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105599) (lf 9224137740059081523238) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 115462277578826) (lf 13355835527)) (node (lf 828759099802173576) (lf 7896161310237346398232) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 738678858701897736) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 7305649320498383061004) (lf 663585) (lf 663585))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 8043708244528061857822) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534031) (lf 765700457674129434) (lf 52232104534031) (lf 52232104534031)) (node (lf 131956832059566) (lf 9224254820455253835790) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14295670917) (lf 6862891436130552741904) (lf 14295670917) (lf 14295670917)) (node (lf 12416524441) (lf 7895990184446622285868) (lf 12416524441) (lf 12416524441)) (node (lf 14832804051) (lf 945849391041364010) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 7748380198661611896868) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386186381) (lf 7600761203478323494936) (lf 103914386186381) (lf 103914386186381)) (node (lf 516153) (lf 8043708256622689763380) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 7231763262812585050120) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 9076743931454231822374) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432581) (lf 3211591) (lf 135256305746036) (lf 84122371432581)) (node (lf 95669055742090) (lf 8043537106642709839900) (lf 95669055742090) (lf 95669055742090)) (node (lf 936859236700815496) (lf 725157614727577612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9445732885817342951584) (lf 93467883945996) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 1523892) (lf 7822194198753371848744) (lf 1523892) (lf 1523892)) (node (lf 14966972615) (lf 1157560354500165658) (lf 14966972615) (lf 14966972615)) (node (lf 64329148440629) (lf 135249460641806) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100066162573446) (lf 9297870661063897497616) (lf 100066162573446) (lf 100066162573446)) (node (lf 16845889723) (lf 8043699245025388494892) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 13154394180) (lf 135804250415315) (lf 135804250415315)) (node (lf 139654890217690) (lf 107763145932836) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 270361) (lf 9371657641756916432920) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 8043735281518988918842) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 90169080578056) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 7748524317148222898218) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 7527172387765978988572) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416439435) (lf 10805673996) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 9224317869750525509644) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574514024582) (lf 900827137522073616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685058213) (lf 7527091329569755938856) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 1125990074983677985) (lf 16174948559) (lf 16174948559)) (node (lf 1117027413064843444) (lf 7748380193164053757978) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 2080612379) (lf 7527055287578597376016) (lf 2080612379) (lf 2080612379)) (node (lf 8389107741) (lf 7379517380278345973806) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1157540566511796298) (lf 5973385241) (lf 5973385241)) (node (lf 16980353213) (lf 9002956954059747770404) (lf 16980353213) (lf 16980353213))) (node (node (lf 125906229436549) (lf 7600833261072361553944) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459212463857270853) (lf 9372062992111659581512) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 9076680864566774104072) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 9224471008630530801706) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1155205) (lf 3440941) (lf 9002920943954426413126) (lf 1155205)) (node (lf 26940786663461) (lf 7822239225953552613400) (lf 26940786663461) (lf 26940786663461)) (node (lf 179226167279687) (lf 9372081016405773746266) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 7748272099076415275020) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226795) (lf 8043591150937750011934) (lf 12819226795) (lf 12819226795)) (node (lf 14027432133) (lf 1157536164438687758) (lf 14027432133) (lf 14027432133)) (node (lf 138553767592108) (lf 91268994875406) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 7674638256168252833928) (lf 6641512492847125954576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 7896161319033439420456) (lf 3825639449) (lf 3825639449)) (node (lf 117661972979906) (lf 1107976778603741222) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528440393817) (lf 9002956948562189631514) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 981871590655615114) (lf 9371909838938003128336) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 7527109350565335220276) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 1157562559697469558) (lf 67626072694811) (lf 67626072694811)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3440961) (lf 134153975529546) (lf 1122313)) (node (lf 58827831894059) (lf 9372062965723380514840) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120437257) (lf 882794046778015752) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827025) (lf 9076536751577721241612) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980976582788) (lf 3506545) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 8043744273325080887326) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720590862) (lf 891801247240732698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 9002902898769591320590) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 116560313385092) (lf 9371648630159615164432) (lf 116560313385092) (lf 116560313385092)) (node (lf 1531963) (lf 7600869300864496861228) (lf 1531963) (lf 1531963)) (node (lf 14564368581) (lf 17248370730) (lf 14564368581) (lf 14564368581)) (node (lf 68727731871803) (lf 9224119724561060380708) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 6198817661073102192664) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 466993) (lf 9371909858729212428340) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 78074452492296) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244301) (lf 137450094542886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 747686058225090572) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163))) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325524299813) (lf 7379481348182792060968) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 747687708901818404) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 9224480000436622770190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959279750) (lf 7527028265980833103888) (lf 117659959279750) (lf 117659959279750)) (node (lf 16845856923) (lf 9371873825534146887724) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 909835981346619425) (lf 135804116164807) (lf 135804116164807)) (node (lf 138555311210682) (lf 7453376408669798318116) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1319065) (lf 6715371531134182948888) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 9371927876426256826426) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 91268592222216) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 7748542331546732412970) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11476885643) (lf 3227987) (lf 11476885643) (lf 11476885643)) (node (lf 11879686285) (lf 9150566931048665137180) (lf 11879686285) (lf 11879686285)) (node (lf 981897982089117834) (lf 1125988426924900364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266859) (lf 9076897039547911536652) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898509) (lf 878297595049787416) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515703) (lf 8043618178033072422952) (lf 1515703) (lf 1515703)) (node (lf 14027432081) (lf 882796790993436705) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 9224119719063502241818) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107144219) (lf 7379508356586416799760) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 7896044228741662457902) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1107996569813041226) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577273406) (lf 135250937036836) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1026919682362613892) (lf 6641611576436974796824) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521466949) (lf 9371900865823608832078) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604059) (lf 108860778528776) (lf 8523604059) (lf 8523604059)) (node (lf 3326245) (lf 9076689904751377694788) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1613957) (lf 3457327) (lf 9076743949046417866822) (lf 1613957)) (node (lf 10920724719606218145800) (lf 7822320290746845429784) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 127008023060679) (lf 88520082333708) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 6272586616372495335436) (lf 778321) (lf 778321))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 7896044219945569435678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758931085) (lf 10805690382) (lf 13758931085) (lf 13758931085)) (node (lf 17114734799) (lf 7231889366900686536718) (lf 17114734799) (lf 17114734799))) (node (node (lf 12147990681) (lf 7600743184681767469072) (lf 12147990681) (lf 12147990681)) (node (lf 8120639513) (lf 9372026945722454507560) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158341) (lf 1157562554328760358) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 135250265948186) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 7600959377255090946100) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 7453115184498247565320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 7748524314949199642662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 9224471026222716846154) (lf 40134926082057)) (node (lf 1342130966965354539) (lf 7526983236581629083676) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614661) (lf 945844441561317384) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 7305658327697637818380) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 9371927861033094037534) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 945844442769276954) (lf 14027448519) (lf 14027448519)) (node (lf 1974449) (lf 111060204470286) (lf 1974449) (lf 1974449))) (node (node (lf 14429708441) (lf 6641539514444890226704) (lf 14429708441) (lf 14429708441)) (node (lf 11585104751533025091610) (lf 7600896322462261133356) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9003002018649834406084) (lf 1157562554597195818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243499579) (lf 7748398213060121411620) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579355) (lf 6862900447727854010392) (lf 14966579355) (lf 14966579355)) (node (lf 1056817) (lf 9371846809433940754486) (lf 1056817) (lf 1056817)) (node (lf 9224371956933029675210) (lf 6125012661583527231496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 7305793452179133595690) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068316686594672508964) (lf 7600842270470639566876) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 58829979639883) (lf 882782501436162060) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876165) (lf 7748524300655548481548) (lf 1876165) (lf 1876165))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 1515701) (lf 7895990182247599030312) (lf 1515701) (lf 1515701)) (node (lf 5436448841) (lf 882795695575695396) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205973) (lf 7453223280784909303834) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028833030774792) (lf 7379472327789397770256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 16577650887) (lf 13288128545) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 9076689887159191650340) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 7822176175558769311768) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 7822338331533634011208) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 7305676339897124077576) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 9224281857446180896810) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9372062967922403770396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 738668406630522894) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112365) (lf 7305604285601620901902) (lf 16175112365) (lf 16175112365))) (node (node (lf 82208726765350394861289480) (lf 1144021519950659638) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564855) (lf 8043681228427855724584) (lf 1564855) (lf 1564855)) (node (lf 1728595) (lf 1157533967026012198) (lf 1728595) (lf 1728595)) (node (lf 13798705064518622036022) (lf 93468823470106) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 50031738740763) (lf 9150422809263519252496) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 7600959373956556062766) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 14094180434) (lf 14564368585) (lf 14564368585)) (node (lf 17114816703) (lf 9224480012531250675748) (lf 17114816703) (lf 17114816703))) (node (node (lf 1324087980348211239) (lf 7527055291976643887128) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747289221) (lf 8855401042256591503444) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 9076707886164538376200) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 115461874925636) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p33320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28640e7815f006e45d44bd917b856213a435d51798f221e3c5e587850242047c5e08b950baa0da61b48762a2ef0c7c18c8a19023e2e528b9c36f0bb61c743b188c522e3236c46c48cba0ca08fa0f0c78f0f262f240f08af3063a13fc3ca87910d1e1a445e5878522e62f048b888cb22ee1c743698b9522f231148ba897b0072049c50c51758c960f7c1ee9174a2f31e3c3ca8bc7055e1e4c5e4831d0f0a00dc1108805100e1e8c3d288b10faa1aec31784e509d2057c5df897b00ae28628bbc7850f221e3c5e58793179213fc0f08af3063a45cc8b88bc10f2a2f1c157868f11fe192c32386290ace15c435d8bc3177e22c41fc87a30cb6201420f8221006e1132465c78f0f2a2f1c157879317920c743c8868f0d221e1432583df07ba231c46587a30f4a22c440386bb044213a401b897b22eb029c08b51738da215b42ea871d0a4a446446251718f2a1e4434784790d2209543c7879317922f2c5e085350a66362c6a886d3215b0fdc42590d503cd078685681e0a1df43d410147f78fea07a6447884883c31e3c3c98bc90f2a08543c8868f08f21a4412a8bcb22e22e540f48d8b0da22f042998ced1aa207843fb90ef07ed45c63c7879317921e445e5916f8da6362a8b6c8c911b91f663d487d8a2d701c4840482391ba1e8c41182d8a2d311541188bbf007e2bca8b3c65310824596467889ea2c70d5c16851618d8e194a8afc0710339457633486aaa2b71e443c78750a2b30d5c0ca51578cd644ea8aac06b0019428623e90a0a2a708048a8c0450ff21eb646787aca29f1e443c7874f0b761e62871c80321c6105a8a6c51d0a31452e2ac913aa29300cc89d514780e200328a2c3550ea1450e3ca87910d1d45062f1818b036544fe1ce818f038d44f62e885f3223d44ee1f2842ca25b13cc896511fa23e069a89cc78f0d5944de1e58639038d44d60c4800ca23718c488d85268ef318c43bc88e3112144ce0ea837507320f82898c5170b8144b61fc844c954b0f8c2768609225a2a9432784690afe102a897c3f90bca128a896c5dd0bbe102a895c46909a9449641a83c0a0c7194c831823c954b13b4892864e95232a9405f80bd15212a9655280bb16fd44a61f18408a24f07a411851258882135220ec3e5083a0032891c06b015944863d4889ca23f18c43ee88db11252b56579839515a914062e58500902b236c40a45018be6140288ec1d50bda02ac0d945018aca140431885232237224c88cc8db10f922663d388990c6121ae44d886aa22f0c3437e83c10ef220cc471c8e511c5445623485c0a2273dcc2ca8f6aa223236c4104c5585b60f0441088db1069314e62a8c5307c1443e15d837903d209fa67accf319ea0f82886c03500191d061f18740a2170b9c098510988c6427e84f823ea1b343643fd50bb8ca642ec10051078cd6196a87dc36f21f54416334865aa207031c3fe87bd91821ef2880c3e708ed43fe3bd86690e2520ae472882aa1fb0d54129442587ca10923bcc7870ef143ee3c485db0782069c41a90e191b61f72409c3c1116622d441c47418a66146239ec8c111a51cee036826b01591cd632583df07ba029c08947338f221e3c39987350e7a1d0460b47338f221e3c39d8bd70e662f7239dc73b0e562f523ccc1fb0f2a1e443c783dd07961d3c3a8858d066e0d5440986ab0d5a1294140829f01c6038426884cd0f3234dc33c8d7290ab438420a479d911e21523ccc79d1a5a349c233885f0f321fec42790fa8f3b090440688110f321e743fd884f10c6119c6ac90fb883208142a082f102ad204e4098cc6a0df228c3cdc79b20dd43e61428240a15341dc66548138f221e3c3a788130caa1d441aa83370b1a42a287bc20103ca43d685887f8a1e7005429990f182c204ca85bc069216d42a63ca87911ae634dc33c90a90f2a1e44408879d10c6119423c868e90270464878479f8f3e204a878c7910f1e1d3c2db8d80a1df1e7c42550ed8cf243ae233909f048143a68468414a1cf1e7c40150e590061064871c79f10ad1eee46887baa1c321544478800a1bf007400650dba1b6106286ec01520f1436e42790d991a221d2851d0a30ca5435e4608860a1ab1e7c3fb50d387ce196a868c65f0cb5433e3ca8791217143361f3801b091e102a865c1e7219342c440550c7a10e21ca85fc7950f2242fa862c12f0019430e012800c90f7223c43d50c18ca6229443cc8ab10f142fe1368690a17b194c85dc7fb11a2228285cc48d0d1d42de00d800ca16b007409c50b38a621ba2858c8cf0fd942be46787b4a137426c2325061a0c22182856c7930f2214d437450ab820e008c03480e8a15308fc853c2550d212e4637e8b90a14b1e4c3c882e90dd5428e453909d08cd42862329089a1120fca84fc811213b223c431509b90c6194c3ce88a6a1331e643fd9097a1060b4284ac069212700bc006509188ce423e20c908da0e2217a845c46507ee422642e9087919e21022abc7930f1e155c385508585e20b42841c2f104094206015800ca0ff1e4c3c8907d85d61baa83dc06920f3008c00650778d82194a83ad05d048141ce450907191a2213a837c80f047d41b63299063048141ae460880ea0bf417c12050698f36419e4518652a0cb194c831c80f20c32304451505f840a4176406905b91a21fea149c7950f1e0a4c3565059823234c282bc41b0895) (ReplayFast.packedGroup 6 0x1ed42268bef028615ac2728c0f0bfe447c03f87e30b351ed63c7879302762b0c0038a7f0c9618e401187b517f613542348495032e166a3f1c64b0c82128c00387930f1e06d443e819708d22fea2cdc64b0c82128c22b87930f1e04ec561887d17f611a460a81730bf232d40d1851f0fc6166c446c7a9111921f63c9878f0c96191c1ef83dd0f6a113408b8bef1336050c01580bd181e103c64747b58f1e1e4c024802313361d7605e8ca08c3f45f46c5458f82da1e4c3c783df08da01d460a913702e62b0a291c7930f1e467c08f8bbb0dae362a280c7930f1e07340e78a7f146e467c08f8c230dae2eea1b1d1ad0a3a1e4c3c7864b07be0f741f1801f0cbe127c204875d06c6073c0e88a371336015c08b43638f261e3c3ae91ad093e0d8c30e86290aca15bc6078a370a4605b43c787930f2a30643c2864b07be0f740b08145027e045c0f08ac313360e3c28045238f1e1d743c983630aca303c2b78a370c5218743ca8c19235a127c24685d50f0a192c320863907be0f741e981b314fe0dbc29185c10b8a1ca43b088d90f4222bc879811715e6266a291c7930f1e30543c787930f2a30643c2864b07be0f740b08145027e045c0f08ac313360e3c0b9850185621aec0db88ad06db23943f243638f261e3c3ae8795183246b4246801f07d60f8c2ea87850c9618e41b1836d0a02163c3184501a35a0f8c1f5801f091a1d741b1851d0cbe102424f864107be0f4c30f852303661402291c7930f1e192c32386390a4630543da8ac30c062fec26a8071001a008c22947b58322061c006813b0265148e3c9878f0c9618e42fa85f917f62b0c26a80df01b60032280c5d50f261e3c3c286410c72140460a85c10b8a13fc39485230ec245b443f45018a3a1e4c3c787850a0217e46078ac3027e04ca2c7c4db09d21e5c5fd899b09aa0334006436d8baa1e4c3c787850c8218e44488893112a1eac3d087a30fca1f7443e88d90fa6149c29187610dae13fc3948bbb0b7e305439b85970b26163c5ed81a3197a29fc0c2811f158628dc0db83af02b50d8e3c9878f0baa1e141e983ad06de0d8c1b68a7f17b62d8488e816d031a061489a8c15158617e43cb863111221eac3f281b68f2f1e3c3c987951832192c31c84db09d22fec4cd80d309a91d7632f91ad093e12341f584790baa1e14368856d0a4e21f443f87a10f46224c46e87630eba0ed41b7836d20fe1e146b28d7518e619d48da846310ba1e5c3da808ea36b129c2558630a35b14748d691b187c646c28d6d17d03da46b43688d8aa36701ec00651ada35a35428d8c65f178d46be0b08a38a35b1e4c3c7864b0c8e0fac1f6844b17dd46ae0af9179034d22fe46888bea3530c0c166517d85d645f28d3c06b226d46960b0815497930f8c5e451a380de00328d0c66503ed467e3c987910242047c376519d8c96191c22a878f233228828cdc03d188946666228d51086a358a8cac7930c8e192c226878f17de28dc8ca8b20a32f1e543c78a35163e2fb48cac03f18892f2629e8bc8a32700c400651918fee0fca8c7c3f70fef1fdc0f2518d822e044c83cc07320f11f2e3d487caa317086c6895189807231128c3c00f001941ce8398652a0df194c19b906ea2230b6c88887d0a2df15d40af50618f221e3c8a24bf38ca6418423141ed83da19748a141eda2de0b4c3c887950d2a09543c7879317e62fd46c586d103da450c32f918599da42b46a841ed8f2245bc3ca869503da1a3a8b7c7910f1e1e4c5f98bf5175645f48b751838cc21a3a8c0c3f322ff1fdc0f1517d8f261e4432e86eaa2f31f7446d87d0a2ef1e944595175916a21628b4c3dd07b208a4117801320f12f2e3d488089793198c5e3c01f08152f1600b8bc3806600325cac017001929960d9897b80f2003247fc7d302b9233604c800c8e33105c2a3c3f507f3421c42641e18f1e1e4c5e48791179623fc3ca87850c96191c32083d30796078432a865f0cba1c346108d8d1b161c6436886d30e2e2f045ca812f025a049c53282d11432176c1b783f9188a057c3e887a10fba23640d381a30ec201fc0b6872906b6151c5df844b00520034123807b0b23128c34a45478f221e3c5e581e10cbe191c32e86410f262f246c586d117821b4c5ca812d14ca176c1b787850caa1c346c687170e3230840938a1907f2057c3e887a111b21d843ee81a30faa1e9442c87d30f46225429f8795178e139421e86310a8e16445e1851317890fe63c7879117961e4c5e481e10cba362c3688bc10da62e5432f8647024e2864330864b07ba0f6401b916883c31e3c3c98bc90f2a2f1c3c88bcb0f0a191c32086910d1e078446686230c5215b42b8857517822efc50c83f90a7e1b340908a6506de1d8c46c81610f4245d4457897b15e70ac435d48cd83c21e543c8868f0f1e1e4c5e48bcb0f0a191c3208639119a1b3436886d317822e5429f8127025a123450c8a65039e176c1b78af30f421f7446c81a30ec205b42e08bc522e7165c2cc8d6e95e71e3c3c98bc9063e073c3e8815a919b1e3c3c98bc90f2a2f1c3c88bcb0f0a192c1ef83dd119a29940e685db06de45cc3b183b7063a0c7c46c88df15e628643d087a7115e1f8435d81a709ca13a403f8bbf12f6016c08b48cd8f2a1e4434786910f1e1e4c5e48bc70f0a45dc38e88c5118e23343d087a30f4e236445887d722f2)) (q (ReplayFast.packedGroup 6 0x30240978523010646344cc420d97b2171410642db80e6003207fc667081103ee3c887950d2103de0ed80f50f4220843c8878f0f2a306c1b78793183203dc1738bb881f301d400640f78da60c6416d40f58f1e1e540e6879318321f4407a8a350aea0c7c0ad40f581fa1e3c3ca864b07be0f7407a899902c2045a07ac78f0f261e5460c80f9181a159c44987e70f22306c2ed81cd01fa1e1407a83af0626078409e8161158217fc31881bb01f603dc61340f5918a1e3c3ca80f517721e4c60c80f9181a159c07f88350f22306c1b781cd0f0a0f042ea871b0df2078409e8ac107120b245ec40ff876e1e3c3c9879518321e142ea871c81f31e3c3ca80f5177223143c98c190f0a05140f083130baa049c604856d0e3903d641a87e70fa21e443c7879518360dbc0e680fd0f2630643c2864b07be0f7418c80ff146a1e9430e8567181a04fc0a28ac103c20e3c1e081bb0172044c4cc80f501f10ab60a1800c81eb1e543c783b101ea06ec09f8ac081f31e3c3ca879318321e942b88bed0ace303430e87d101fe28d418c88350fce1e4460d836f039a03f43c2813f028a2b040f0838f078206ec15680f9163e016c61347a58f1e1e4c3ca8c1906321e4460d86d30f0a231438e40ff863207342ba815a81fb1e443c7879518361e4c60c807f01fa28d40e78575063e1e943c78795002e03fc4838097001922063c9878f0ce20c22414c7d5100f22d440347c5839e46aa3d4c7930f2242ca3d3c8c90fa5107620e8b948f4b29f42ed852322f2056a273c837078110761ef8069234d083639b8c1281ff03fc015864b07be0f74012811481ff009407f42098f2a44e207fc0ff0f2a0f741ec822f0412083489c41058f1e1aaa07fc78f0f2a2664003800101fa28d40e7807f163e00e41568025232e1e943d187c5020a03fc26e80b917f2107427347a580721e3c3c9879518320c7c2ba81cf11fd1e5e3e988c90f891c3e604812d17711ade3d3888089cf1e3c3ca864b07ba0f7c08a89990c8e18e426e84e709c62fe45f681ed09aa123c22640fd80fe1e443c7879518361e4c60c87850c960f7c1ee86b7027600940a0814300560e4c56081e10e1e303408a8a7d03960c4c1c785670bfe1be44cc85db06de43ec88f80fd18951ade03f80170f2a1e3c3c88c1b120e1e14006809714fa07342ed836f0a461f843d388df0ec617563c8878f0f2a306c3c98c190da21b4c60481271771166e3d4882887271e443c7879518361e4c60c8121233e3024368878f0f261e5460c8141028607843878c0d0df2364a04bc7910f2a026404b869481a31e543c7864b0c820f7c1ee83d3094611b403a807908d6304c08981b3226e2fe44cc8a7d158202f40b98c7c819f226c3eb40ab8c8e192c2cd844d22fa02ac3ca87930f1e0f7c1ee9199120a2fb45f78be91842362c3698ba3025a049c0978a71233a0c7c2ea8b03055e46244c58117022a01fc03490fb001a033c0688aa907262e0a2eac59b2332191c325844d0f1e1e4c5f7917d1b161b4c5d187950f220f741ec823106c61984348459b8f2a1e4c3c7864b0c8e18e41ef83dd07b20f8c00f865f08a6101c246849f022e166c5f7899b23362c84117866d0c3e1354355459b8cbe007c1f1864b0c8e114c2048533080e127c246917d0c72175426a83d907ba187c117864b07be045c32384530f1e31146c586d30b36262c5818ba32312049c510461f8f2a1e3c336829b0d59166e3ca878f0b3619a435680dd01c200322cdcd811ac61e3c32386390ac236342a2859a8bab192c1ee83df07c6197c00f864708a6101c24f8117081214cc3ca878f0c720f6435586690cda15841178d63188a36046c6854517d6166e4cb803d16390c26184870c8a470dbc0d343698da60da2055c0ab0da214746c585018f261e4432e86e886c70f741ec912681570d8c8d685d50a3a1e543c9878f183214042918a370ade166c00081330f2e187c03f8495015602940d48b6113360aac46687930f1e1e14325863907be44dc26a8ac317f6180c05e8631020221f444b461f8f2e001c3c9878f12121e14325864107be0f741e984a3036605b4466861f022611dc5fd899b030e06345618bdb0c0602f41c4863103720db4448461f8f1e1e4c3ca8c190f0a11a460a861f13360ac435b88b30f4a225c31885f30bf2303c0a48ac2919b001c3c9878f1212008c01691692329187e32583df07ba187a3cbc78f0f261e5460c864b07be0f7426d84e90f2e2fec4cd84950c3f034c089459ba35a187c008859b0f1e1e4c484851d0c961904251864107be0f4c53281328fc718c43dac7d31192225230fc78f0f2628dc325864707be0f742268bef0b36045c4cd803b1889166e3c9878f121246b400b88cd0b1f147409945238a021e4c3c7890906c646b42ea864b0c820f7c2918a7f06de187c36b8bbb0246166c006858f158605843da84a3013602548918069226d163e3c9878f0c9619041ef83dd0fc600dc61184a300f2163c235807518fa2fec08980bd1335308e3c787930f2a306403f809b012a069c5b0899b0fbe0aac274810510fb1e943e347e38f1e1e4c3ca8c190f0a192c32386410c7211345f7856b09ca1ed4251807f00d2447c26a860317f51ed63c9878f0c8e192c2268bef00f2163c65a8cb9086a30b22cdc7930f1e29fc3ca8c190f0a192c323813b1586) (ReplayFast.packedGroup 6 0x13a40e880970f2630743c286470c720f2c22a813f083630442b38245038e060c0c7819115022f7460b8361194203cc89e42458cce03fc2a487910f1e242c00e800d00b6192c1ee83df00ae04544ce8ac502ae328407980bb1726081c0fb81f5024e31c404d840a827f025c33980ff0f1e1e4432583dd07be015c08a899d0a92242c5fe842d027e1d7456240ff8f221e3c51c878f0f22192c1ee83df00ae04544ce81d10f2630742ba831f02b61f5c44d88b7015613a415887850d75016e622805783b61e443c78793183a00dc07f876300b6016402b8b2314720c7412281cf0aea20a40af46298cc242fa02dc78f0f2226740e880ff09b61d8c01b81db0f26307405587850d7222cc45c88b5107e1f5440482451646016c3d08a38848b0c7411040ff806e025c20687910f1e1e4c60e80ab0f0a2fc42728571087a216c44d88b701fe2bcc4ce40ff8f221e3c5f8801d0a92242c1ef864b07ba044c20e82450cce03fa20ec0970a921e443c7890b083a19ac21540ff803a03fc2038095014e43140fc42458f221e3c8be86470c82354429f8245181510762ac8096848b1e443c7890b07da1bb45fa415d848a1a4204bc0970f1e1e4432583dd07be057408a899d194231140798c708343191c226919917e1025e2a487910f1e242c04b841d1589025e2a487910f1e242c00b91a30f221e3c04b8a8100fe02ac32583dd07be057408a899d09d20ac43ca86410c7213545fe80bd034205b40b98c170b8a1e64642866d0d551896247806f015d025e2a487910f1e242c04b8b9489c322dc35c44db806e1e443c78793183a02ac1ef864b07ba18a431284e909c226745fa811300b2015c05380a500fe2c8c51c8b6315020c741b587c482bb05743b180ab0f221e3c3c283df0c96191c31c83dd08961e8c35c84e909b613844ce8bfd17ea044c24784d48f4700dc3c8878f116622d48d787d518421e443c78793183a1e8618f916e8ec702ac3c8878f055e0ac45918059133905763c8878f235e1e443c78793183a1e1418f8bf10ae200dc0e7815d0fae226c05584e5116e1ad22a4c02500661e443c7864b0c7232846b185491ae613542568bfc8a931e3c3c8864b07ba0f7c08a899d0ec62fc4000890b194231142a4919901e6199c203848f18e11d8e3258647004a00cc2294755916e1c6e44d87c88e1f073c0ae46ed812a0032369c99d23122c8a368cd730b82331c2ffc595182d175602d8a38875b004400641b9824600320d0c1d1017a180c08087c30f8e239445a87e50fbe06e41d681a08a931e443c7864b0c8e0f741ec823108a62c8c8cd8bf08a4701ac5ca4501803e003226ec55902a10ec61f280150886101a1c9c6630f510da628e86e886c7237c0bfc89b0fc1047608e8a7b14da05fc522411d823a2a8c0b98bd686270bac167420d8f221e3c3aa41ed8f221e3c32086390ea217120c3c7950f221974348412b8886018208ec17902e22afa07ec33d047d03de3ca878f01bf19ac35540d181a224dc043896881a3020c0428a58815745f4055802507a603f432083df0f1e1e5406f8a7d0156004410681b30f22306c483800d226a45045ec8c130e6e1d546ca40ab841a03f4055811d18e502ae07b80fd0f1e1e5406f8a7d0f22306c48387930256061c376853d01a22f0c05541878f1e1e5406f8a7d025a1402095c7930f2204a409586ec823b03dc3c787950c960f741ef80fd022e2664106864107a6037c53e81b3120e191c62380f3194601c408e8a3500762fb40f68001003e128c22684c708ee061c07341ed8f1e1e541ef80fd0c820f4c06f8a7d036601c44839080823b1e3c3ca80df14fa241c08e40f78f1e1e5432583dd07be03f408b8999041a19041e980df14fa06cc483917d188e31cc0798ca301ee01c458f8039146a047608e8393001903de07e878f0f2a45f41068c730f22306c07b8bed03da02aa106c78f0f2a037c53e879118361e4c60c86d10da61c3a0f6c78f0f2a192c1ee83df01fa045c4cc864107a6037c53e81b3120e311c01d80f3146a328c08e812f80e2424a07bc78f0f2a192c1ee83df01fa045c4cc80f507a6190406f8a7d22fa06cc3c88c1b120e1e4c60c864706c62ee43698c4718e603cc6518071015600bc006801f08a903d63ca87910d29037e3c8878f0f2a306c1b785db039a03f4483879318321e14323864107ba0f4c07a87a10fba236407b81ed06d21d8c3b08bb90d9a1b4460485d5025e068c51a816d0aea0c7c0ad87cf0fa61eac3d18885112a0c4c5af827f0d16083400683b1219e14fc27f80df08d2144c5fc8c0d0bf618c42a484dd09b210344cc8bed009a02aa06fc1ed0f221e3c3ca8c1b06de03d43d088d90bb61e143b080f70f2630641b48bb907a61d8c3688c09039a1f740d183b1025e241c0b6831316be0f7407e827f041a00341ef8c1308ee05cc56080df226d0ec60b6872901fa1e543c7864b0c8218e425185c50a6645cc609420d8e521e443c787951836190431c807b048e0832189c7910f1e1e5460d85db039a03d43d087dd0f0a1e4c60c88d906d22ee41b787630a461b44604812f03da03f4483864b07be0f7412a80811332044c08b8023001a03ec1fe80d083db07b407b80f50f4223643ee87910f1e1e5460d836f0bb6073407e89070f2630643c2864b07be0f741e9869506d21d8c13f8bb90da2))) (q (q (ReplayFast.packedGroup 6 0x1cce01581bd01dd1b9e37382408727439410240579ae6015c14086b90cd219e46c887330482203c46088a307251cc60ae86590e611d8e85e82048ebb22a4329405780ae35ca39cc8a10ca51cce0ae8659066e1cc6167802b037a003438bc1290329015e3ca878f0d6212946c880570e2d1c762a084188e2f19543ca87910d1e1a4423c8255046d015e33c87170e7e1cdc02b471788ce218446088a30cf219543ca87910d1e1a4423c82550dce08da376c01903e91b9e32987390e62015a1c9d1611b1907b6320863907a60f2c1ad85c503da0e4c69f8d2d19621ccc2cc86550f2a1e443348d3d0d8e1a3c23c909a872735cc33486550f2a1e4433c8d910d1e1a4423c8255047a2044407888f1182218c45184650b320e4a2ffc00f218507b60f68d368bab196432a801b080d07b632a87950f221ae40f6868f0d2202a40ae865921010e4e8b08cce83db0a043ca878f0d62129432086390b8a0f4c1e5835b0caa1e44325868f0d2211e4251825503da08dc6be8cbd0e660e4a11bc679221107b61ee83d30caa1e543c882810f1e1ac4348827f0d1e11e42528669046e429437688a7111e218c2318d7d067a32f20aec1ed0172057432a87950f221ae42ea859083db19543ca87910dce07b438b807100ea19b468287990d221c5c03a80690c9619043ca86550f2205741e9868f0946095403886e703da32f42ff863907960d6c2e28d7d0e660cf41c9c23f101e230445186691af241dc6ba8119072635ba38bc6e703da19543ca87910baa325a0f6c4a502ba115c35c806900e219543ca87910d2219a40ae85ff0cf2115c32a87950f220f741e9825504fe1a3c23c846310c2218c460888f1146204411f833703da4294376c6ed067a365c83b8d948ddb42a466746e78dce1bb403a8071197a05742ff87950f1e190431c83d3079619b43588d0505021e641ad85c51afa1ccc19e824121322032376c15d0b211b9e32a87950f221a4412a815d0bfe19e422b86550f2a1e443c7864b0c8219a435c86b100d201c4140823d0d1e204440784790946223c4608863114611942c6874f0dce16642ca8d971b0e41dc1c98d948dcf334c667859320ee33041c98cca8da725bc4c680c112890576039864b00f619543ca87910f1e18e433584d502ba1ac2368c0bd017e2a5207dc65501f51aee17390b48bff1e5432a87910d1e17fc2468d2d08f20f741ec83d3079619b433486b919ea34f40388cb10f3234fc2cc867508ca218446088a320ee34e41c990588d73192c31c86b88bff192c31c85ff00de01a435cc5910cd613522ffc6550f2a1e4432586410bfe128c34745ff80ea164432a87950f221756235868e8b3b2a444c245918f2a1e3c1ee83cb0d621aac033c66d053d0196033800100c90abe3c682af0d7515b615e81128acf2dcc5c88b8c8aaf0bfc168839d029d114627e82c50229113e227864508a11526275912a89c313cc2ef864e89b71e3435c448389f6044a21dc6e70bce1dc216ec3e105ba09fa1b7c36f0ec110b632f8406883b197c20544098af2183c276864e86330fb426f8482848b00ac07241a78ad60fb421d41a1836e167444687ea831f15a40ad412583a2020c2ec81a681ef07341b58081034d03d61f485350a3102ae31887b502b5015e02b80ab004603d403987910f1e242c1d640ab8f221e3c3c98c1d07be192c1ee80f7022e26740e880ab14720c7c2ba81a111921f4c0ad40ab8c96015c015878f0f220f741ef80f7022e267407a80730f26307448580ab0f0a06e45de800d06320494605856d0daa1c7446388c9031d06863c787910c960f741ef80f7022e26740558785031f22c48bd40f780ae03d403987910f1e242c00b824481eb015c01580f5002e015c03481a081eb03d400886410c96063c07b84a300ae01d407a802303431e443c7890b001903de3c8879507ba0f4c0d0869481eb1e443ca83dd07a603dc07a81a1a30609fa07bc64b031e015c32084a30342131c07b41a18f1e1e44325818f03410c768718202831f063c3c8878f1216007c122c00d0056015a0c7c7910f1e190402b806907a60f7c03881b300e6000c1ee8c711a6e0914299813905ce33b413f818e848b015c03a8d7300e2331c3c8878f0c8218e46c085c10bfd083632f840883db07b4106418f84b62d8a0afc66f0aad04fe8bf83f481ff09fc2c84097802e01b4006405b802e04da02bc05b00ae1e443c783dd07b233b407f8a3902c23114118809723162c8a07fc7910f1e1e4c60e857501fd025e02b917d1b16025c2a487910f1e1e4c60e83dd07b219cc44083031b1a084438b82310baa03fe09f803709b603fa09fc0570f221e3c1ef864b07ba0f6408a82310da503fe3c8878f0f26307418f8c2101561e14622815f0ec61f5c44d84e080b7025c20687910f1e1e4c60e80ab17e213942b8805b087a216445a87d5184203fc51c831f02bd03fe02d81611889016e3c8878f17e2015c1ef864b07ba0f6401b8115133a00f41188b2280af15243c8878f12160f7c32586410c720f7400e8057022a267402d800d01fe32840798c71083a455403786d11b0103fe09f80ff0a921e443c7890b003a003402d864b07ba0f7c02b8115133a191c1ec8455045e199c0fb81f5024e328420580f3013631c209fc5490f221e3c485801d001a016c055864b07ba0f7c02b8115133a) (ReplayFast.packedGroup 6 0xf8c205451787d2145a28ac3e90a29229633c846488070f8c201442b87ca10aa213c3e5084d10a61f284288a330fa428c447187ce11c223ac3e708e91c9e3c987268e4b1e4c39247238f261c8a390c7930e411c7e3c9871e838f074c0e347838f1e1e0a3b8c7910ee11f8603687e088a3076422848a386fe4472450c07b22010a4e3368292906f00948d2421f843e0f0441b88059192201241ec3c10c62448441e489f82320cfa419c833078120fe1e0883f107922460de80e6911b01a408380b08e6701c439948858cea15142c9909090ab0b24098481d91ca2072427c02307591e963d281e29093227c329484180ee0d4c129451b87d2146a3fdc01508a51f8613982508f8f423423347c186a60b423dfc54708291ea61ac915a8f43013c32d46f7837a457a373c07304a111de0079154847711dc3f5823a8dab147c1fa4477809e0a4c689864b0f1e013c3ca86ab0c721ab414c84d504760d4c14084a51ac60b4417883e70726150423b87988a93013c3c9878f0e1a1c2c178854107250ff641887c087df440c10243df911e1efa11dc04f0526344c325878f009e1e5435586390d5a0a6426a807b07ce0a4c14087a90cb608ec23a83df226e12941fe85130a920fbc8628127004a054c8cc82f10f8e358a1f7c04f0f1e1e5435682990c961aac31c84d500f60f9c14982810f52196c11d83ef059d1ae600890c28a931ea429983fd809e1e3c3ca86ad0532192c355863909aa01ec1f3829305021ea432d823b094a145c2a083fd1ac50fbe3ca879107dd0ff614087950f220e4c17882d107df090c34a423b8c9618e426a83e7094a11e42a4851b0a320ff4689851d0a8208ec16682f1040a0e4c4008d45111e21241fb423b8a3a431401291990476104c6b1423b909a233c42083ef1aa1078655980bb1329057655880bb132503ee0088226809f19b433581e101f60f741e5804f01720a7c3ca878f0d621ae46898d37109e12944428d910cee0574373854110aa08ec0f6c2f103d9057669b86f7210a1e8207dc66d1a261b54140815d01f6094416882cf04aa0bc416982050ff623443f786290fc11b5636a86691b191b5633586d4910b0784430c7910f1e16dc3a748599156230a36ac04f0172057412981e10f2a1e3c358824f0cb219543c987910c72218417882c90dd6362c42c86d490c71d0c3e9c8ab11a91b568308d910d8e358c027864b017218e426a84a50caa1e543c88419109a214c46788ab1082230c37f868f219e1f4c6a884790daa0fda430c2cd05a61f4e325804f017218e426a81e10cb219543ca87910d1e1f4c2a4914c90b3150428d85492285078633581e0906b00a400641e18cda0782404c02700191f9605f80c112951e666b187e51b19078633481e08def0f4c1e5879906b5164683290f883c33634404804f0172191c31c85610d72164425281e105e21bdc42a885910c20a1410287fb11a2203441a88290caa0cdc164823904aa07ca41ac6550f2a1e4441a869090c333fc2a28d0c90b334c42a28d268def057432c83dd07b208a437b822e90ab013c6b18d13109e0e4a0f0c3dd0796013c05c829f03c2213e69b82851a2520d632a87950f220f741e9827f092a1a3a404c629101120a617382ce901319543ca87910d222024140825504860b4417882cf05a6344c676820510431fec46887ef03cd203e0a081309013057412983530f51200e00081568fdb079c3d2c65322ca1fb2027c66b009e1e443c791450f491fae1a980568f4b013c3d28ca08fa719543ca87910d1e11e43e947e183ce33b23e9c2550caa18a486791848f4b19a43d247c790aa08123d2c2990f8e057412983530f2a1e3c35884a5099a1e946b58d671aba32e46ac86c70b2e19d485147a58fc21f4c3d287e58a8a36023d2c7a5199d1f866c3811919a503ee12180fa8fbb00ac86247c78cb21f1c28d815d0f2a1e3c320863905321ac412984cd06a617123ebd16707ed1f1e32c815d005600342a087950f1e0a643588253094a13341a987c71ad6359c6ac8cb90d8e19d42cc90a28f8f196432086390b8a14643e387d38832213c468885f198e35cc3e4c6750b32119a3e3c51d1afa106442688cf1082007c00b8d5518f21f1623e83f68f871d143dad06911a51eae093815283d700ac0f5404f8cda013a3d4cd810232331a3d2c1191b05013e027878f0f221d441ab87991a251cc63ce8418847719543ca87911ac6106442788d1101a429c11d46e78cb211de2dc851a83d706f40ab4057860e0b42027c05702ba196432386390cd219ac3738c89099a11dc0278795099a057432c847307ba0f2c1e986550f220d6c167802b001a1a4424a81eb04fd1b9e335866900ae057432c86470c72328426684770dce013e2dc87310ac2064c02747a3914a194a027c15d0cb20f7c32583dd0056054400680e7002e013c08b46e78cb20574266866d0f2a1e3c358828108e619a41e983cb06b60b44178802b001a1b9c68f8cad1a3619dc19e86c720d91b9e3358479040a200440187fb111e20c44688849115220343d186770dcd1e8e008801f1aaa46641f947a19b22331c33b833d20bd1e1600a90c28e2f42f410146f78026430a02bc0571a6d159e38b82ce82470b34091814e83db0cdc168405780ae07b20f0c7930f1e159c0f086f70dea2dc20f0c78f0f26159c0f086f9171d)) (q (ReplayFast.packedGroup 6 0x18e42cf8d9110c214fc2b087991a622f922cfcd871ac6332c6698d8707a6220408284cd0c72191c6c888610ac21904366853f094a115c10482810f2a1e443c7843119421e646c08d31180630045ff84190d6a214442988ad0f7a21e444580c71ade18142e781190b3d22061048d870476220402787950f1e0f741e5829f099a1aaa630ccd30d86361c10482810f2a1e4463086610d2209546674c6199a61b0c6c3820905021e543c88c610d2a12544438c7119da096c6674c6199a61b0c6c38209110e0954140906287a7332c6c3823b19a6082414087950f220f741e98d231b2a318434a825504fe01bc23a8cb51a9235543619062996b08ec69186771aaa21842de8d9298c336546658ce11b0e08ec6918cd304120a0424a8c6104b6365c65a8d549b2f08ec69186c30cee333a6cac3e7009e33026a4cccb196b32d44308d48996b332c3c8878f0e9e16f408c8cb49b2732d408c8d489b0f013c3ca878f098a1aaa6c1c21504aa078a184c04f0f261e3c36383091b25334e6c5865d19a535f610487950f221e3c34a82430ea135e63c8878f0e9d359e1f28d669aeb14745fc4d6f8d8a147c2884d6b805210aa6b3c0290759359600890789abb09cc036824e9ab335646ca4cbf805e01cc65f4d598d821b146cb815f1b0d351611e8d0d84aa343269fc053022d34f68b383f49a731c0442c87a29a63360428f8d8a9a5b157c89d4d27a1de078a68fd0e908c5346e16481f89a1b11e434a4d058f4e1c3a3d0c65f07c61e821b4c36907e903fe3ca87910c9619041ee83d301fd33fe037849508e5334e1f387a0999f419c835823d110d1e9612d87a49997197c8674cc787f21052660c6610cb531168c58c448413013c1044cbf80220f940064cbd864e1c921dbc1d1112620ec43e87a702060edc3874cb9800e000c08981110582018a658c1b306f604da656c63d0c6a160c2be9130994717a464bc3750365323e2ee85c499130e9c0e34c858afe15dc2124c7d92c227b401c8aca98f303bc0738c73856e045a635c303041d312e00981f897eb14745fa4c47817e040a616c51d0a2d309e30b81c698470fa48aa4c2186f20acc1f04c1d8cd610a260dcc6b18ce0f8260cccc1197e0f8260bc51f0db12396833865321ae1e744724c1582c204da609c4ad08c5304621a8dc6981f151420b4c0d85d20b32605c19f011d2b1656288649813150438040b7801e044a059c0b7000602ca561c4bf15852ff6007806297f70c9c3914bf98ab2145a5fac58d0a312fc621782152301239625688e48f371e6c3f848e591ca10522a1c4330a86105a5f7c06917292ace1428ab321f12fb6140820497d7419c32990d703d211945edc58d17b52f762a0841697b714645ecc51d07ed06862fc81a097af156428d452f8a5e1462482c42f12092f1e20c8b718a822dc25dec3e90cb52eee2d185af0c9d2ee600d8406972714b428c4b91a1622b025c7c5330a2d2e36298851696e7119c5b8c58d0a3528e6833865321ae07a451c4b638a0e0fda5b0c10901591cc632984ad0e612d7e0d7819496471ee404748d986ae2362590c1191db92c7e3b9870095e70f7c4084ac58f3e08f2561c43f08512b0610d81e295670cdc84b4ab1894a1cca554c58d08cd26362529090905f12944c6433f867e06dc3f4882e95030a141024a7f803e101a53ec86d112529ee839841694e304647744a6d82c22996008806294b3419c142906b0479291610d90ba94730fdc2838464946f0a1411e4a3582c2018a111c22303e12676256908f08c50d460de8244868b0d14167434986920d441f0499b8b1204da177c2ef03f1266619b823e932f03cc0464995886a105a4c9c2eb11fd26363b986b2920b2414214496999b620f24a5c1191e19251608c8ee2926f4224231490b8606458a37fc739117e1bfa484c1191dd5241e44c88e8920b129423148ff86ae0b3a472c463085e11e420348dba18e0fda46cc06b0352066a460c3e511812356221802900bd234e08c8ef091a308fc455c33711552326833906b047e1fb445dc33711752306019915491770b4c16748b5a16222ae16788a785a6079a44ec4ad0831226e0d480170271225e1c891168343072c0d042dd86f20b72447c1cd223d08361f1820c910f08ec69b41a789be069a095c0150255063e0e7818e8633174c18c436f8f120dba0d2c1cd0349068e0e681a28eeb1e1c3ba47778f0e1dda080c1d102011ad63c686b482b7073c0ad475f8f121d7a3b0c7890ec121be44d888690b7226c43748319136216a3f4c89b0fd11ece41887b28f73223c3dc47b1911e1ec2436c8b510d921a645a8868903f22d440f4819916a206243fc8c910fd046e46d811a90cf236c433488b91ca222a44ac8ab11751ede46087b68f5f23443d74653914e194a318c89d0c61224e44b8630907722543184839912618c21e0c83b07811f3641c83c082371f3408d41058f2a013c08244e587c642da0dbc1cb036d040e0e881028377072c0dd42af89ca0aba21dc791087515b60ec856c89070764241462580361892216c3e3085910761f1841c919f1e348bd48cd87c62f1a463c033229523162bf912c918707548a048b383a644fa454c4f3225d1cee00c873a822f076408b411183b2044208ac1d90229101e1f184068227076408941b383aa06ca239c3e708e510161f184048817) (q (ReplayFast.packedGroup 6 0x43a487a90eb03fd43d60ea81d710021fe40f490b107ea079428e90f385a604d2874c001000607640e990e895db07640eb8aed142200e44bc50eb85e2053a874c2810176039462740fb87ae0f6c00e80faa19f0ca4190821081db006413d81f881d703ac00380eca18f017403184fb0ad942fe166837105a142de190866103ed42d6031805d0af213ec32750b38012002c16082b501d11e5e3878797020542a627185d31075429e1f183e50c6e18d422550a586460ad4103822e9a731b0469c5093a1260b4484cc39d038e42462aa9090a1270e8c0a581c72123183428d45d5891e175213cc57f0aee10aa13ac27504f20f82844d0c707e910ee1be843aa10b01d42638472a0ff133423950778af61c7a834c66703ed41961d58619038d418e2788116820b09ac127825117860412830c60b0e9a1e0a82cc3a107320a4a6a8c6071aa1364623e83f29b1b184c6444105803209ac0828d8d1b2207e26cbc07704a13656140824e9b230dc46c84d938612093c1cd8d91856a0f826c6c26b0032041419481f89b17184c0e34d878abe05526c0c07b08e5088e00982229afb1c34389857b0e4d35e621a83f29ae71824307851a9ac716dc28d4d5984a60dcc1274d558b42193a6a8c57909c1352619388610e4d35162ef84a29a6f0e64698c3231a5b0aec1b983e08d6b074c0eb86b49a47074c0ea83530329347e00e81d503ae442a689c3550b852f963378be49a1b11e41fb4b9197221fe2676c01f0265271e0ea81d70265248e0ec81d303ae28ac49180bd138d3386348869306fa334e2f58770999f00948aa4ccb8aee32d6307864e994319a43bd870a98e3000483887af20b6105c02382030a820564178815498c316dc23a461f822e044415b861e97f71c1c5fd4c458af61c92610c55b0a2d301e1988726834b176c8b890e1102a1d840d2833d04c10aae15584da8e1318441d287090f053016246847294a7294c041808712bd294e529808512613006162811697ff15e42c3815497cf005c0984be5806634b25eac61311652f3e2c48726979b16dc28c4bb9893e2ee25e1c06d049e0e6c1284bbb87521aaa579c5df0bca1462562c0b5015e0af408a404f809e3082552c04f17750d26027834889c3013c2704409809e102216ec04f05b92a8e0278aa4951f013c899464f809e193a1f0c04f07c12a36133824e951711e42528472904f1fa4413472d8e5a2af253cc79b03cd22f61fb81e911791ed63da87428fef1fdc1fa4a73894a105252ac06f07ce2f12448c3970eed223630283971079221e4718776910329cc556817117991bb63768a5482f328ec547817915151f7e05e80bb07f51f6e083805e8f4321f43ef47958b26426a3c9c33d048115261f185488f230bc418e478f80e2224239ac6c70ca51cb65ea817114f11bb60b98a8c8d6b0c0c0a7464b801e2232323d09d0fe918e685881e48c5311f45f9461f80e6093a2cfc06b035202d21eec6570a450f6603783d3802e195c5e143cb835204e21b6c21b06390da61208af3018d0d663968aa2861301ec128429380f6094a104c06f091e11ca0c3c5350a2d057e03a86b8825711e468f410584d61bb207fc7db06da06da070c0330851013e1e98d73009e038408284a51a6e04ac07f818706b2057c6c5412b81c20414268804f1a6e0a4c689862907ba0f641148ced094a082414087950f22197c8a1869108f21cd41b4885f20b6080462280290255092612a8ac081ff34dc3238d50809f0414252888101c208cc1e586790412041425283e50502013c3c8878f0cb6197412480ff1ab1092636183088477007c8b5415f82be2fca07fc74f0ea2163419b90ea81c3092411d859f0cc2197c8cc80ff001e0414124842f07a60824325863907ba0f6426a80d70c3e038411480608c3f0f4c32586390c3e13522cfc20905021e543c8810522861a44252847904aa0fec443454980420032124c7a104910da61e98d7308c6118433a858d1af23642124c59f06d20f4c6b982491a6e15245628d8a86d30f4c6b982491a6e1ad44228d510f261e4432e8368958b057c44046b58cf2082414087950f2241ac86b823d1a1a118a0afc6c10d8a36340af8d808a93092469b83d31ae60824140864b0c72358c2cf86b50cba362c08284d50536344c2a48d8d0d82220235ac2491a6e0f4c6b9867904120a043ca87910d221ad434746418d82194a124c1870492362a0c3c3d30f2a1e4432586410cba061c34787a984e6128a124cd510c8e0fcc84383590492363436088488c8f0f4c6b987950f2211e423e869504e631c21acc3d31ae619d46c8829306b2453c68942498d9a35441e98d7304761e443c786470c82057c3d48d811a620d6429f8d910b26301c6028be70e5e09245e747a98476057c32086390b7e1ea42e048ad894a0e4a1fdc67907f5222e87a82009103082414087950f2219e43ae8bf30f3e3512430c65d0cb51e6617882d305990d661e9864b0c8218e46be8d79094617041ac87e08d6b11e412a83fb958a118a1e5c209009e1e543c783dd07960a7c26886aa849308ec1f283d304121e543c8864b0c8e190412482430d2a1a441fd84550946173e014918681ff0f4c3ca87910c961904251918301fd167e02787950f1e129435543d39b0e08ec1e98c610cee34da1e9c88107a6191c3258ccb1b0e112c66986cd0c82) (ReplayFast.packedGroup 6 0xd5416745438a8a1e8c32987d710f21e742888543181e10642e6843108b217d425a8c95192229f2543c06f235611cc2c684a521b6144253bc21b1582080412a8d9494eb1ae46dd4a6b898a11cc880803322d123862db8c6111bf332c88048dd9a92235e2c08516919f177432748af802e230244bc06b07a5223633a865291030464742487d86a60b3a435c0330855204e35c8db68fef0d543f047db82323a0a3c6c1d703aa04d23c4c43504361fda249c4930c9d1dd66a891008ec316dc8cd44258afa10923aac265051a093a39fc78711191cb63c388968e0f074485446658cca34c2381c07b1b250c7e3628c1685630ac418f46e3864642da368c48d2265188e0078cce8c3f45c430f422d801e1f6a103c6dd040d08ae11683d50455167e00b859e88c719e4231436f8bb60dba30ec58122e5137601984dc8c3701d489040ed8cc203b21d5c3ab2289172603b8d228b8f0ccc5e745758af62fea274c4fd1801136e32f8bb8895f0e7c83043afa1060b321b0c4f102250d6603d847486770f94339865a86730d048a0431f89d204043aa919e8553172431985c6854b001c0b0883717aa053a130c3070599081e1be832d0ee218f439341a58bc21dc20bfc2b3053d05e615a83a1040e0a7a092c655090a101c276847281ef467407b818101ee46740bb919d01ee074c0ea817d147904763f1870e81ef075407b8a6b233a074c8c240f7a33a074c550918102e204940bf80f7075e0cec8c58a770aea0474396918306de23743d3870f233a2a840b881d303b225348c0812502fe03dc1c38a95070a2a6c01b8039214a2a1a08ed19d154246040b8812502fe03dc8c58a770aea074c0ea838b023a0e1c54a833903b225341b081c90d4229d427481a502f21a3455680830bb2098445b871b10d622640808481095e1aa4557426183b2074c467894c834b13a40408261102a22bc26d417f83b2074c8ce8aa102e225340ea878d0f1229d455e86810d062ab40598083183d04960ec81d3233a2a840b8894d054a0ac454a8a750d4207640e9919d154205c44a682b114ea075415481790d0a2ab434191830e5a0d841ac836f11be05fc09240f783a64674550817106c246040e481d507a2190c07b861d0c4615a42b78575156e2ad453b87030dc6047441f91870e521cfc36d877081ef074c8ce8aa102e246040ea80f706220c7c18b8a9b14ee2a5c8c4811d034a1cb48c1873f06de235c471861b0bfa2adc3838bd28c371dd43798bd2834b0f4432186dd0eb21dc207bc1d903a646745508171129a0d840e481d50f9a20fc892917711c243840d2887d01ee20f48c185d911021a044098a7481ef4674550817103a607644a683610c36136c53a80f70e5a1d841ac869f0d421b4455740f783b2074c8ce8aa102e225340ea868301ee05e243ec1c915420d8489281a50f9a45dc43e81d903a646740b8894d03aa0404040808302f22204342919f14e906960ec81d3233a2a840b8894d06c2075427184e9110229d434086850e5a05e404081a4954346740e9816f154129d60e981d514ea05c455c4bd38c920f5c3924a77a33a29dc5e9472da33a074c0ea872c94ef074c0ea8a76a35b074c0eb800102a146ae03784748fdb096c3f651a78d0e196a8b6c07322d94696334886090270ac42748813233d4686266910080cf0f6c1e48066a33f0ac426d519d83a607540cc8cc4a33701bc24a8474a3330d9c07f519783a60764122458f8b1e0fda55fc4ad050a0fea1acc3590e6e1cbc55f435986b22a828c6c28103b2074c252918ca32b0f040bf81a2a31b03ac05f8c7a912318144484c078ade056a371c64903a60c6c18b8a87152e1b8c60351878c920f5c0e988eb11c21dd437987230d9a1b6c8c347038c920f5c3818724a317074c0ea838507162a6c08e91898c920f5c3828724a30f1d7c55e518582f6290a55dc7d902b529de53b81711575460e0b885db157946060e981d503ae27240b889b2a2ff21f43e6473f83a6075439f872f0e5945f61a182cea2f70d04167514784b6078a687c6590046451a620cc410436343a8bcc5e303652ff60898bfd022945ce19686e30e4d45c615e8116a2df123423a516d8532094a8b4d1571aa230728b3c42b09da44ea53cc65114f145962b684f109fa1ac28b0c381056609fa2a3c5470825457623a84eb2201456e3b287569ad7110c6b5514f86a620a28a6c51d0271452e1a98308a28b18643c151438b72146a8a0c29505160f8289fc2cf06420b42698c39903f234c48d0513d888244a2665c4eb15e6146c6658518a2730fcc22d84148a2b14ac2a88514a26f0d3c18082d0a0f7003c83d5133980a182423a5131805e039a897c77b22b944b61788152a25707640eb800f21ea017a844c51f211235ba893c14f02a600cc2b0511d8056039a6add11d1ab544860ec81d3005e131c07350f5805219240ec864d03ae112c87a8064a23f10bc02f511d8b7232da445c21b11162b0288bc21b2301442e1eb83d107b60f2460d85b918a1442665b84351855440e21a81fe89bb074c0eb84dca1f7349421a8c32a13f229433c909e81ff03fc0d150f587ae0f6c1188027045107fe00b81fea1d30b240a74c5d84aa079a612c7a702b507fe0ff80010d6907fe00f8c5d00020f5c0ec81d307a20f6c1e481d718ae03ec0328c25003a314c10d8955150a))))) (q (q (q (ReplayFast.packedGroup 6 0x11f412d909e9fe316547d54fe59fca1b2c3648ff09e4b3c943648f1aa2432004101477588521dd489d50e18eb61d0a177c1b3026909a613482ee8eeb186c26387752109436e13581f890df21bc41250b781e20102854d0350d8e40ca844d0cf009d3c6e78c86c71e35420e7b886c71ee53f967f286c71fcd418632a855f0e21128624c84a09d9b19747f44e878cba3b326d9c65d204524163fa836f83d2427448283f286c70d8c1b74dad8b7a11d26cac6e50ea1122608380ae885710ac2d985a7091110ae880842b08e9364e1d0829e920f241c4484d75864e1c9a3e3c4ad0f8e2272556c65f155935ce330865d1ee9207640e82889aab19747d94d498532357269cc65d208534c632e903694e729cc8554d238cba39c2667c65d0cbe400238ec4a50e39331e32e8f1c843f0a8c10f4c1f86fe09425fcc2c106c12f2e02e848300c522e65e588b897e316f48804a35886a28d2556c65d200d28d66638d7891b7085402e45cf886a1052261c05f17e201721ecc84521ae11821e5c4350f7d0ab615b83e0806b0ab41e5803507b11286250864e846318246474035898600d432a8230898700d432b8b9487b30f2c1ec8d75055a0f2c1ec84c305a63a3474b88db0b9e01b475f8ea50cf228d246dccb503ca3afc85888490cea2ab2261cc9f19fe466c2d08bf9098614ac24443d9855a0f2c1ec8e8d1d2e236c16985cf196a07948588849183e3afa65ac21b1b6d12e60d48132891301bc244864f097211ca2e7c6570b9d0de61a0837904a12eee88084730c0e177c2e1442b898612221e5c2ad08560f2a54ac32d0e4d20be34a8451016102b60ea81d90159204e23986090b8510ae00b8655006210ac118d0cf0062195418182d10422084c152823087970ab41e5882f1d6a204c28e8cb517761fdc54a4bbb8a2e195c00b8bbb0352148c0a181329777005c28b85190c0e171431f864315e617842f184d502660cac5dd8695016605842284bbb8caa19fc13e8bbb0d5d32d628e85190b1a145c2a086531d7e1e7420b83ed213532661aa82508e7f072c39f48139d6a147428b85410a3216dc746806f05a6125467f84a50832213483890b10e72079c12a8c9f1da219dc00b8ea5016a2f0c3aa837b102520be75a82ad05a6195c4178e8d1d2e1e2475f8db7146a19e47528c9580da1ae2630c06d0bfd28d600788492162421c0f283f5042a10bc2ff8007146920be15682d300de3a3474b8789105d204e16f83e087970f2c766851f1d890f2e75a88131d8a3afc1e58c1f8cea19e476887f71d49204e67f84a51d6a01bc32b87bf086a204a60bc30722c5305623c918e98031ae46dc4bfb8742013a249c39907c1122624484928a9b19542a64bd58e962f522a6c54d04f2145a5eac3770ee108c615a823097a7166484d4bcfa202457465a4bb98ef61d3a5b9c6550d5619ec3a74abd83ae07540984ab9856e045255bca8f02612ad61c18a8f0ea12abe6b984d484fb09f413b83e0950f10d46db42ada3520ab252ac4f109a910de262910122d211ca215c65723250f4e21a83f48797194c0f483f50cae10d46db86230fb50ebe2ee85e508e90ab674683af08560ab452a8a871aea14741e983cb1d8d0f4e28e851f1932327475e83d300da016c751815902c219e46da86530eba086c3d890d521ce42ec023804103ca078c10182a1071a10dc08082d505ae45fa543c51d1d6e147c5438eb294ab147474c8e930a3e2fe474a442b875e0ab475a842b14a92ab632a8c9f1da2231c019855917ae12fc28b8279154910ae2ac842a9543160438f442b87a61954003806d085610bc1fa81e90ca62a5675f86791d4929f633c846694ab0f4c46dc06b0fb63b12407c1191d0d0ebe15683af14aa147403786571d6e147c5578eb2875f2ad415683af0a8229f4646880f0a36236c28b4a7d8caa13148a4480f9d66195c08c8e7f059a06a42918017101d0ebe1d786551d6a131446348db8b4216b453e478d8aa214ac28b43af80de0ebc7598c9b14d50ebe037878d075e3ada3c6c06f1d6a19542628033220210a42c6842f21110ebe262910108e6163423c88db0a210ab67468261075e2a84556878d0a3a0ab42a085171d7a016c0ac81611b6a10d410d80470f5e1eb44218739109a44e2156c51d152a2adc55c82ad00da016c0b08db30cf236b255cc4350436105c42687ad008e056402d4ab78a3a194c3ce909d082e10d41f685190b1a0ab40018465182a36ca156c5170cae005c1564a959d7a005c54a86750cf23b2c3fb8ea2952b194c3ce8417086a04dc0b08db48f1b2ab428e878d0a82145c762478d8a3a2ab43c68ab5152a145c28c86070aa2355255ac06f097612242394a9580de2a5455a84350f5a213420b4ab5952a005c21a821b026e05640234aaf802e145c156c2ad026d2ab628e851f0797005c08c83cb1d092a8628e8e990a3e3a54543c0170a2e04dc2a1c14505990ebe74b8543150e3b3c7668ebf075e19d433c8ed10bea3a921d7c65303d242741fa8ebf075e3b12543c06f19fe12943df8435105f17fc6db4543905e3b3c543854295370fd41fcc3f9181d2a1e75f867502323b4447f8e82905f125454385451d9d0ebe1d78541081e2dca1d7c75d21ce194c3ce83af059a0a041788655083220bc69c4a97886a1c622ffc6570bfd2a5632b86b91b6929f6295864e8beb) (ReplayFast.packedGroup 6 0x459204ec221002607440e581cf02c2243c4798055016e08cc0c5804b226a26fc04e88a8831709541108013016e1b8c0e881cb039e058448788f300aa07240f8837b023e26ec11a818b137d088602a81ab04410276025809d02f1088605b805502c2072c0e782330442088c4dc801103a2243c47981c9055a2a3c2499135064626f402689b703ba0aac4e042ad816e01540b081cb039e08cc1108223137200440e8890f11e607244df82351376047c1908323137a26dc0ee82ab13820134241809d813a457a155c1cb039e26dc0e8890f006e10bc09080631396008c6af422386fe09fa110c1d10396073c0b0890f016e0af415b89b9137608d44df801100aa072c0e7816111e6062e012913482430ef41dc82af1172088208fc3a10559032e27b84a2813b062c006405582c2015404e81cb039e23cc4274055813a02dc0e781c903a2072c034805502c2243c08580cb137608d44df83750926199202ac09d00d202dc0e781d103960154487893b06fe048202ac09d00ea01a400180b70466073c0e481cb02160334111837f114609fc46181b30dc619842f78a8f07c20e943a98055138a270c4e489cd137e1cdc4d3405580aa047c0fb42238396073c0b089b8813b058404e41218466189c1dc83b503a2072c8bc81b3023e04844a685ef127e25244a786d7055625041cc835b0e52088a155c6d70c4e0ee41da87370447208c3af409d839e07440e5890f013a0dfc051891d0c7e06ca04ec1d10396073c48780b7046618bc1de83b9076618840e48037137202744df8235137605e41d082b7053e26dc0fd82f507c20dec4de81dd043a20141118ca711ce22c419e87770556273c35089ca813b072c0e789b903a2243c47980b704660e6416489bd0cca0274048810d001a2024025829f136e07c44dd892783ba31fc1428cd4923b028c2b648a9846a26ea05bcd3302c202dc03b806d00e6429c45481cb039e07444878d5f000e000c48e8cb90c7e13dc0d9837f07061a5248ec1cb039e07444878d5f00b2120c86383cf036617b42f786949153429c69980b700e601b403b807b000e000c0b081cf03a20e8c83281c70c6618dc3068617196206cc65183cf0706044c493875300be249448f89190e6e22a46bd84591239429e69980b700e601b403b8161039e07340e881cb133e24341d19065038e357c31b861702262ff615b86b0934f11646bd481780ba0c8c8f140b782c2073c0e891e5074634cc05b87e104a6094413882b303920f8419191e701aa3fc205bcd3323ca05840e781cd0392074440b827104e6099c2498911016e2432488c1850ccb328c0088136816f4794699881704ce05840e781cd11e2199442780b68ccb07340e791e51a66205c133816111e209cc861800100a606f40e681cf1356052c1b089b1135e109c33248179a6647941d18161077a0ee41da81cf039a072401b824f23d2244406a8bfd11e2268c05b917f09260f844d38323102e268205bc3a3038e009431b80b700192ff606a83a3030a2a3c0e38323004a18dc5fe8011214e0032488c161077a0ee41da81cf039a07240e88037121a244c1ba8a8f09260c8c48b8911102f077412f8817100a08828f4c1cf03a20adc8f3c8ed0d7147960e78161039623cc35c51c5856e093a6afc4fd238919962078d5e85d30ba433251e386fe0f8415d82bd00b9478603786b883330b2428d8519025a052c0cc4ce182820032249c3210925326635f8ce097f70c8464c8bfb21f9456e3b2915b0ea2182c2ee85c086f301b41bc917aa35f0be4889c2df059943de3d881e9008e0fd40ac90698a3a04da7f8c0250022058486345e9826204dc2f481b29a6f0b3416781f71a6e07e2772c21b21ed3b7e14b91ae8b2f165c7728ee10b263b7a2cbd1130b32165c7b14021804241a27d3c5550a353bb67768fb11dde16647d34eed9fe2165c2c98eec9fe33fc477b4bcf875e2f3a8efc5df08d217128eec07b049d476e18387128f5730842ad83070f5609828ecc6690d5d475e17a803123aa0b3260fc077183e06528eac2f70656053a8e9c19523a30e8c16851c986ba47228e7c5ef036547362f78770a39717bc6ae81b2a3930c544194c6b806231aa125c35300ee092a8e3c077218547161628112a3870d2c1aa87828ccb199416740d3815e13c40698ac487031a4c34783810bce1dc246fc8df08e92f3e2bb8bcea38317742bb86070c9d35466a89128a37f266c37751bd88fa11928ddc1a9032d35462058d510a313b6e03c807b1db50db621a836c806b01fc01a472d8bfa1cb255ac3cf156903f633b80fc84d3007413447938cee1e4a3aac06d0ea908b6011822c91ab005446a4dad80f236b25f8c07917e145fe03b917e8d6b00c435a51b9801e041c01180608e3701e403d8ee68b0f0f9c01780f8884b161c21241018e3604028dbc1a90329360e6c1864aa3670f9c8d951b5802e39ca84ac3e5212946be14683e0a3531974799519f898a455a8cec19f02b204ca082c06d0209462e7b386791e851dd603a84c7005e1dd28c4c7650d2d461e27480e8a30b1d6c12a8696a22344443875183a302406433c8fd4a30319dc33a8fcca2ff09c41a38250a2ef19e47d35173858208a23f1c273092a1a4a23fc47f0fc545a63b286f0a2bb085410151459ec619d47b95133a2663f5c33a8fe6a26719dc33c9034a13f)) (q (ReplayFast.packedGroup 6 0x3dc123824304aa1a2c34683f100560fc445081d303aa065c1f586490c9a434c211844d056231bc6218c9f03b2074c0ea80f31262250c0b78cc488230f9c88243f191420f9c0e9847903b203948d990d3082244141f8441181ee0f9c86282eb0a32124a1f8c64907ae1c941f5864d08aa12940ea864303ae04d4375851d0a7e146c2a08421056207fc62183f11086211483887b70822265c646449387d619240e981d50c86075c29f90e90269120e28f918e876b0fac0e981d507a2193432183c904f6128c345868d076a11a423584c2876b0f6c1e8827b04fe00741da441f807e24821dac41f076a190c32683eb04f6128c1f3868b0c92003403a90d308aa19b42418c1d0561107e018827b0c8619341f584a307a21a2c34683b5000e074c0ea83c9083e124c23484c381ee065c1ad90d3096f1a943a7449387d6192432684550056120e1e4817f087b327c14dc1d903a60a6a20fc3b500660ac21dcc66f0cb50ed613d86430c9a0fac25183db07a209fc3458025002619240ec81d30c9a075c02f844b21a60ece20f815081f30f9c07c43ad850a0802158cc43086a358214dca91053625b40608942853707640e9859c84f709ec24a8d7084f70fac12a84790c7619343218457094609ec13986850152026c1da83ad05623364671829b1902135425683fb050219b4357429b83b2074c016829a85630eb403f81d903a6464c00483b305620a6e14d80e4856319341f58649089a196422b863b03b2074c26a86af05020ee447d88ef1206240405e82b0877343ec1fd8c9f095a35821dac6430c9a0fac22b84a30d0a1a34345827304f6095423c863b07920ed40bf83b909aa0ef61f2910687730fac32483d70c9a1abc334866b0e4a112c89583bd077219e421e823f066e03dc2c688a52116426c42e851d21621ba40f386cf1b1110f6408880b20d607a4858906707ee079c367851d05a61bbc6c443bd99ae33646408abf19c50ed6321864d07d6115c251809b03b2074c88e84790c9a190c1f58457094609ec13980a90136095425284d1232e0a041fd8cd9076a0ee61eb83d107b60f246198cf521f6445a1dac25506f50ece0ec81d709850eb61f2910c86f707640eb802509850d8629b853b0c9d0bd60198d8681f3008c07c42af873e0d6a155c5811335088e23e908a84430e748e842118b06054a0e4c725188a235a0d7c211056a084a0c8c5e70e9d062e2be85830a2d06162bd8a94830715f40ab41798896114c00a841c824315e482b411f8aee179c32740d58746055205bc37d0ee102960e380a380560552048c7490f050166012814e80ab0f9c4bd4051881e12da025c161016e012c04881cd039e072c4cf814b136201441d181d1121a23c4012800d00aa268c15e809302260d84241863709ee26bc21389ab038e26b420780790322355c22c89b280ab00940e781cd009623c40e5899f016e02440a589b100a200340e8890d014613ec02c8d5f02260adc4d28235135222cc30c805480b307340e781d1009624340518059004a23c40e5899f016e02440a589b100a200341d18233021a188c04a806f038e26b43068617136626bc22c8c91014a2694181829e814b0a041428c6b1a01028e01281cf039a012c47881cb133e02dc048814b1362014400681d1121a08cc4d58063058205e44d28235135222cc31b860d0c2e044c4d989af084e0254037840f135a11646ab4051839a073c0e8890d0c5e18b401b800f00a2014c6af89a1135626d405189a30242096c63640a39abe26d415e8361135e0abc20788b7106210f2048c1cd039e012c0e8890d0396267c47880c90d71012e02583a3012202941bd81c906420f8406a810b01b2060c08f82bd016e0b2405181cf004a06ba06cc1c70c6606ca06ac0110146012c1bd81cf03a202dc16483a303920c841f080d5056a009402e40d5830a0882052c0a3009602dc0e781d1014a00940c5837504460354476822101b20eb206ac22303160dd406a422383160dd41e780a5004a028c048804b074602dc11981cf03a20aac0bc82210226014431b8223055b060c0e342ab8146024417a40d5804a0294051804b016e073c06a80c9035f0044111418b80960ab401280a5014602441d180b7039e072448882ab07c2060c008818b035e0adc17dc2b500b90ab601280a30122012c1ea83cd06460ab417ac01117950ab60de82ab802217a2111c18b035f06bc0064221922a244c11a8918814b028c048804b074602dc11981c906fe02940088185804a478a052c3d504fe004c37140a3827a012a04ec3e70cae0f8c34886970bda13d42514091809604f4012800f039e0744048810700d223b4006409180960e8c0e4809d0146024408680a5030a0f841c185ff0d2d061605b82330096027408681850122028c012800f0746073c0c5800d035e0bec14f41af91ea08d447b418b91f200320c2c2f7151d0276012800f00960e8c05b8233039e07240e8881700ba244c1918179122a08d448c8185151e41940e382c300ab185c358404b816e08cc0e781c903a2072c02a8161121e027400781af0146041c08689b90316009c6c989bb046a26fc249804b0396073c4de89b9136e07c4493418b839e05840e5809d00aa01ac00788f3001902760e781cb02c2088400986e303a2243c04e89b9057a07241bf83e1074a047c479805522d6) (ReplayFast.packedGroup 6 0xe4c63140dd82323332033c6b50b1a192431d81d303aa190c1ed83c903ae009c06e85c10b7e019c8ac916311fe1b5c003807100d60bc41838151053e15842a0815d138e147419d83b51a76329463a81ef10be416c54041ef8cf216340f743b58a3a163432481d90c86075c1da8d2f0d92144443a905b1a3e0bac1018cd90a7e086c46a8c32876b16341da8c67189e1b2428890d915010ed62c686a10d920ed428846a18cf2326c249825b0b1f347c67343b58cf2430219dc3db07920a7c6848d17190633cc62b86c90cf2144443b90d703df229423384a5041505766b68d291aee340c64986c91502200443d85110a3a271a06ecd7109ba009c35a858d07ae07640e983d10c9a0f6c1e481d701ba349467a815d155e0a7c64384ad03de1184411885f0a8241c482d815302a210541788025040630cc01e803f123d07be0ec81d508f2082c0598c5882bb0f241eb83d10d6a0f6c67a84dd1a4a074c0eb802b02a2053c2a0851305e20ed41f840dd89ba0fa401386490c9a057401580dd03de318c034907b09ca02b422682b103fd07be06e815d005619e426e83e90b1a07640e9833b048a039c0068281094a1a9c23390ed0cb6219419b879f059e19cc0f7825b19c50cee0e981d702ba00ac19d815081bb03740e981d702ba00ac0a782f102a2144c2a0867909ba16340ec83f100061d4c2c7898d01d5163e140820510021e7420b842f041a0ac21f8c02b03b2074c12283f101cd03760ae802b09ba0fa401386b519fa037462b806920f613940568c31115a33e206ec1d30d6a075c0ae802b02a2144c1f4858d0b1e03741da861881bb0a0433c84a501ba1a9c23390ed001a196c43283370f3e0b3c33981ef04b6335a2c7c1d30056076407283b58006271a0aec67909ba074c01386b50b1a07640ea864d07b60f240eb8aaf053e05741da858f19fa32ac25687c70a8246b40a88007004a02b46188c5701e624cc0b789468b1f19e426e858d03b20754142858f0d42229423c820b0166318a350c85f10ca416c323c79f1565163e2c684ad08ce0ecc42f43b582ba13741f480270b1a32344188c8b076a313c03e847d114a217435c90871af230a21dac1d903aa075c0598479114a217484380170b1d057601383db07921ad414f815d193d078610d8c8082bb18ec1e481d30f56191c3c1864d09ba2abc33c83e90d6a163432483d703b2075432181d7076a065419b88b1235a054c89190c305e222dc45c84ad21da0a140f08d171862315c37a86a102ba128c5c68722917333f421ec43d21f122de33c81d90f8e33f46318c3b050a03cc4b848b18cf213740e981d50c9a075c2a087c719fa43e4142880d1022416c102909d05e222940a7805908f2082c0008ac518c50ed60e981d503ae000c00383b4915b1924326840d115909ee0ec81d5015a09ec05748ad889a440a19dc003067522a60ec81d312aa02f454240a983b2075c05448a383b207545298a6f130602045a1483183aa075c2998cec904712b444e908d08c1205e246842c867707540eb833a9013086c65447a9843608023afc0110ea707640eb805d00be1cde10a842f06391ba601281508dc731242ad8c3e8daf000c31d81d303aa190c07b81950b8119960e981d70cc91a860ec81d3041603cc369420b83b2074c10586a10dae021c49d80c112b91b5e0ec81d303aa24b406089288d43074c0ea8085017a020c51d420b8d42020c10546a183b207544b18087126519ce33c823c8ccb0c1c0a742b185623532323c3570b7603da249ca37087b417454043f1850222b21d9c1d303ae41c482d8419040a1504896420b83a6075452f80bb148102a6012805e813707640e984d12261009e68f802680cf18ec32185c106ae16fa013c1d903a607541e883db03ae09fc013806707c6197c00d84db015e001c32d809b076619243268452813707640ea801b015e0f8c32f865b000e0f5c0e983db03ae0174114820b00b1019e054802707b60f4413f864907ae07640ea864d03ae026c1f880af000e002c034865b00ce017c02e844b0ce608a2033c0670c9218ec32684550cd60ac426a843c87e30f6c1e8801704fd026e01383db07a209fc0ec81d5013609541ed83d104fe02a432e8003000e01ac1f8864903b2075432181d70266147429f84930c8e1fd402f81e907ea137415846478c92076432681d7085e115446d813e8c5f32ac310c1191a110fc665483f10847046467343f183aa075c09981d303ae2af40a781510592144c07b40a9804e0f6c1e8827f04aa33746a38d210cf202a4001800700d60fc407b8337047e202c858849287e318ec32185c103a607540eb83b582a20cee2898132815307640ea809b802e02ba013c3db07a209fc12a847904da1a2c054809b093e33740138c370d6a33e410d83bd1a42351c19d833701ee0b3c2c682d3114a191c0ef433b9a8634846a38237094a12b430c8c8a804f19240ec864d03ae0ed4013833b0896017a1dad0f507ae07641ed81d704520172136c3b504da108c1f8801123650fc6012826d876a108c136847907e211a413d8c430d6a1884675462d950a05bc52446219a2209540ec81d304362b0469387f505e21ee4168824301d631bc4cb8c9e8c3307640e9911c8b3b172466244c385a614748c7449383ce0b4c55e4423876a0fac32686430f510fc61da8273076a))) (q (q (ReplayFast.packedGroup 6 0x940a6815c81bb1ad403380c109fe13742db85b907920f441ad82d105e206dc21d80dd0c0618943af8c288c4b347c4188c8106da322a301c0c103ae074c0a885130876037435a806709fe13742db85b907920f441ad82d105e206dc30189c70b720f241e885b706b60b4417880030c4a30cc68f883119b20db46904625850a2a041c988010ffa12943ce906b082e363c3c99109180a32ca301c43b01ba030435a806709fe13742db85b907920f441ad82d105e21d7c0db443b81ba030435a80670b6e16e41e483d106b60b4416783db053e0f9c6418cf31956347419e843b0a2605343018c310d7207640eb800300de11b4237805d18ae443c1054603938e0cf40ec81d303aa180c4a0816f125d180e079801718ad10ee0ec81d316ee2a7c05d897c81bb1ad403380c109fe074c3d584dd0b6e16e41e483d106b60b4417881b7059e075c2a091ad02a2001c012815d01ba345a0dbcd251ab632346b4833d036d05762dc83c907a216dc1ad82cf0a2e10ec28e863b0f060f6c14f815d186620c428b851d05a634843c48d1f19b105762dc83c907a216dc1ad82d105e20b3c169815d185209ee68f883119021e24645415d8b720f241e885b706b607640ea828515021ff4835815d04f6180c3128c4d19a203cc0ba892c8c4b076419e8c2b01e625cc39789748c0716dc27f910b0f2631da13dc28503b207545bd8b7912d6296c87c82390e56020463b40dd87920f441ad863b0f0607640ea8c8319e630c46558d1d067a037462b862504f633e206ec64907ae076407989810dea0bac391897e818303046bf81d703a615040a8800702a646b40ea80dd032a0ed61648abc836f35a433b88b881bb075c0e9854102a200cc0a9830701ba151408c8cb682bb07543268495158903060ae80110181046e52b808312c903060ae80170d6a019c0ae80010cca192431d91ad0ac203040e981d7029e0bc400183db07920a7c0ea81b7023630a461f82851502046461585bd032a313419b8602836f18ec1e48d2f023232bc2de87830cd61314359411b83a6057400183db07921ad414f806703b207541e8811b066e06540db811918f6347c142827f195231440f7c0f304b625720dbc3d703b2074c0ea83d107b60f2464d8c1b18320a14079892d02e224f208dc1d303ae00040a7866507ae07640ea83d107b60f240f78c9b18360a14079892d127a25ac257897502de046c30283970fce06da0f7c2f1000616340e981d50d420ed408c82c905d6347c00f819518a232cc6548cc903de35ba350c6510d9210f465243b58b1a0f5c1e883db0792046468f83b518a6313c628821b050a16f485d867718ed180e33b9074876b07540eb8d1f026a1474288887520b607bc5408c8083df21cc858825b158103061ed83c9053e07640e983d1190633cc62b8c3101e6347c13f8cd704b6257449d80c1098a258a0aec3db07921ad414f80670b1a192431d81d303ae05741788153224e053c02c855f04c2001c16982d103de0cdc1da8d0919e6315c301885310f2271c68f851d19ae144412d8a788c0733f41ed83c9053e001c30143b58d6a019c0eb86490c76074c0ae82f1224e01640a9855f029e0f6c1e4829f000e327c16883370de60ed43718c331876180c0e981d510a241ac87c8677023231348ac8c2a876b1ad403381d70c9218ec0e9815d05e2449c02c81530abe053c1ed83c9053e001c0f78c9f03b219341da8d2518c60a1407986a108a625b2350c1d907b60f2414f81d7122a0f5c01f822f12a50ed635a806703ae192431d81d302ba0bc4893814f07b60f2414f8007193e0ed4301c6a108310ed617881d70c9218ec0e9912700ce0f6c1e486b5053e054c2af8059029e001c0f786f303b2215c873860301e60ed469a8285040200fc48a460390ae439c62c82850402347c10d8e32876b21443de884d0f5a07640ea80f30086011418d81fd018603144968603071e05bc0db882705e5078610d81de82bb0f6c1e486b5053e019c0e981d702ba0c1c33282f500b2001c1da8c83185232340f086a1894a0f9c334865b08e619f435741e18832215c87382031a3e07821dac6490c9a114c1ed83c9053e0ed4158865f08210ed60ec81d312f22dbc05d8a9883df19240ec81d50c9a1894562827b089a11a464582b1053505761ed83c90d6a0a7c03383e70c9218ec0ec81d303aa19340eb912702ba01bc31280af001a430c13d8469006605346908cf9191630dc2268923050a0a6c01d897082bb0f6c1e8815d1a3e09fa0aec1d70c9218ec0e9912707b60f2435a829f00ce0f9c0ec81d502ba320c62b81ef08d211bc00690c3029a30c4079893512ce021c4c741ef87ce1ad40ec81d3041611b400690c3029a30c40f780f30fca26420aec1d70c9218ec0e9912707b60f2435a829f00ce0f9c0ae8055001a11b423783b51936046463d43b584160cee633811918a1082e0ec81d303aa082c369833b1652020452e433b817602fc555415d87b60f2435a829f00ce07640e981d5006600940a6815d190e316461981ef01e61f9449a89671322021c234898e82bb07640ae8c8d189e30a40f783b512ce08d412d897d067632021dac1d7076a27cc01d803906390ed60ea823504b602046408a690677198468d41ef83b20754531897101022cba0aec1d903a607541428a63152625c459780bd0102) (ReplayFast.packedGroup 6 0x213484390b1059a0b4c0008d1f1062271c28e80ff07ea078467c40ff87ea337205dcd1f10623372033c6b5017603fc0338c8281ff0f6c35a83d7046e00dc05d8d1f044e1034326864901fe3424418844d15da0fa40ef802703b2074c0ea815d029a025c19d8c5682bb02ec35a80ff1a1220c468f8237081a00dc8d68517157a147416983fe817708dc07f81d303ae02ec2a091ad02a200ac0ae8c9b0a2e147455e82d304f5057607f815d106235fa0aec23701fe02ec2a0815d10ae105425681d703a605440038153235a00dc20686490c9a113425280370d6a009c1eb83db1a3e2af411382c91152094410d8ce519ba09b4239415d83ae074c0a8800702a646b401385c90c76190c873820504060a0410d90fd0b1e146c2e283b5052502ee11b803701fe1034324864d082e0c7442b821b21ce0814143815d01761134418858e817707640e9898901762a9a0aec15d0c4a326a143c23702ba03ec20686490c7615843128649081a18ec07d8561082e215c8738205050208dc18e815d006e077c01381d903a607543268287029a20c4226829b155e46cc0ff833b81e624c40b78942850f085411b8037081a19243268aed1062113211bc0ff01f6103411b86490c76074c0eb85610dd230fa11bc40d188602a641880110c92193422580a8841701ec35c41df8b3a009a0aec02703a6075c015807321d60fc207fc0fb081a1ad401385c90c9218ec0e981d709fe1584893815105e2009408c8cab185633342a281df063903ee01385c903a6075c379830702a6016407d8c2b02321b8a07dc1d30f5603ec07f884d216209840ae82d31a3e339c0f0c21b03c905760e987ab004e03ec07f884d21621eb4332802b0002001c13082d30b92046463d815d18a203cc02281df9a3e20220aec0270b9207640ea873b015a32a412a81e081ff1ad401385c90c5d03ee0e9830703ae2f740a940dd80f603061f386b88137438c1024067804e07640e9807305320912013c06701ee074c0eb80270006001c1da814e8107046464d40278d6a020c060802700ce03dc19b81d701360c1c33282f5000200ac0568c4f18c6315c63280fb18b1026e35a80830182009c03380f7066e192431d81d303ae037404d80ad18c6315c6328c5901f6313c0158151001a0fa42b0409b81ba03040e980670d6a020c07b833703ae00048d6814f0a820bc400b809a81bb074c0ea8067032e020c1f284dd0066003400b833a8137318c62b8c6518b203ec1f88c4e8107192431d81d303ae037401581510d6a199404180ff013615841f486b881ff019c07b80dd03a6075c01580ff029d020e0e981d701820374015814f05e2019c07b833703be0a040ae8083187a30c40f7c67920bd020e688815d07b6347c1eb822703a6075c06e802b029e019c07b80ff03a6075c06080dd0056053c17881510a82347c013806703aa065c30c809b07e21294671825b0436020a0aec3db0792074c0eb80dd0056053c17881510a82019c07b83d707a233d4164815d01360fc469241df83a6075c06e802b029e019c07b81d901ca03fe00183b4810703dc19b81d903a607545698a83148e25440418173046e32ea06ec0c11a3e009c03380f7066e0f5c0e981d507b60f241bd820b01ba30a46408c870d6a096c33c829f044e320c11f821b10162b4c5418a47158e42c42fc817d0ba20a0c8cc81de81bb082c68f80c1004e019c1eb81d903a607541e883db07921ad414f822701ba33d46198cd9043603cc4ad892b1272254c4a885d106d605cc2fc828701fd03761ed8d1f07ae082c35a822707920a7c1bd80c1004e07640f78cd7185e0a1407980dd12a507be0ec81d303aa096c0f78c31050a25745448a5101061f7a0f7c1d903de0a14688420b8416347c1eb81d907b6075c012801500ba1ad4114437b818235c2105c07f1a3e0304013806701ee0cdc0ec864d0c860f6c1e484a30d6a0a7c1bd83b30416129435085471a52340c61e860319c9151e23e85468d4307646908cf9186e3374301c28503dd151e1ed83d7044e07642a38cd7185e336414280f312dd151e1eb81d907a20f6c1e4843b19ea30cc10d80f312ad10ee12d823687670f6c1eb82270c86193403f84a3004e30a46408c83190e324c645825b043611f4565437b87b60f2435a829f0c861934060807f0946347c013806701ee0cdc0ec81d303aa0ecc6408c871926322c12d909f08fa0dec4b08b290dda08dc001819723190ece0eb81d3018200940a883db07921ad414f86430c9a01fc25180270c76082c26a841b036f004405440fb8cf212b414290f907662032060cd1f0c9203ec019864d004a030400380670792074c0ea819708a60f5c35a83db045e0a7c8b782b1188606dc06e8d10836f074c0ea8a8514922bfc0db817318f50ffe6b08c431a2235343c48cea836f07640e98ad7150a02ec4aa40fb80ce03dc0e981d7029e0b2407d815d80062af207dc06703a6075c0a782f102a2150433283db0792030435a829f07ce192431d800d08ea440425284c50ac2146428e83ff1a3e1ae407d88c50562310c0ae8cfd0a8e33e20aec1d903a6037418e895515ae2a1405d8c8c81bb086c67540c183b2074c06e406783b2074c03380c101bb00ac03a84cd01cd030603386b503a60f441e480c109fe1eac26e85b90b6e0d6c16882f1036e10ec06e80070002)) (q (ReplayFast.packedGroup 6 0xb3c166813906ee473c0c48ce081af035c55c48f5856a0a7c1e2822e91e7096c33948f186420a4c1849059009d23be33a8bd28c9b0bfc1a582ca84d3007413481f703f20aec15844418cd603848a484410c9923b6246817291cf11f449b48e1803e101c89484eb06c1237e019886b0b9205440b2845491b70bc48ae44fd89fa13dc34a48d798223c32467c02514d9231e10a88c3804a00440b088c2918b01ec1f848c380c6017427d844a917316dc3a0488d915a223245bc8ad0ca522c687781e4915b1e740f484170a8230b41fa48a9886a086c8c848a78f3a07a420a8a8b07e5034e00080d2885716e4215851a9147194c3ce8bc721451fb633c87ec850f156414345a58b4a14ba43bccb1026510ae2dc8079085521d610080bf0089034e0d480d290e701e4418c6570d710a1e143851a85df016c177482785923652215c42b0a31208e30c90930f552036167913f009d202603b9163084221f23fdc6b322761dcc60445ef86ee17bc0d98011226909fe660827e822b1dec356404d89f6013408a47e78b462e4a028c4d900a1175e0e785d701551f968e5835b07320b323efc34f0eb20e94168479b856e044a3cbc3a90f051e5634791610d251d7e20587fb08051d4e1bb82b08e8b0fa41f3860b0b7d0efe3f7907111390eee328899c85d30ba460643b7876e0eec1df87968e7715ac1f6911a8e5f0b145fe418f8f4e063a395c02b17dd1c8e30681c68e0713cc17e40a789ee029a1bfc00f00d2192c1bf80ae80a317ec0284091873e024237ac1dd18a91bb6892881504c51ba61b8839b05611b8e36587948a8f1b2c2a346df800207941fa82d320d11b5e602865f22de0c7440b46d38d9241cc60746b5840a417433946a78e8a09043b982810d651a8633588c68ccb13b417e464f837a053a326c55d05f9192630985608c87184c02c463b962e174c58444bf897e0bf206ac0d5038d18be2d384748c5b0c5c38744b589ae116425a4625837a0652310c69f0e9d0d8e1b181a28b77007c29984dc833316ec8b1819911fd0e8603b87c110fa0d4c42082df04a20e840274093800e000c0b08ff10126017230dc02b037a054230cc7ab0ab6015c0c9851a8c07096c0f34347868e307a2e4c16102a108c628b82310a35170629884dc8b3b3c943658f1a8b1f0f3419485e88a9b15dc2b045478b26428a270c1191e7d1176362889d109a214c838908710f21ce41fb845d1add137626e8516804f009c69b42e9804e0ba226ec0271aa112860139088886f009c76f4361804e0d8208fc027023d10ae0138bce8847009c46f4421804e2fea20dc027238110260138a6a8803009c2504105804e04121ffc02708550fc601388e087c3009c21b427d804e09f219cc027067109d6013827487b7009c85a43d7804e45021e8c02719950f260138702876b009c696404f804e013a1d9c02715490d26013834886f7009c270433b804e102216ec02705b90c760138aa285fb009c32742b1804e0f8214dc51f21150a1e01980270caa44ec30491670a2e1534467427b8dbe16042e3872705fa0552136c027091a10740018001086d08de8b1835705e22c7c3ac422780ea4682053c0a722e107fe03881c118f1077e089856d238907661b2883e83af197c2468c050006101a0eac00700bd074e29a82eb0de106de32e918882e701d483f4171802203e20aec25b0f36451a07fc25b114d03de0088132817711f445240ada19628da054c33714f1020e0b7808880cf0d541684027804e020c03385c9015230ac08c8c3f09ba20c415840a980ce10bc0db40838d6a009c2e48083195602a405680ba81531ad401385c9010632ac01b806707ae0f6c68f80a8815b019c35a84dd106233f421a8cf88107077c01b8067015a137405d80830d6a0f5c1ed822e8177019c01385c90c7607640e981d50c86075c01e803f121a243c0b98171124a344c48c40ad80ce009c2e4863b03b2074c0ea864303ae02b407b803d007e2434487817302e2249448c83550b8602ec68f8ce28177019c21a80ba81ef0f6c35a83d7006e03dc68f822681ef020c03340ad80ce086c1ed86b507ae00dc0ed80a9844e020e0e981d503ae020c01d89a102de26da041c1d903a607540ae4067804e019c036801704e602b2033c3db0d6a0f5c05480371a3e089c03381d903a6075404180f701fe318c67e8ce301e6086c0aec92b02de24e207fc0f707ae0f441ed83c909ba03fc08c8c1a81ff020c05480f303a6075c019814f05e2137407b8d1f0d6a03fc31080fb843603ea07fc4dd084503ee8a8820281ef02a40418d1f00ce1ad401385c903a6075c6558cb718a232a401980f30436053c02282f10f624482041c067004e17240418cb701ee31ea041c3db0d6a0f5c05480371a3e089c03386490c76074c0ea864d03ae020c015866502a203dc67e8ce30ac2086c418844d0c5903de013807300560f9407b408380ce323426e808281ef03fc00640a980ce192431d81d303ae03dc61d80250cca0544054856081ef137407b80031ace03ec01340ff8006074c0eb803302a213741f2802703b219343218619048a106c21081ff0c361b5c12188a30cb6100425140f783ae074c019814f09ba009c2e4863b0c8646cc2e083b501ed03ee2e48c2b023230fa033c23703ae03ec324863b03a6019c17891270d6a053c0a98541082e) (q (ReplayFast.packedGroup 6 0x7f40ee8365062a0cc45138a2314261e1c1ca8327009617f48928c4510b62054512805180a20a1412f41018ad60cc426f83ed0ba6336c7a48cdf020228645168327081e31145194101872a1cfc4b7883d0c0228ac50a814b138900e611786550cd20ccc35f868303e616142c48681080619b434e86990d36063c198875b007200dc0808315039204744fe89eb143e288450e8a1b06ca07742e9860109ae087466a804b03a108761ca878706620b5441e88050ac6087465e81d183fa28420e4c2a705462c9a08ec1cf06620ccc2c4803702020c5408e8bdf16862f845be83b706ca1e9c16a411d839e0cc41998589006e040418a81d1076e1e9c08e8b7f17c62d141b282d4823b0edc3ec85d30ade073c26b811d083e2e0a08ec3b70faa201c2b781cf062a047420f8b4903ba072410e86cd03fa1c841938bbe883f1e1c300863083a301945a381d103b301fc089802314c904760e787d9023a0edc5f48b47072a07621dbc56f0c590476315862c82032e845038ba3173e2e742b781cf06361e1c26b80ab8c02174c08e403981562e845038b6517462ccc5cf8b9d0ade073c18d82a3072a1e1c26b86010ba61de441c8631107a224c44c88670f960d7c43688e90eee1b1c01c897709d2114403f80b9090212d422d87b480730a8c01c8c468157040405583b7054e107a1dbcb4712be2d245938b45168615bc01c80bf09ae18042e983b6883f0d940ee8f4f1b9e073c18a841f0072189c2b7898b12da26144c185210f0e0e5426b8601107902ae274807f01560a9c0e840ab839e0c545a38b49168a2d0c2b7878709ae18042e980aa83a30c541b281dd04c6206c40c80cf03a2301c5f441d1839e1e1c3e6839517022df45bf856f0ba6135c300889882030c544fe89eb1442287450d82a3072a0d940ee87870202246c274807f04c6205467491248203135c151831503a202fc04281011221189e18a8039131625b44af8787072a0d9437a45fd862a289c4f689ff072a2442259c0d502a10c2e18d870e85ab1e1c1ca84e683930c6c1b281dd2221063e33483310b1208bc2c2897112ea0ccc32a869b0d021a0c34c869d0cd6100c0f9830b0c7a18d42bd8627031e2c1c58d89df15ba2ba45878acf162e137c3c383950bfa0a8418b840f06ca20fc396896f11d621c457889530eee12cc193872908ae07242df418f86621624313897506660b545728ad913b62b2c5868b09062e0a841b28787072a063c27343a387460ac216ac4df0ba60b5431d8b1d15a22b7c5758b110f0e0e5430089648c77174c26f863b081e2b3458a8adb15ce0d94150831712dd18ee1f68ff485ab174c1f684df13aa27744e889e313a6278430082a106ca1e1c1ca840f107620f47a4887f05aa149a313c1cf13ba277c4ed89e107da103c6a0430b866216244ba83330e4a1c7c65e830b0d9a1dac17e897309be1cec31d81cb039e189c4db89d713be278c30983ed0dfa278239dc78716360fb46a7463b89be17c44ba873b0be225ac58d8add15d22b3c1b282a10c7620f24bac56b0ae6277a31dc5d312a62bc4303872d0c7525ce2f8896b160e2b9456c89db160a2b2c5778b0d0ad6073c26c82a106ca1cb43c3883d1612181c4a945858cd216242c286810cd605e2117c6690666195416186830cda08ba4b8c9710d022be24b8c669066227642c48afd0ade073c19985d30d361a0c34c869d12e1162636d8aa086670cb436e8720866316241998724845f0cc41178c4b045125c65648afb16062b5c57189d90c02135c3c3839512cb0a8418b896492df1e1c1ca85fd107925ae56a8391071a2b824b4c4df0e77174c39d496786ca07744b448698ba615ac4498869063125961b2883c883f259420f898692cb00f401c8a1e92c72c6c0fe8bc092c3086c6f2495d800e05524adcf3f1e86147c79c49558cf6196a443c7870716221c8e4495392a617342e98b1892a72c2c2e58b068dfb17f43c383910dfa354c3bc495190c21dc24a7c031060606ba4a6d08f08c1121624282fc929319748b449478b02187465e82cc84270fa465091a5220a084c87f49438cd21c4246ec6cb109106be16681af05a115d628f87188427195c32a857511b906be0d78213219e1ba24a0c2e3068924fe0d48be68a27144c0c68134927b01d41f84901803e199c1738901059913ee27684fb01cd24e632a87110dc20b320b4c55102d2055249bc16100b124d61738026926715e428b40d381a611ca2a3c6750a8d139601584e4899f0b4c13044bf899e12fa470c0291ad6238421449318bca0bf2497c42f094a3072496c675095a151a06bc4f101ad24ae175826092530bac166492785d6249616782cd066e0bc421e40ed85ce03b2491c6070b8924861cc83a303291c760348b6083d71ccc38e81ea923f247482586c72091247636586c920a9246648c900f0d96400248cc6c30d8a4012071c60d122a170c154807501c6177c23949158c1a32221a4c069037a2454158834916bd2456034829102120912489d13b22ce18242ee827905f9244615383650781243e1ba818d239d2436188815a87ff01bc1ff49038c1213ac17e4901873207e40fb83230769083e147820e87870f0c1e7829e822b19a408a48fb895a105247cc3e723c123de1aa88f1859e23c416847e39aba1f8c3518cfe91c3183c47041898cc61bc41f1801f026e) (ReplayFast.packedGroup 6 0x46469c90930dfa086c38780250022058402c91b305e22a0476646fda1ce43540c644af895e0c0c6aa865700f2452c76682850d721bf4387c65d1c111bf687387a91ae512be6b990d504aa079c16983031aaa1e7c16782cd04c20cdc1b9839905ee0ac415982bf095e01ec7668285047112be32a86ad095e1a2c23a430380620c0c37e4705892a167a2c4c6570caa098418385888dfb19540d746f587361d4a077c02b01dd1b8e195804e8dc3476425746df86461b7619482cc8db713dc08846d18a3a343234ec49502e51a6685e8a808c7701ac8db463187ce468a316c34b235e0ac22c4c77b21fe44142c4870c86fb0b443ab82cf06fa0c84158462b92820ac416f862785ee0b32308c3af0afe181626582fc8c03132417e45fd8cee19e47fe45f788021a522f7c39d01c917862d082fc8baf19ac1f288608b971bac37885811979172610d88b081b7036c61345c19c2e096c74545898dc206122c2c56f0bad117628f845c8af7456c16b45398a7246fa1cac7870729021e2b780868ae719d437141ff8c6e07fa16dc02f05b515ae00e89348a4f110c47041898a7a0622290c34d23a50e5e1e68ab483770e5c0dd4169804a05a208ec0170239144e2b4890c8a031b1448e44d9804a172226bc65f217112d63358ac2824313b409044818c12477a0e4c4d1039111462ef8902884317845ea441f87c614021e0c2cd024e053a1dcc6791f550ede335886a872b072c30289068723183c30886aa837718140dd438b8b0605521b0c4cd17e10cc609e893e80772bec4ac803b13b90cb61d4839b0ea1064e306839d0326071a193c7570c161d4218cc1191b8d0c5e31e864509450c2e004800b01de039c15b86e885af0bac4a442d58bbe182488a42c380ce0aae21085f4851f0f941dc42638066459a107c303006201c40de91d7032a0b441a682b1041e0a3c16080e4832b06ac1a1819484bf0b8417282b0845f003c84a40a5833244dc610855b060e09843d5851b024e18340524225830e0bac166814505d60b3c0c3853501ea04d402d85130bc6325a10ec5b708e10836246865f102e15fc20542078cbe123460286d103b107ce03a802f07c107664668a7f09da0d820eac2b104ea08940f841058cc204120e8c47d0535073e1a988f0814f0a64039824f014e03a20e4c02f1839069e1a982ca831f212c86a884320b60636101879903c904760d49122822f1eb48589087008e056436f404b82c2012a089c3e92209040600186630b81033e8579087011e0fdc0cf914c8157007c1064087862e149455d888280a311c423980790b85012e00181d48073012c01c8005055600e41f1800500960fa4028813704c20cc2028c6db0bce14fa025c039065a081c36e83330e4e15ec02587050e920b42025c65923b500fe16182288073255432a8669066616241178585031e1afc34d86810d061a6434e866b0cda100c0f980390096073c18d8573007e01440678087166a2cec59c80ab166d021e1998589010e00fc18d8573039e16241998331026a1c3c3e787d10faa1e9c3ec88e310ce44648ba810116a22d5c5ad83ed0ba6069c293840f0d9a41dc5ae4101872a0b541ae810102262cf459f84df0ba6107a089c78702262d2c26f85d3063220ec03f85f7121e2d52089c38309b2180420f87770ba6172c394818d169d04061c18b4d16a62d0426f8601083e1ddc2e68729031a2d62067c05106661624043803f0ae60c6c0e780cf03ba0d947988dcf0202044c68282d4822716244b18bf7064e31143908c030eda103c1588399049a2f4411a8f3a819f00fc2b9831b0b120ccc1988113174e2ed45d684df072a18043c381cf026a1c3c1c187cf019e1e9c47183c110761ddc1af85cd0e522e6c0c68bb2822700fc2b9831b039e1624199833102261f3c3e887d50f4e1f644718867223245d409a8383022e0e5416a835f023a2e945cb84d9083e18042e5877717521ca40c6c18d0fc904763c384df0ba60c6420f883b00fe2e642fb890f175d045e5d58bb107da174c0d38527081e1b3483b8bb6822700fc2b9830a80a30ccc2c48087007e15cc18d81cf00a2044c5b68b6b16ce2da4055c78709be02aa089c03f0ae60c6c0e7858903ba373c0808b8517162e1c26f86010e1e1e1c1b281dd0fa2033c3d38815122220ec131838b0b9a176403f8b751712243c5304101866201941b281dd076e1f4440a81d904c501462b981cf00a1021e01f8573039e0a9c1518051965a2ca45958b2516620edc26f85d30fb2107a025c33100960a9c15189e48097162419983310096280c4fb8a0513fe2794500856b062a1e1c26f83ed0ba618044b38d4b10d20e441c5808713f227ec4d28327151d012e2c483330662012c0898c41020207744f6805113e1040650681011411044e7a78dcf086a3d6a080c4df07da3d3c6a5805103ba283c50587870c0221a403f8085022e245a028c5d309be15ac4f389f513de0c543c383950c0225a416b883c80971624199833100ca012c4f389ed13e227d44f7831509be15ac1f685d30f0e0e543008d4b10d220f403f836706ba044c4d189e9004617ba025c58906660cc40258a0d141e282450583ed0f0e137c30080511a9621a2028c1d900c9012e198831506ca077479881fd023a04045188a1714521e1c1ca8327009620fc8928c4510e220540288a2e823b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b470c80731c9e19e4329875d115a1bf421a82151b4601c43888e2484f709ec2578e728583197c72b8e61058210ac712830b1cae398432b87270406200445385cd886a1732393c21504361c446d1430b885601d403d8e192126393c12087ab1ce50b0673587270cae0b0442586b907b90b0632b86fd04361732156c07b0845068672182f1059a0b4c07f865f1cc2395c15681a10a2e14743c488371b45068673082f105a20cdc2ad8e730d820b0473a80670342393c70c893d1cd219e418542c18ab639cc2aa86c105e20b4419b82cd0582393c33b830b8eba41b40fe86fc85830dc41a591c30caa0b7c15886bf051a1ab2156c65f1cae398417882cd05a603fc735851f0f12368c73080110615032610a870e80c70584012804b00c60b040648229078a0ca415681308ef30bc469345c78dfa215a17ac2f50b8e418239fc8cf00960bdc8b947258a3a1c620c4c2eb03111b46001835711fe16f4094819a86171c94091c30b1ce61b440918e190482393c40483531cea0da44788e688617015c1ab8e750d960c2c4958e708617015c1ab8e7506a6393c33b8261060e1b34329875d0f3a439c3cf8ab31c3200ac0de916b03d6475432c830b0d5235f2091c1bd0056151420f8e570ef245ac39f82f102451de636485450de60f9c73483a11c9e19e43bc8e710a3e1e8c32088790f3a07a46b7841908b20fda3bcc3e71cd20e8472786790cae0bac47f82cf059a172c73a83370eb61e8c2c988628eeb0d4c8b6473fa1be1ae420f8e331b460db472b46d180e201dc70c82411c9d1646171917c848309042c845cd8d72368a2c8c233034239d436386770d31090611982f105a20cdc1204369895a2212120ce4f034239d436386770b2106863948e4f050a1b4473484ad06d21dd4168880104820bc484e877907de118c53e854502f60e242e681a086d319e419b835721da0da40be8e248da3393c14280b90e7e1de412082050eea0bc41ab8e25023239ac8498bcd07e2001c1e042419c9e0a1440087fd0ffe41ac42c82411c9e19e4734865103d21e7439f87870832105c1ab84a5085e38940eb81190da2395a3c3c73f05a2106417884a50e022fc43b98e250eb204642db8e6a8ef302e419b877510021e7444e84191cd212945f88e25023206040bd81751cd60b3c8498bcd0b6e04b45214775850a425a3a9c5410b1a1f1a396c033233e1564396473f8a8215146b18e6a8da339ac5e686d104391cb61f08e6b0e4f01e4392c1191c491c4608c8e6b0e1f1e3446145ff8742389408c82871cd510ee07f86c30d821b1473a8e731cd610ec13d44af81fe1b042578e4f114619d473a85959282140e033835505fe0bdc315843704ce0932257c679114509ee32f8e570caa30842ad851d0f7e10d46d1802504f60c1c388443b894a084e109877b225e153c5b986bd0765104e32b8655198238ca1eec0ff1cd6368c21a86d481ff0fec69180ff1d9a01b41ee8db31ae60c0c2ff8d55095e1c3a07fc72d0a063a1c14283dd1b6610ec10282f108261c3c07f8d310cf212b41fd8d230cae0b4419b836921da05f43118cc6887703fc69886790a063a1c1ee8db3095a200482d879d213a1ce420c8a7d0a1a15042c6851b1a71104e1ee8db31ae6104c10d90e704010f76019873f07f60f7469143fb8a063a1c07f8d31155a35cc23e83fb0b2a3b3412d843b1b6600a438789970f721f3221dcd730b2a3b3412d80ff1a622ab423e85031d0e12b421d8463066e22d442e459587f603fc6988aad08fa140c74387271b6612b40128a350e1d0fee2ca8db30ef20c0c6aa85031d0e0a141fd45958a063a1c07f8d31155a11f403f84ad146a1c3c392846308c23b342c683a1198e06042ca817702fa34e484985190ea604b41e082c914791c9607f8d310a063a1c2568aad10be2174838908708320fdc2a0851d0e490fee07f8d31155a11f42818e871ae6195433c825b11e60fec40884ad06de36ca281c72d0cae140c387907b1a461e1c3e687751d991f3640887f501fe34c46b987cb8cf21ed612d88d08f0f03fc698865720f6348c556847d03d242741fb851d0eea3b34452858d16c6146469c47758cae3592281c5031b661dd43bccecd0e4f1c9c08c83a1198d1dde3fa880114ed1dd62818db3005e35cc10d80ff1a622ab43bb8d23212a35cc55680ff1a62086c3ba87778cf2195423e8905228d1dd600b8d228a0735cc257c21b0dfa104e556843501fe34c442b884b227226541fa875d0a82147428185171a7103fe07f8ecd0742331c20980ff1d9a01ec41844138e1e03fc766807b0232104c69c40ff9ae612bc387801101f23a1c4398cc7023234e418181612126355402c82f1150223e43fc8d230ea642c407f4753859e00440b08137194604c239fccc702321c9e1438d38895f35cc3938e87095e01bc03c8d23198e1cb4041c25b01e62b0414287ef0fea1eec3dc8083018512be3938e871ae612bc3f7905b0606355439dc21b075912be2098d390232331c257872d86063552257cd730cae2b0410d825b03ca348c1698017127e33841664413895e212c42b8aad050e104a393c4af1096215c55686550eea01d4209cdb3086a0fcc1fa84790a3a11cc25284130a821c9628b85051a7112be6b983031aaa12bc387821b0df912be25781711d0d12be05c90e71ae60c0c6aa84af198e) (ReplayFast.packedGroup 6 0x151a2bdcf1f1de215ec78a80c91dc63c4c3f486fd07d217fc17887390f9e416c6e387d90c7a18d42e285148af715ec0648f151dc60fa478986fd0bfe1f543f4c6751e411f6646382028fab1d7486a83e9059a0b4c32d87e503c206846308dc68fa309541264713801e1c4a2bdc0c91e2615ec77846e585a643da2bdc6e51e2a0bc41f486fd0bfe15ec3e846e59dc63c5477f857b07d2192c2ffc8610bfd192e3ae879f21aa1ce482d83e9059a2acc16987e503c21f622ffc6c10d8e3c8a2bdc6750cf23c02064cf071e3e03243ea8f131dc615ec7788ee30bfe3c7428f82f106aa1fa416787e105a6104c23e83f7215a210c12a905b17da09322bdcf130af63bc436482f11dfe3c7433c86990a3e3a0c3eb847908fa389417f82f704fa192c3e78dc681933c7c77887d51e263b8c2bd86e50fd20d543f0830308fa3c543ea86fd06aa0b3c16982f11e1a22a445880c91b8d1f9623e8bea8dcb3bc417886e51e2a3bfc33c87fd0fa31ce445f905b0ca63c3410288ad11460a04252840f163e1aca372c7e50fa23c522ffc7e906aa0aac167806d05a60c84372882705ca1d5c1d284370562163412682bf04aa1abc0f384a50fea42742ff457b8eca218432e85cb07d20b242bd47fb885e1fea3f4c65b00160aaa3eacf1f0faa3bc478987e91dc63c1c3648067059a0b4c7868eff0cf21d7436990d5085e235c0f287fb842a233a3f4cf131dc61f943f480670cb60b3416882d3066e3bfc33c87fb0ffb1b0478e47fb8eba41b486a828503ce0784741825b1b8e41ec0d047e990c21f961f48f1481530b3416882d301511f563ea8f1f1de23c4c77186c900ce0b3416882d3066e3bfc33c87390eba41b445f90d505020a140f28e8303fa134401787fa8fab1f5437e8f188fb33a0c712907b1b8d1f561f287d50fa23bba3eac3e510c23c4c3ea87d90d820f9432d8067059a0b4416983370fca19e4424906d21620a0414281e103ce3a0c12d8dc709a242ac20947e58dfa3bf23ecc3e50fa23c5a3eac3e51dc21f46143865a8f9f086c38b47cd85a617223d5c14f1b1a05523ccc2d30bd11e3e480882885eb0bd4147437585ce09a6326826885d301cc840428b8516094a160c33906960b0204cc01f07c6198c49482eb062614f409b813906ea233404c8ce08027004c1744787803a0ba23c1c43507b91dfe10d87391092416c858874984061e640f046658a36145c18387ab21fe1992396c60d09b11c9e03982c28e270f9441a47118cbe4412224c5892209111e22484468c3b18744a146478cd21dec65085810c8d1c2e1ba874923991c0e2758930813317b404c81b28d4703cc10d91528383070407341bb91d21fa40dd4671a1ca080a182c40f10d214420d7c3050ce200c40d746a180560f945f7469b837a18ea332d091191d191e3858d750e250e0e1c191ce8c031a8c34a437786ee0e641ad453188e213be25d860083af13bc27c81d68677198c2988b8d0676100a202c01f171e14cc19d84048c0b197c1c044bd897a18122fcc57f126514b62d08b9289e711cc23a84bb04d9122e015878e890b00ac074444b89ee2ae21e4c4f308950ed647886df06820d2c1da83c8888f111c17e4407890a14b410e8665080d1216245848483b3123432f81d919fd1786303860f08e1150e347869b0cb5125e24b8447002a10b215bd16b00e21ccc07382b71a7d0fbe32f85ba87130bf41d98fa6867f19e414286b5150210f41f7835f10020e2484e8a7d0bf20cfa262d0e70c8d109608c8ef887ff37b42128f9687c3046478440df81be1314350426d8b5a178206fc0df07c2131433583ff08e611c40038429233e15e430380510c7e178c2ee826d21e21152250c491090e0bf21a2c1191e0d037e262866b03e60d141ff8d8108e611c400385b30b4e10a48cf857905fa13e435780df0efe1d1c34a84a102fd109610d8f4e87ff131433591490aa612442124345868a0ffa212c0e12292157438143ff806619ac1f08425098a32141ff919f17e2150c2f443e1800600041f04425898a2fc409b8139084a0ffc0d991790bda11c21d5c66907550dfe083837e8bef0fdc856884505a641ac4cc82ce807b204440587b903d242c404683f3007a078a2edc6450c6e17da108c57704210d8e2ed83628e1b0d2c15841c580ea05cc11384cd0bbe1ccc07781c50b851bf61438bbc8dcf151444e46158d82247a2ffc41308fa1182145c28b052a013c37486e68b9b195435686af0c2a1e0a257c6c30d8e39da0c2c1850e19104e1818412819b233c01486550852359c02580cd17f103de0b080f6831b21243ae90b121ce063221dc6c70cea1d7217ac30705e90c0e21d80ff034219542578e6b0d8a0c0c73a872d1cd2164c33a90a30ca6129443d8033227615046b7430383420c0c3968e688607068407f84af1cd61b141818e430bfe04647278e250cf2458c47f88490eba0bc417f82d32162439c34c88b10b92079c102862b1c3208546d182550502042c35f82c6895f0a1c0d0443b8cbe395a1eec51f1535068618181a0861705842f442c1868201cc13dca8d056106860d08e430cbe398472b82c11cd210ec13d8e6b023238941d08e4f0cf2194c0f4812300220f7213dc2c11cd2197c730827b0cbe395c21d86570616393c1618e750b9a2232185c6570cf2194c2e688ac84f7398421d8e5704f6)) (q (ReplayFast.packedGroup 6 0x11248388c0f1e3d184612d821b17220eb2185c8f7033a2264204888707ce3a0c12d840d03f60a1478386110616235c3518dc686173c7c35c80110616184c78e842f07b922660ce886d910e3bfa0cec07903391b46019841e8813221c44c8887033a102478645bd90da3b920cec5bd07ce1b448b18357001a051c0ce489980f2037c786489381be3bea446c25b0925221e27f8874814f13340538172910710d4453487f8cfa1aaa43cc541036a136243ac1a1104304647b6481d8a3a0b5c4ad41ed83da41b22eac80110222aca0d0c1a1023217543b0806f040e3ffa2eac119034217543b0806f080e23e470045898d7237b20d0c1a111da16223a4c4351582229c3fa4589834201d42ea83e7127a04644278fff1c02101e10d8435114e09063fa88010e91068647b85890342046475588b91d8906862ea840d103a101c0d083e7220a09023ecc5b30a6109061208e72880f208432f8821103a175404181190fb2096c20683e702da434c88284068fb322e4700440783f60f9c00a84070fb1208640e85890baa103441081a121a6046443c8e549043175420681fb010637b408c8fff0b6e0fc45e6852b10e5207640e865f103a046486984071fc120762c48fc48097012c35c42a5860e0a922c4c8f70b111a9621a88a70eed16262c485d5023220746db86a51d8904fe28e813e903b17542c48119103a1a947f080831cd5207608c8e010a5f16dc6b18bcd0aee14bc2aa885a8d4b358c5e685410a3a2a5a318c21b0b9e10d443a458981ba18c42c484108c631a9408c85d503f60f9c318816d1d8a10340fd8e6b04b600443ecc94102c219242f482f105a6208454046a5823217540fd8fe10c63358c1f88bcd0a82000c28e87d90e31124e249857b14b11846130805705a60cdc0f390c90471175608c86a4863b0594259430b92820bac1854209802e18c2092c1250caa175400d848f04120c748d5412580de19542ea90cd0412049430846e18dc21ac2352c81d0cd621fc80d41918b6e087429886a5032121fe43c881c880f195420348798b6e146c28c85770aaa216c25bc5b70a322bcc2f384b7043921ce001852f0c260f2429844078b6e146c28c85770846000c24685e1080d21c62db8bd690db0b4c492486b8d7237d242dc4a10a61207606f901b0b6e434c6b18bcd0aee14bc29887fd894219f41c8478980e60a6412747018cd63c42049c1b7106a024c78a86690d923c7a375d09d14f9192e3358f028abf19ac78545298a7a0b5a1ecc81d2391024e41a88670fce06dc41a8f1301263b8a1c9c0150ef10aae3b282d7128e41f20fecdc510b63a02049cf151e1a19a478f854503fa0d54033916d05e20aac74184ad0ce20e4c10a821b0502371c049824c83fb19a478f854519861ca477f867910921e8c83387390abe42c442c906b20e2389420c87a504b623cc2558217047e079c0fe88870e010efe1aa8312836f20d432a85291e2606dc79086751dc620d432c86690cda3c7c77886c7077e3bfc3bf87e51b8e325471243bf9e423c7c3638ef10cea192c17887cf0d321baa0dbcf13106a06dc32a852910ce19ac7868ee306aa0b0c03385f522da01b417882d31d063894256847d077e150428b851b0a3a16341ec83f68dd73a0c6e3907b0fca389226ec66d0cd63baa0dbc665106a19540db8528892f125c26e45298b763c1a0dbcee3106a3c4c0db8eff0a5219e43f28e2510ce157e3ae86590efe13142af41b79dc61ff441a8f130e52195478f8eff0cf206dc3b282d70a3a251c37582d30bee38943c488678cda3bc23c4c6590f12219c2af45f78cf2096c23e85f690cf19e425684c510ae0cfc37d84188ffb3c343f3c66b106914a63fe8f1e836f2124858876505ae14744a387d70dd611e41698c5d036d125e3f384970a520e22431c04f04a51f46145862785c2189a145c07305820a2c167476b83a603d40c3876b12450efe2568393077e0a043e881e690b741ec711483f898a1d7220ac435082920ee29a82d6805b00b45f745a38b4614ba41cc4ad0b9d20d64a780c8882b10543df88510a3a435c5548518906314f40c48827893e46c2388c3e30e21191e32385168f9b0bc43e6480796e222723f4c6cb0d8a3c8a064c0c90fd2201c78988271e4219d42c986cb00ae061419b87730f85209e49580c89037164c20748198d8a103e32981e910f61b54851840f1add157e2af8dc6831f086c0c78d78902b07f40f2455fa0f63a0a147c2f50abe0c1c49c828e900f0324495877b030920166c191b88fd31fa478a418584c20c1c0c291da8fd30324332c55b0cc91f6621786128c93430c49b88370c2615e43244779a186184e39f86128e6b1b243bf4613926e20dc30980628bff19d43bf457b85e202a21f6c77901510ede10d87a481930324117c3e321a103267838f1f019215ec27f859d1e2608bc77b8eed0cea0fb477583e511ba1e8c8438879076e218477943b79ade1b542a0842f076d0fb633a85450e6a21ec1f6422f819215ec27f859d1e2608bc7908f0d085319d43d188790b2615141f6c6d30a220fb42b9422f9dc603242bd84ff0b3a3c4c79086750b26194c84e91bd11ba421c1f2877f1b8e00a4214842f0daa08bc43080971c4d08be21d879f21ce08ba214c5ff085108be33a85930ca642748de8eff1c4a2acc1178e828fab11f41b745ff894a) (ReplayFast.packedGroup 6 0x11822bac8110fea1f2a2acc07306d90e262d18388892f1014120c21b0481016e42f842f0a82416c02d448f85e20b44166833705a6205483644619a4e15ec3bf43c185a643dc400436d87d2213a1b1c5f717ea09721b0c3e321b90cfe178836c84bb19e48de885d10ca42c43cf87b4846f026c0ecc119012506ee2a0842f00b505b640f882c815716ec7f0408b80ee359a02dc8cf11b620da01ac0ab0136016c049819901163b1404d805b01260d5c02b80ab0116026c02d809310123a9476786790d9200d475a916305e223fc16987cd0da622c43fd8db6806b19ac1de85d7045e3aac3ae803521aa1e7c3da8e188117026c02d809322c60bc40cc88090e52022c7f0828502da406c4048fe122c60bc435a825b1cd601ac38987cd1c01022e04d805b0126458c178835710121ca4045816d095a015c7f586e70d921514429867110b208544b08237119e16ac2da8313085e111c7f485751f89022e04d805b01260d5c02b805b0136024c8b182f103b2202404581bb1fa2131c7e2408ba2c60bc447f82d303b21f3445882150376022a0ecc6c90d8a409407f83bc811723fc16988090e523f446f283e5077a00a407f84770a3e393c23e801102c20fdc856805d108a211c12e80f10f6e22540458363063d06ee33c86988157026c02d80931012458c1ab819905e206ec75f8fd9205e2a0440087ff00ae1e7443d88592072303c3648545085e08dc189858d206e14446b7851d01563fea0ddcebf202a0f94404916305e223fc1698fd915021f343fc8dfd2162188c0f3825b1cd105f62a2845c82f71b9c364907282db12b419f40d5a0363ffc700866b0a4d02f61de901a80b707ec0ec80bd00b6035401b822b02da0fbc755416d843600dc206816d07d610d4227817b21262a120bdc72902f605f457a8aff0e9a2c0c0dd889081ab07640b690930b46016c05e80d51b6d05de00a865f092d016e05e81d90136016c1ed816d1d62086c41d86651d6e3ae4360848f07821dfa02dc0bd03b2016c1ed8db0817b11840ec809b0ab202f40bb821b091e0fbc25683611f8a12b410d85c70b9d02f604d81d908c215640bb821b02da07ec849822b091e0fbc10d840d089e3f6414283ad10021e747fd84350b9e2a1405e9152880b10d445641779bfa12b41b085a302da424c4a08de505860d540368da303661e341c4817702de37b427584048ab311840ec809b07b615642de85ae8beb1b043bf45bd843616f47e8848f8bea123c03345bd8cf216f22d7c3db202915666fb83db8cd61bf20c0c0110ef105de0b6847d07b616340be81770302146c28c9099194615442aa8a3f0e062902230c1d90b4605b484980d500b50f6e23e894d08c20e4e2a0885d0a2e421c5ec416f82de29040ba8a9c81ab0fa40fd84d901aa0e4c2aa844681ab004420683e903f6136435c89370e1e150430982f10e6d01f61148bca80b7016c0ec816d21260b0c1aa80670006001c17f85a309b20584315855507b60ad415d824c80b7016c0ec802902da2f5c2ac816100fa16bc06a407d8ab2136202dc05b03b200541f481fb0e82168c2d784470ef1016e0ec816d0022424c1f4809b03f6058435c8613126e1c3c03e842f05e20854458820305a6200402d81e90a3a0fd47fa42a587c6015c152878488071bac3a441d98232076476242ab8cba0aaa0ecc1d90136046481784ad06c216547f0416f82f605bc5334361850a19e42ea83df213a031c0be846685eb197c20141ed89be21a20ecc1191d8a026c0ec811920361fdc8178fe10cf20d84142904305ea411436081ed0d3116f614285bc8e9319e42ea450384363802263c65f07790f0633c8ea083b30f040ec448f85e20b4c45843c187ca0f0418191068783046404d83c11d89101e12d8a58878304644a0850302da01f46b38e0101063f821b0c3e512520bac32e88610eca19bc2e541d98136046472f8eb3202625040ec85031f9d06060b6858d030205f40bb87590eae41941c18a3c83b319e444641a186aa099c146824c8137076449e809b034207641f880791dc5026e0ec88b903420d842038f4f02da07642db81a107e23a341429093000e146c28c85770a8210340fd88730782373c17884350135101e203887103b1101e0d08f5a86c307640d088c51e8107f603c80c083b306840ec8875033a3b820d0c48f06c2123c49e848f034207640fe88ed1e0907f60d081d9091e01d405c83e711ee3bf43a48e23098e3c2c20381fc898f131c67f474987ce01d412d81f31e161d244278dc4891f06740d081d9110e123c78a85b70a36146435183f10a821294003841910a2215c3de90e71d060a1454080c705e206d41e048878342076444388c51dfd221e47b8efc891f06740d081d9091e16dc5eb8f0c8d47358c10e85510aaa1282247c0df1e1507660ce81d886170fcc1fb842f0a3a162a0ecc8a906161a8c24791ab0b660762351c30b110e3c1c45a806f11f21a8a45ac06f07ce2f14786430b833a0c2c454c8871dc52266362883e881300ac20f430b881223b4185486d8436349a053c02b014d1026185836108111f3647f87cd22c510261858887081201d41f3884f1e0e1a8e2038dc688130c2c44381f31e190c2e0ce830b110e3892185c19d11ee0c2c204888707ce21b4741825b03f618446e3801f12821e140b086130bd210bc16981e70fde))) (q (q (ReplayFast.packedGroup 6 0x26c2d08f788e6b01ec10346fd80f623c4494834b06820bdc13d45a18b421bf41d089451ed9168604d85a11ef113ce3c684f28b4310ac37e88f106820ab42d0807b0b5a1c4c1a5827b031614ac16f82ee84f710dc13d4713894213ca37ec6771e8112162428f5a80ab009402a46f980f21ae2368c3e71046308413080750fb912162428f648c930e8477144859e62121437c86d107ce194c3248e8d1e9e01d442788831b9d1926368875d098a1bf2300c0110c91108667f84951aba466c13984210c011be637c801f07ce3a34381c07521011bf67a081cf12891be6368875d098a02e437c81191db51be600f86d68da3026c3658f78890b3db4798809b1ef21b4437c8e8d00ea0f9c2428f41109e029a242d06720d6089c2c684cd00ea10ac77183e7067a1e4c3e182810ee61214358884f0d3a13a237cc6d10eba13147a086eb80f61b9e156878d04da121c27946d181363de436186c71eea10447bb433b86763012208c65d08211ad608c8f128d4f229c329469998e6122a0e9c83b03a519c63618f5c897b01d421182f98b4216b43c68075097a128423942e185f20b82332c0770da1192e23e8a388a4f110c06685268abf0f6c206855f106918b626e88348c47192c41a461b88fa15ca11fc25b047d185633091a88c0b00d47b6437f88020dfa244c0690bbe178c24445798af23e022fac2850f2516ee0928bca85c30b84166458f8d8e403a2bfc7a50af71dfc6ce41158d8e04522bcc0351e710ee633b83b88aeb006486d44fb8f2e1aaa204c4091fb1130e1fd8f3c890711f447743b18d8e1b0481f437d86fa3b5c3618ed2812b0f9401484430762235400684f7012a32e2230d00d0d864042214c6790cea3f2a204c6751fd90df6360837c87f719e433a8f4687db14d444d404d84ee01321bec6c71da90c0e20983bc85b70b6c7dc86c71f750b6e36186c11f790ade23e8622855719e433a8f8e850f12940994263894a1f22120c6c90851084e01582b683b3098c46f419183222f320e9c65d0ed50736246860483670d04316418f8fbe0df2092c32f0b1d006e00d81248303186433241778de6185209fc65d03a500d60ed8034826719dc353412b839a465208ac6c11ef9044e40481d8817b1b147bd40538cd60f9416d84d1039201cc14c802f0d5e03a412784f900a6027c8b840ab8d823dba054c2b105221afc08a40999c8e41ec6ee405f8426044a01ac099017a026c0cc866507d200d402f80ab025602a43958e57060616ea054c67900fe096c4a0883b0b4606cc09f8533003e145c09985bd028a02a209fd009200e1b042de412b87de3fea055c09b0332017c33283e9081a00d41f580ab0cf20d8c41d872b1ce239cc2fa86c11b46063410a82aa8157026c1f4803501561cac73440ab81360664332903907d6017c1f4840d006a07ec03f825b128220ec2d1878d03661c7c055822b1bfa113c10d8241086a349c3ce8b010df2105a055c3eb00220aac0c090f1042a10bc09f405f8136066401a872700be04ac7e2865f015504ae39383e902561cac727412b87d63f64206807f08fa25042d181b3025605dc0c78de482ef00440b090f1098617a2095c2150e1e258204cc0bd02ee00d4393840d00be07ec7f08679013239ac2728fff050e04ac1158e01089e10d447e872a82571c9c7f0867902550a1e01a805f050d026602f80350e4e3f8433c809907bb096c1f685bc8133017c01a840d042a140c1ee8fff07c6048c22490450e4e3f8433c85bd0d82026482143dd80fe0fac15542878a0604ae007812a82ef017c04d902e817b0a1c05e83db07ba0fa401a81770e5639820bbc67906c6096c7fa817708c237da1eec0350e4e3f4205ec28707ba102402f8035051e02f482283fb0d4239aa1fdc6790b7a1b041fd440980be406a1fcc4fb056d0f7601a872700be3f82143c05f0136405481782870ce10aae0b080111186233c31e85790afe186c43b425d9cd241ec6fe42379c9e41ec6f2422d86060ef202fc0350e4e15ec02f412380e2102202fc23700be048a095c10720f601a40158161045a155c02e842f0c560aec85980b1094a04aa091c09b006a046404987cd02460d246d1412380220d24091405f8556026c02f8fc5090619e434c900880bf08dc04d847d04ba017c35a8de480bf00d401581fb002205842ab862b07aa042c148805d00be00fc217811507e60fe47f542ab846e00d404d8ffb0aea120c0159039002205842ab82ab0c5640dc085911f07b908de11b872700691a6e03883608d331b242ded067109241ac85887b4846f08dc2bdc035083f00ac04d841f00e207622bac09b0d6a37f211bc575046e1a6401a8fc50cf216f434d86a10af61cd472c469b8e6a3fda2decff507ca00d404d8ded002245ac0ec45758136120e60b81d884bb11f42ba825d03d22d8a11bc6e70d3200d4241823700e20d5c34d8e611ace368a241c03508fa08dc03888ff0b7a0b4c1758fd11ace25842418de68d331a64373c09b0d6b1f340ec4699806a026c08c809300e240546b38dfc8ce30ef480a462386de194a15bc1bd056d184e29085f784fa1c7415845d7802201c40d484888a171ce485190710a1610622e3c5090a1e422a2dec25b06ae11f412e85750b1a1ee4605819a8693458c47f832105fe0d222dad05b216229da2d7c073081115ee12d84618436) (ReplayFast.packedGroup 6 0x1cf423c80fd230a1d0a25cc4891ee512768b58f12891304642448ee289371b0c3658f6e8913048c0644269803e161a010c667003e453c17380210aea049413442a78f1e032204ac675054d01361f1804c802b005404a43b187622352220c61d059905de2808176887f008c423443d87ce1c0a1fdc6d103010e16007848886bf005c25c430f8c823cba182c4df0609018e0018062850f164c33b86cb0eba1e8c2a3879f0fa60a1a153c6cb1035032674688e11eda032422e41138cbe126a064c0c902260a9c187831306ae2c82187c30f0ee63cea187cf610cee249a089c64901be0a9c0be82a7061e037c089430f928a0a9c06f84c30cd60f942c8831312520cdc178830f115e0a3c3e1843d1e72192c716430f85d6198c5e481890a7a1bc424e8950854f0d7c064830f054e2024590404d8a46136c24f81a900d602bc026859e86bf03241878f5d054e026c7ab8f3b0cf22262187c2a7061e026c7b2430f854e237448384c70c820c3c1af86c511fa3d0c7a88e3510ca143c05d435f861e131c3bd864b06050c3e15383bd0136046444b8092854f1c44064843f054e19d4296830f1e92192c08c8e2f1dba1dac41b430f8c921c4421f82a70a5a19d44708593061e20fc4ad8f39044638b2187c0170a750a9e29686491eaa33bc67883fb1e8e192c3ae828514b241b487390bb06be2a041538385061e1bb221fc7110a5a11041fd843f1e8e0a146778cf10eba296483690bb21ce0d7c1538a81070a0c3c419882b113d10fe388843f110d14ee08c87ca8937126c29d88cc88831994443443f803e151c2b984a508f21074216853b087e1102443c0c91eb51c4629686490e22032406f88378a5a3d8479d8677107d1c4626187108f9723047714711907e3cf2332c1190cca3b8a064c8e11eda032422ec6411e610326064871108ae05f422b8649098624b44938f46830b0c1c41b417d8232264c04941138986249c79e40c991c21904064845d0226032432081851e523ccc3e5817d0232305c76c417d82fa3cd23e5cf2d02321f2a0c2c1130192026c3888901030a221c4868679231605f47a2477b9e7219e441f41858ef619a40c2490d82f63dda388c40d0c821212089c0c902262384320845d8c0a3cba089c3e301921034320845d090a044c793867902f6112479a411388ae044a22ec9010c82117438880bd0ea6241e33c8f409203032446ec09b0225117620684848193103447086410192117448288dc91fb3ccc2628f4291bb130c296875d21ce1e7c46e8f2d15663cf246ec75d0f3e439c25685471e6e2acc7a3445d9e5e3dbc7b98f3f0d8619dc48840c9881a1904482864111c2117446e86690742046406448dd881a3dbc7b986c3074224147b191450b2e1d2625690a288bb1904206890511c2117448684c311ba240222ec8e1122e241c3a48641081a238447e84850a8a0da422e8f54922f237c7b19145095a428c1d085968e93190420689050e91244641f8f3e8e9323843a4890d9ee2241e7b4892d1efd1d263a484c30c822384483890091fb23f47b34907881a05ec242490192023d8a3a4c641081a1d24482c4570909240e17882ca8e9323843a489030c924512481c65f003e237c47249019eda0da47bc48fd9ede0da47be48eb89922282470c8e111d523b61128f5c91d70f6c7ad48e191c23d042ca88230c820f6c47584850cea3de2475c64107b612143cb818711bd23a633a879691c70f6c24248e18c82208c1ed88e11e563d7c4718f6101363d5c33c84c50eba1b0441d8f5c91c70f6c7958677098a10ec24248e187b6121479884038cf212b420148df822a3dfc3618f7a91bb05ec7b248db8d863ada46ad03d0d86410230ec61d0a2d23463608796918f043408e48bf851e40ca45cc2eb10f9098e3658262916b381c3618e02915b046478f480f8da6203a454c6cb0d923b5a451c6cb0d8a3fba125c28104aa092a448c1191fe522362128fc2910f3ce433c817b1ea51f663ec844689870fec26186771ed51b5e03c86d68ea712b42854117886a045a0c3c1870ea603d23bcc48d0ef121d67068435201521ce25687c881a701bc0694097812e386a3f1c7e30cba1082438c7fd0b4614c225fc4bf088121a62468dac90b306c41584853879e17a2067c47d019d1c96392851882671664099402d87d200b2320c66d129d02f636480bc881f190420781e90a1611645b142638d924042099c263026516f633b85bc83ff18240ff4851823220d2423c107001e0172416c3e710c1167608c859c903f1b24365902c902b411436390468f2b381c3638e0482ef05dc48f86c32099132e73686c71cdd0c0632f879485cb170c03a8637099631e212fc353059e1f0489f830105ca097c1eb826504951a6634c8732828f0fa404b83530f82051c31d456780e60fa48408353037a159a403c3e90e051ffe286850f0f8d1a9e21a86a681cf038c0734403898a100c42b88068fbb10d445b47cd87d21caa392c5410e4916e62dc806f07d2148c0d481970292450a3e5c09b033a3b623e1c6cb0d923dfa3ded0730b9d1e5e25688a28f0b01bc10347798a6646c2296c6c50d963df219dc00707e1040624681010a5a0cea3b9c3a116411dae1a987e08e933d8c1d086b48c930464324473782323d8a242cf65090a3cc22d0c119039e3b62242c5a10909108621087e08b43)) (q (ReplayFast.packedGroup 6 0x416c10a820523720a042178a72853b00542fe4245848a00ac3e581670fa5091614e839d04891f4e1ad82b105220d423e5c5570c9e0d6a3bdc6c90d96384a3b9c4c7128914b601580e28937126c2968f7288c30894230458f9ebe1b1c7b0446187f600541f4846120f617f401a840b1cae16f4805446187d21cac230457f85e207aa230c5fd006a102c26381fb07fe15fa205c4610816163a2fec4c71e9d12be7ba86c11eed10a6214902b0d8e40a21d9c3b3095d13de27b85fc8bef115c0fd848489a746bc2c881a90bed070603581070046134c0e044f1837a13c21fcc3f91e3d1dae2d688ea8e5b230478447258e8e1ac2033c3a500cd1c4600382c28e070a3c72f47018aee12ca378c3531b2d1bb678986ed08fa36621d1c3530f8244fc1d146ed9e2615cc6e446d186a601dc0cd46999f861b2c7e546718d8a3b52172c3e71981038e135822702e607142ef80e305c9109e36286790ca621ec28f85930a8e35bc25285411a7a10bc01984268ccf4414736437580e20dd2099c33d20d6435c39e81328ccb44140bb46638d8a1b2c73c4145828a146a30fd00b0d8e4022257c4af1cf1102e366840a87671b0c3608e7a81d70bf41d9909109a61df43ef80eb0561187633a8599214103ae148872f01d5102e3608460869f0d3c20545fd9c221b1c70744f78d821b0c70944298d821b0c816440b85fe0b42135c4cd04d50e06246820d102e102c22981d707010fe68b58ece86f3000c1f84375837a00bc1f281c909a20fe2191c7250a3509ae03c826b08e50bb634c84f7091509ae243869883e3236c75d41d99f961b0c7e341d5885e012a0a4c4290bfa3f020a2c149032d049600e82e703aa453c0928655059e0b341a085e9028a04f40ec4125803a0b9c09281d584d601b41bc81f11786093c166832303aa4292092d14f06ea0074176812503ed181e1eb82b1038613c603980ef048a13c430f460182c617a22ffc4351bc917d619b81ac83ff0b9c1668657003a01ac670893e835b1bdc038802b037a18940d685bf0c0e13640ff453d83d2427405d45039d6a41ec6fb409981323a7a05dc47d17b602ea12ec25d1d7d04be1f2812e898f19842b5441f88fa104a153c73920b6194c3ce8731037706ec47d401587de00543c782a7083e181225fcdcd0d362512153c015006a0a9a25ac6711ec100561f78014893f39943618e62802b1e3c00a4189a0421b0c80e401583121cd400a42a582323c42134c53d01ef1b2c362903e81b314742a080f701b213620c4c189205e062400a801f07c609a408c91c71e2509a60c4801504d237f406a86b4831320c425a84bf0312127c00a801f07c641e415283e3003e41e433a906721ae3b1443983a11e2912d61348189097e127c00a83eb07c612d40bb86c3199e441225ac5030cea1d7483390bb21ae0a044208e011e2a12d443980731d8912fe8238189893e005413484bf03120f8c00f9079098e151c25687da898f0f8c8e3418983121b2c33a877f003e0f8c705836905d236da25fc0150742165a24fc831098e127c80d84bf0029131e134849f098e40748108df50d8617fa031c0630e7e24da24fc49f002a12fc293c11907423c3225fc66b1ace01b429344b5a1aa439c53b449f802a127c36586c507420464791449f802a127c08c83a10fce370a24fc269002a17fc06a81190e0220d20c4c66901fb0e8442840d580ee21041a9828104a2095444540158f1e035400a40cd8bc2033200ac015081200547f08015003e03f41f1811922d63bfa07ec0150cbe0f8c8828113003e03f20bdc73f0c0103f67ec8feb1d4a05ec13c8fd0802b005406ac48d0226007c10688312362197c1c081d705fa178440b80df08a603363968530802b035441881890cbe0f8c8828177002a44cc066875d0f3e411c735825b0f4a03f4281869b1e290336066849d84b639aa00ac8310cbe0f8c882817701aa062400f8015093e19e424e449f9062197c1f1910502ee007c39c906720e2435c24f83e3096a10bc607916b115912d61f1842d08f212fc25a849d8232127225fc11922d63c8224fc8310cbe0f8c8828177098e110e73085bd204d005625f865f07c64414089865f003e005439c907104f23ad42218479085a10bc6078ece88873afc2b98ed0802b197c00f8a59002a096c4728e68802b0a1452c90bb04b6086c73080151b450356413853709b610bc24f88310cbe007c1f1910507021af430e804d01aa110c25fc6770cf240ea221c17708863b14472902e8887203c36988e52071035641385371062127c32f83810d7a044c06a84bf2305035600f83e309b6209c29b8831093e197c1c086bd0c3a0134882817707d6110c3ae879f0bea00dc06a45f588a6157c82385f51d89187684a907b08a5110e4188827093e197c1c086bd0a6e136c00f804d0c3a110c4a5461d8972114a2cbc1191e41161e36586c5205515d64518fe70d863f8a0f5c28103d50a9615281768a7b40d436190308a7704643f440cd819a148e82186c3208d033652c8ec4802b110c0b080cd0029143e76386c31d9512e63358850896b164c452448982323bfa13cc0330cd612d425f8279227909a61f1801f01920ba40c4c0c903f6062422b82690909062625c84c30192007c1f1916b0e56165c0c483e30192007c8b58ee30936197c2448f631e7e419c19e88ef20d6) (q (ReplayFast.packedGroup 6 0x249c263809b082203de454881481cb213c39584c7013603dc05e80e481ef131c04d888301ed057628786cb0ce102ae263809b07ce213c05580a88177131c04d8233017616e40ae892906260ddc09f415d81761a74263809b02ba1754073415d817601bc263809b07ce10141fd81038d7213da05dc103044a131c04d80e7015b131c04d83e7124a0b4c056825b0175040e263809b044a040c05e83fb0765040e03a822507ce213c263809b080a0fec27b40f787d6229c70086cb10e903d626586cb0d9239ea072ce6b0d9639d205ec8110fea1ed2055c21b00ea131c04d83e711061fd48a380ba80bf131c2fb80058142017c00280bd109242c432980e5002e031c41f80ab1bfa0e7475f40e581ca046478984ff017a419c8358035107e39a42de823f0bea3b0a072c0bd006a20fc3bf80e507d239ac2de9034817b00d405e80f70d961b244959040817b03d401a80bd019e24ac85440f5817a0c4c19b815d02060044817831305d604fc29a80f5121e04e20aec21b092e05747334103844a37ea072c25d0b7a40ea05ec03504d201a60c083b0800b028402f803507d602f4493892905d60c4c178833703de0a0432e80050efe040c38b821500d2142c25280e51c32005c29c892b118636f41208dba81cb046449482f10efe00d4072839d125604ae70582411c1903963998e2480d302f4002892905e2249c081877f00d2085c762406984c639ac1ce8e00800b02f401a800512561b243659052800b02f44938035000a01a40678ecb0d8e24ac76440cf85d60fb40e94069817a00144938ec506c63862002c65d12520bc4189833703de0a041cc82eb006a08cc1128005002e01a4095853912561e5401181072156042c072835b0c2e0dfa002c92905e20c4c19b82eb006a00140e580111cd6096c11f80cf1015001601a821b0256057400291a50995072e6d0879504b608fc8d2880b000a033a095c21b086a43dc89040c7843610d437281e0817b02f40958217018e005c01a84c7107e1dfc76281190396086432c800b021620d210cced1012a00948aa8e84839736f404a8db8818f1ce482d906720d6194c84e83df0f3a0a0c3a9828514b212b43a4873111f6031c60983ad150223cc12c82570be610cc21881cb071e11ec10c8c6910790a0e01a81031c2e386c04a8e1c842f100c45b818d085e08544678a86834701ac085c10b05be05ac49f412b817a098c09541178436045a081c8492162419c8358653213a1ee412d87a50c5211f4046808f237a08fc56081e7042e129c08181750ba20d9c3d081a282571ce482d80350efe02ac10182050432085c141812b073a3804285829d1c1104ae095864b0a1639c414ec51f103211643eb412b909242c4833906b0ca642743dc8e6b04b611f42de808f237a08fc0f38d8502ea17441b3812a84c70fa41b187dd116e063421782150e56233c6d140bd806a02f436586c5048a198c13187ff1da9098e01a850104c614ea122c47d0b8d02f601a80bd048a143c14284ad098a175442b83df1072227406388790151091601a840301cd02f601a8523006a0fa41b1872b03020eca05dc3b308264412055c8492162123a054c8b50d961b14708405f898e07ec02f84850cba131c064892905d602ac3b280a90b9502ae189823312520e6432e84c705e20cdc0f78281044a24ac17585cb0eda0d6c05580c903da2ac428540ab9256091202fc4c703f61214050805f015602f426380c901520a7408c864b1dc60d2405d429d898e181205ec0ab00be131c05e81ed053a3dec04a8f7e853b103c1208f7c83db131c7b6413380e2213a05ed067019219a40f680bd04c620d408c81331ee5098e00b80690352148426941ed8c963db205ece351c62025471c40bb9c6a38dc2078e308157017c26380c9093602ac054d137128246bc05440ab817a02ac7b8405f898e07ec1f488e300be194c3ee81e9213a02ec075c0c91b9e41ec719405f898e03240f684af0b46250402f91af0c8e13042a780ea848b1f0c84141ed898e060446f41c1850a29640ee90ba8143028400a8eab107e028400a8eab0382131c0648035124e24620f5c26320061b1c80241c1898e032401a89271046102a085c59103521484158827d118d039e411837c8143118400a829d1fea042c01a8075044e13340b981c1005610f40e280a10916039a0e0c03500ea0f9c427852c8217042c0348fff03da00d411981eb020e070408c8f13037a09141a886f7032e0bdc1488a8e83d707ac0f680351ffe098c6f581191e26086c39c87cf217641c42bf410b9ffe07b41828023006a04647898071046605840d6864f06860d3417b82b102161f4a182c1ed006a3ffc72981eb04c60edc6f541ed9ffe07ac182803504c608cc0f68385006a40441318e5b0da61fec3d241ed806a098c11981ed070b01a408385fd048b091416841ed806a098c80488850232129478387330502221425585450b261d7432985730da61e7c43d851111e6317c62d81ec860b3ffc01a81eb04c60e14182877f1be10c162c9807f0a8e15cc255803504c6194c43d877f1bde30d461c83050da50e1601a8263070a396c1db8df0870b00d413182a98b7a15ea0e0c2a9070a07042df41eb9ffe00d42638669060e015c19b892b1232046439c906d106a41c40f545fd85e20e72122d0bf04890e7639c871720e2) (ReplayFast.packedGroup 6 0x2a41d08fc4818f031c82180c70cd604ac811406382c2018c39f864312b904ae334812b098e3dd401a9050825719648278241206e04ac3698119086a3c7437c8e08825719dc7f483a102323c72063c4c70cd619a40958f6d208a406c01a86c1208e07bc700821b086a072c817843b0cea4354329873918e2031a0e5c66b2036131c7b68e01086a00d482381cb098e3db4700821b006a39ac2968ec501e618440228fe10f6201ec3bb41ef898e3db401a90470cd24114360866b203600441098e6b042e07bc817421788fa19d42418bf31e2a12b46878ec48427131c7b68035208e19a482286c10cd6406c32c88f9205e19d483d82a71d8907be33490450d82131c7b68035208e19642de820b1fc104ae263866b02563d6c01a90270392149c7e8412b898e19a40958f77006a414c04a903902f6382c008811900aa3c7a0bdc4c71eee00d4829809520721b140f9811900f23c7a095c6690cd619b432c8783042600d40bd812b1bfa147c2a287190f06046446b807903dd05ee3c182130cb2147c2a28719085e1e0c263817b03dd084e26380c91b9e0044687894483e700d482988830d4e1ddc33b8fea83df00d40e8c1190d7221d46e381c9074237920e5c7e303923f82013c655004d072633b80a8838324247cf41bd82e6133411382990f121d3434286b08363204c23a41a38d723742072c75501c9057e3aa806d235e06cc07ac25104a60b3c14b804e81cb1e248b6826f0e1902ee3f08d5d068210da054c1a3039202ac05480bb01be039441f83e5098e03d40af802908ee12e20afc0e501ea04643bf88af1b5503d607280f50c963afa07ac66b006a0f9470e8e15084e07ba072c6c5006a0f6c1f280e501fe249c33240e5806a0a3c45440bb8156037c05d80a90346072405580e50eba1e7c01a83db07ca131c07a828503823b94700802908ee157c3c9904681eb0f6c76240e587b603d407280290cd6057c24e8a5882bf0f6c70b82b71d7903d63ae90d5098e078456081c10b8102ee0d180ab07b600d41f2866b051e21840bb40a981560f940178bef0156068c0e483e5015203d40af80a901760f9411681190c9604cc78940bb806a02ea07ac1a3039203d43ae879f21aa1ed418180aa81eb02ac0f980ab005e068c01a83db081a06f405e866b0faa40d436388be8153037c01a80a9017604643bf83750dd902ee28486cb0d9202ec05e824503d20fdc07a8479210903d6147904081770f6c14780f4815300d41ed80a90efe02ea054c02f006a0f6c0e880a90f2a06c40e541d1806a0f6c1f2821b07ba03d420986f30ccd072e1ed8da10f2a37ec23e80bd0cde0dba0e4c1a301560f940e581c9002a074401484770689074600a81d10d42005c01a81190e5a084c10d88c11b81084e3ae90d52176078c142823501be19ac1438ea88393068c05581c90426005410b825b14b23aaa10bc0151cad084e00a81d0839302ac0d181cb002a072412d81d1119107c686a88aa83a300d41ed81d0839307c400a83e5039213442228119042638820f8c01503e2086c1ee8015006a396c36582a883e3131c01a81fb1be2367436583ff0f4907be4308e1a8397072c05541d1851e07aa0e5c3db002a3ffa0dec70301e906c6337882c834702ac0d181b1098e1a8406441b1898e032408c83751dc5068e05584c707b63db2084c4cd05221aba056c78d04d902ae00280ad014202ac08483e70395042601a84428143028400280ab015a06f408481a3006a08cc08c892905d60c4c1cc83370362232c28e82550fae11e42cf8f0c8363005c44d81b10271042627f8108837b001405580ad037a074480d41bd8142001405581ef0159068e0f781bd0eba43540d190172026046428f8f130fae01ac00b81a908f202d412a8a5915823ac42eb8df2834706f40f7875d21aa00d40d1901d205604642b98f0f08f2167c12a8a5915823adc2eb8df8834706f40f7865303d2406c08c86d50a3e10bc3eb84790eba435441f877f1bee20140d18e7e83df06f4084c03503de042472e41ef9cc2192c2de9020837b06f40e8c3e903971dfc41f8502837b00d473087e5021316f480c40ad8156001405084c7019202b47ac810907ce026c03a802b0d721cac0714109898e03247ab810902323b741ab81bd13261bdc31d8f5d0b1a07447174109898e032408c8edd00e206f40ca81cb1eba189c49482ff0562192c71781a9002e042413b91228397131c06481191dba06f47b085930a3e0a6c11184791c5e167c31d825520dd06c60d8835a815b131c00280c90156028425e84c71eae131c1f480c90ca614f43958e2e8157001405581cb015906263638188839700d408b81cb204224ac40f41cb806a045c36386cb031324ac80f41178b0e0622056c4c71eb21b243628f5f12563d72055c0a1000a02ac1128035015a10a43e68822815b00d424f825b015a124c0f840ad806a127c1b184bd20321b0c80b40ab800a089426384b51eba026c36081811ebd017e3e680c8800b0284002805f015621240e580ad0412045c41f88f91b6d02b6263809b107e02b20e5c3e70e5601d41f3884f098e026c25e852c81cb36d42038da0817736842de8e06815b3b442de8e188157017c00280a1017602ac0e583e700ea0392055c0bb098e026c055815d050a249405682d31dca23e405440ab87ce01d439580aa8397))))) (q (q (q (ReplayFast.packedGroup 6 0x5a60b4805500f61b9c700416980aa03961d08318819b1ae4066405d80aa0174053805500ba01cc063876b034205a4389405d80aa0a64072822d0047008c02e422d8242015411686751aba36a2116c0551aba367a072c0e503df37f4090818f8cea3832072c05500fe017600883a105160f340c7402380460394007810705ee059c36e805c82d30bdc0b441a183420b0413883d7052506868ee83390611063e16f81ee82f304646df416b8d72375204dc4c70135019e00883d502d616ea030c35505860b4416783210016000c8b68711101219043fb81a1031e08a403e8cad1282049c158843700ce09343a891650d121a343418061077a05e427686b08243165402a4059869e18aa02ac263046a074402a8de5045a016413183e90022430c215801101f2424c1f5803f87b6131c0fd870f09b224dc36f8229007e0ad439f870902421ac2116c0551fc2074402a818500aa37920c2c22d0181018e2a0818480b3098c031805900aa098c14480151f8607f4212405984c6018c02a826300b20a2600a8ddc80b30fa400a86f907b623e400888070e1e424c36f893705e20a2202ac6771c1a098c0e8801100aa19dc2cb88f9002203e402a80590cee411a02cc1612126016417882f705130f6c26380c902c2004400a802503f61c3c03e8215079e1e6445842638c823e2433c82631f510a0e33c8fa884c73e241318677050607f477842839bb606746df427f842a0b4c4298bca84c704647c4867704c609fc3bc852f1f3509fe12c8f9484c73eb47c48191043b19dc7db419187d60f9c19d8bcd06f21d8449e83f11ac616dc2bb81910caa1ff410e8531097604843b3874f0eae1a7c34a856d06e609fc15d826283232ef40c8846b01be0fac5de8191079216dc1bc833b090e12843be87590e9e1a04358839b0f360a7c15a826380c2375a12ec0df0cee3e947cf8bcd1ac615dc12e8bbd096e13bc351425d8cee037c7d285b70caa21c212cc01b045d095e77381191f0d094e08c871a8467147428f82d71f15084e03880e883e7190479341ef82d617a20e5c3db02db44cc0548fe6825700547574123802a4012066c0151be1018e00a81488037018c00a801a8127409c33a9014803707cc00d866d1e61006e06681f300c619b40498fa90226007c33586590caa006c24682070426205c106807b08a614c427781d709ae0c04392409388ae072c066872903e604ac03186690cda195408c80930466094c0f786790a1605b425684db085e1b4c0918e9a82db094c00f816c83df19b40f742538d921b147dc4233819a14a4031416d8cf2390c472875d04b608cc86a879f1196079c33982a306ba0e1c144816d113d072e06681f30256018c33586690cda3e8c79586c9023213740e58123003e21a447f804d1f3a0b4c3f68e3e846719e43d240cd83e604ac031866b0cd219b40668f2b103e3e9432c811909ba072c00f916b0b7a013471f40cd80c608cc246866b0caa007c0898bc914fe08341c080cd088d08ce031801f025619a4336865904663ed408c8fb71de20da48b58e96846719b47d44213891a205c10687d90b4e1d9c2a18470841745ac6df41f38f1e018a095c66d1f5a005403140ab898e3d2401a8ff880c702ac09580628157018c33586690cb2009c0558035208e205480d81c91fc207cc81786750ca642741d08f15090621cc735872b1d8907ce013866b2036018c055865900f61ae43528e00815707b4013c02700c6131c33586690cda02ac0f98f45098e19220f9c4c7015219e424240ab804e018c33480350156414c0e48fea81d719440028fe48157018c01a80ab004e19a432c80eb20a640e43658119125a19d432591b507f103ae03180350156009c334865900f6414c36581f30416382a055c0270cd619a481240278cd6018c01380ab0cd6149a055cfd1015619dc109402781d6018c26380270cb208cc1298219806a0862129c659004e018c07582330742165c32c802700c603ac119867502321bf4789424586820d2c13d4233846a08cc2448235046619dc2cb4235898e00d404d8f410cf23d92119c4c703a208cc7a086771ef10746204867903a108ce2a2807904661ae449485ff12c21e42119c5450cee1ae4494833f1c1907462048677207503ae03184c70cd619b432c80eb006a074411980a907423fb41208fd884671ad4120859683a31964336866b00c6131c07580350da610d405481d100f608b603c848881d71b4c21a86c901d6192c24242198e4e032210bd183006a3d5a109c4c71eb600d481341c5898e3cec01a8fd4837b3ea474b81711bad018e03180270cd619a43368119037a07140e581ef1dd23bd47898ee7077e090477b41ef87423e220e5c4dd07423e0a0e2c1190caa072c7d184dd1f3a1b244c982eb12520c4c0e290671f4a172c19b873d0b2643820e5c1191f2e3ed44338fa9132609047db41c58cf20ee44c98f12837b19b47cb866b0cda3e840de80630232009c334866d0cb23ed443389930d9201e47db86b90cee1a9c6eb41bd8cda3e2403181190cda0e8477840c7853245b40de81c4804f031c01380638cda3eb2013c66d018e072c7cb866d1f6619a4336851f1f6a151432c8719085e10d46eb80110d72018c1738026839719b4063866b1f41031e063812b9ffe131c7a78035201604ac33b8fc507420d12095c1191e0e) (ReplayFast.packedGroup 6 0x46e670814d0b1504261f380d5043219f4343834f08d21d3c354812a81a3010c06a80c507ce027400080d1092204248808227099213bc0b2834f128208640e382ef0d0e053c16487568213010c06a801b01a20f9c04e82d5234e046c10c801b0cfa1abc084832d0c55046e06885b30942010c06a801b018a08bc24a80d702ca0f9c04e82d5092211e406f809b0192196c33e84130d5e096c1e182ef05a6079c3fa87b90252023206bc3e70cc20862068c043018a05cc23984750c5e13bc06886950d3e1d440c98165000202740a782c905de0e5c09a40d1807e00dc06a801b013a11cc23a82e5045605cc064862f09de158c1f3865b0992037c117844f01361ca43b4867b0e8e1ab406b8915023e15f400b82ef08260e0c169825b03ce31f43fa8a5301a2046c09484df0ba60e5449d411f80020c72062c04301aa096402180d507ce006c43080c5013a047c2d985a70a7e160c2bb815108e605cc0bf415187ce010c06a801b10c20274062811f0b4e14fc2bb858302b600ac0a881c30c561afc084415b813a010c06a83e700362184062811f0b4e14fc2bb85830b66026c28e84b3000233fc23c801b07ce196c17284130cfa032412d86af078617a416990ad1dd204647ca411f87ce006c4309101044e11c400384910a7e18d42c18700818b037c02180d5099212ec08f84cd0a3a0f9c00d809d007e00dc117865b05ca03240ad85a708de0b542778165096600040628695105e1a7c3a881931946215410840c588de00fc06f809b099a12941f38861006e19443ad87690cf61d1c356828101ae02c420985e904b60b4c0f387ef0fea1fcc3dd8129112a031436c8e9882b7035400d83e70cb61334264809d02b61d9c34384ef08ea05940bfc0070965056e266803f006e12ec8cd811101aa006c172822b0eae1d3c1cf86a90d3e04ae163862a823f106c2a6811f177103562db86a30a3614641e884c90976047c044c6210d29010e297864104b2035403780750006095404d803f02563e1c6838e411f2a342c74a80f30036097421a815b0a3a09141f9847902fe21343d690af00864674044417f807e10d406a8075000e02742e78417094a150423885b30b4e12cc0b282fd0d7a1abc35583a902fd091601f843501e6210c42290710f5e1edc2e780450086022425484b1063616120adc03f086a03cc1fa83cb1086211425484b120e21ebc3db8417008a010c4cb8569063611fc0ad42338036037c0ab814f0afa15841c886850bc104ae04e812a845b026c12940d5813a0fc406a86410257026c46940d58c82026c7d6409d81aa067404e4129807e04844418e9301e638fa090ce9101e638f204ec0d5039e048401f8641013a086c10e8f88813b035406f803f024201e4320809d04aa078c3f787f520b604ac33b8129075a3e9444182071f3504a604e8255007e04840f187ef20b61fd406a80df025201e43208ebb1d3a220c1018eaf05e208b2095c09d04aa00fc09081e30fea035406f812900f219040958e8f1d42068444182f1045a3a7a095c09d04aa00fc09081e30fea035406f80790c8208cc7c18883025508ce06a8129013a095409081a105e208b40f187ef01be00fc82d87af20e23f143188fd0845b01e4602848d22de1b5c25d85a9000213bc5ff82f508360e2a094c12901a90686436803e8243035426381290191035626381a10192027406a84c3007e00dc1ab834f0692203409041a181aa06840e8c03503a104860388121057a0d4206ac1a101aa08b2049c03f086a024a116c4c7045a03220d0c4c70c8206840648f2d0cf208b479341a18c82027412a8283074206847c288ff06ae06641a7913f05a6006c7c3827d03ce08bc71d87f51f0207a411987c4845b0274139803f006e05ee14c84f08257081c7c0409d898e1bc404e807902520324320842b003604ac1168f8907ce218401f821b048a220c3fa8fe91fc207943c184cf02f5091600a8fc4845b037c7e8412b813a131c0948641007e032406f819d0cee04ac7d28ebb04360a1410087f92162451c3828e64825719dc04e8641033a3edc33b809d007e131c09480c9033a01e410d822d0c22451c09588830fe908b6263809d0252032433b819d00f208b43828e1c845b00fc10d8677075a20044418015201504a601f80370d3a09aa04ec6f1098e04a406484c3013a066400d4129845a00d4094422d8de20742094c6f112160a0c7c4409d869e0d5c47f802b00e20d2437b86250c5604a414886bf001a1ab43a3809c8433006c32d41ef9f0219dc7cd41b59f6219dc7c341a185560ee47c2418fa2ee3e1a090c73320c60d4206ac0d5007d030e263821880cf030c0da834680bb0d0417182ce80ab0f1401282f702ce05546c5814e807f00fc89f818e807f015401f8067049e063c02e812106a600940b382f70f55019e02a827306a601740c78121004a019a0c7c055007e05a612280f4824305a40f7403f824200fc0c7803f02d237f201fc05500e601dc0d0803f0459098e08c81b6845b131c116867502d2015403b81b7023240ba116c16900aa01dc263822d036f06dc00d8834845b048408c904700aa01cc0d08077007f424c0908015007d077e73283db1cdd06860d081210c823eda0d0c64102d2062e33a8fa880cb01ec21181df00ca09b20b4c05500f60f9c35c816880cb0ed42fc818b00c9)) (q (ReplayFast.packedGroup 6 0x86c01a8b05083e402a01cc03f006e01d426386410456086c013809d01121a5c349838309d21af401c803b0be202045828acd12b229345898afb010a138c1b585d90f1615c44474081807e086c01a867508b6255c5658a4b010239d201dc0890d261af401f8037004e13a403a84c70c8208ac10d80350002027404882fd0b8a059401d845b08be2c2a048c0890d261afc013809d0d2e0e0c03a803f0ede179c0538281086e3b940b190f2811301d4013803d000200fc04884a30c6617b42f285eb0d221afc05382811dca0b4c09c813500060222053c789049e09340018007116604e48ea83710e19024603a80350002027431f86370d7a171434880a7049a1abc35886690121029e013809d070600fc01b8075098e19041158789006a02b410d828d1912029c37a816f08be293c0ba8af6814f0f343138cd280eb19042ca8001014d00c63c4807304e2099c018860680a300047d44027804e010e036816900630314889402781da190401e8001006219e401385790291009e32080310cf23e24018867901da02740138ee301921cac1f484e0804f19e401f86750002027401a8f010086460c24b8026808719d408c81ca806303b43208031007a00040a48f93006a3d2a018c09d00023c4c076864100863e1479e80351fbe01448c083db00610146000809d1e2600c400086411f0a125c01f4043800219047d480010c8203b40288075013a3c4c02180c90e560fa439b4043802e000404e80350086046439583e9226501d610b807480a302740008f1301da19041ed86a10192014433b8035023205b2056c001013a06da053c18b1f6d020e79686791e4d01d67ce86791f05014608c818e807b0f8c1f7801b21a100c608c8fd6804f04648994001807e00dc01e80010006009c246841d041a10b406f8453091a18fc31b81d709da07340808050804f037c32084c7000201bc0138031014e00f403a80c91f8a00fc33b8eaf0c22396a018c00100ea032401e806f00060274018867700860a9404140438cee00fc10d843500860a141d683c11dc9010e7448119092e3b2a018c0a71fa200040378075014e027401f8043006239f408c84971d45010e70f8119092e3932018c03f086a086c0008075000e027407980fb008a0bc43d787ad108621341f985cf132a11e4252854108e2055c1108722804f029c7c4803d0439000601e803f006e000401582270d3a0be40714001813a00040188491090e125402185ad004e09b2021c031092a124404e80012202132401384ee806313cc000c03d013a00c423981b1097618f41d780ad0c820004053803d008607ba056c0df0cbe1d7a021c03d013a029c0008043111900c63208001014e00f404e848d03de00c4021c67707c2048a018c0a70002123404e888c800300f404e800108ea05cc02181b1075e178c01886bb019100c60008173014e027401f803708e612ec23a803d008606c42f180ad0c82037c06a867700623bdc74486111c5100c633b803f0062220c4008119036a1cec76540d5800205cc01f803708e612ec23a803d013a010c0d885e3015a0444053864101be0fac31e844d094a095c06b80d48063046401840d782323f8206ac03f1126387c4418435146a1fd41248a52815b005c5624043800213ca013c5510a5605940218876800300fc01e8037090e12540008227015a14b2000c0270002125406f80a7007a02742638fd101070324320803f0cee3aec0ef8f1101063e92018cfcf0cee4082013c001007a029c04e849108f200fc01b8883086a28d440083f3094a210c8809071082e150406d801b0b86182c30680270d661aac14082b90d0a035c01881b501aa080410d80c881b700fc23c8a35094a440424380ac81ab23d46c9880303e9009e32a887e80030fac27f8027014e02742488479007e00f401b80d5086a28d41f984a50232210c8808bbb0f5e170c305860d0d661aac15c86850cfa035c000803111ea364c0fa815301920564023821b1de1035e0ab86411b25035606f8119112619dc78840d186960b42053c07b014e031617b8168814f01ec05380010fc602740b482df079a1802053c03f006e029c03d809d018a0a4c07a81630f550316062803f006e01ec05383e70486034425d80d506b2064c0a781570afa06e4136826104650356264803d013a1a1424084a10a2a059400d814f20ca1ab2068c2431b02228434286e0818b00fc01b80a700f6027412787ab0113058c0b44043800212ca01ec8f70c82010c04d809d01aa00f40448257018a03441f380d508ea18bc23984ef007e00dc06f801b045e113c1a78449025200343a582cf05a20ccc08d4089807a05cc02183e701aa006c04e803f006e000c037834f04320b94115811f08e212ec06d811101121da43b3867b070614c406b82f70562042416380c50d521d641648138823f0f9c02180d504320d3c01e801b08de047c094c6950d7e18aa08fc67b0e8e1aaa06bc0070306053a01ec0d708da11ac03a8495091a11e402180d50036026c1f3803f04320b94343867d082603243ab86af066e0a04084825b0472204401e87b9132e3a42084c09b045a3e1a06bc09b0086035404e8257092a034402180d50036031411783e710c2037c01f8037069e08642249081001a035c227822b0cfa1b6c08491010d5e1aac2d9829f0e9a12841ea82d10e42) (q (ReplayFast.packedGroup 6 0x5c0c3418380d606a42908591002e0b3449f83250562060c0c3c0af057a167a0c1c06b035200540b1817f032e23fc44d85dd127e160c29f851d000211e44958fe5018105fe19882cc82c706a440483530da218ec30685bf0bba177c44d859f05c609941d14145813200540008fc300323ce401a8fcb0b261a6400b81451d3e054c4608fbe828b005404c800100323ce401a8699001e033e0808ddc813300540008457003201fc1f483db0332051c06781451f7e3ce40ec8101027202620a2c017184605141af81438286145a0a2c017184606a4035851d0a56051403581a90a4216442d28457019e005c2c685b1018a0bf423c80af021e0fec158871f05be0bdc36f8163066902862dc81470c8200641ed8fa9014201ac1ed8fcd1e7a125c0858de082eb42c4055417380d60474024800c823f147c08f416f816207c4070416d8b1a38fc46c919b1f4a164c7d441698a3e056e36280c082af10d41b180811f520c8c2db82da8153076c30a856a8003000405440a18002028205ec0010179054e000874882a300043a9414f8002061a0a6c00111a105260008414827f0004353413980021e5a095c001081d04a6000823e82470004325411f8002088a08dc0010a15044600086fe821b000469e410980021f92083c0010f9d0406000877e81f700040c640f580021e92079c001182503b60008a4481cf00048de40e38002239a070c0011195036e000906c81af000436940d580020a6a068c0010f8d0316000908a818300043eb40b78002428a05ac001213502c6000875c815b00043d140ab80022122053c00120cd02760008464812f0004233409380021d0a048c001047902260048c94810700043de408180021f7200cc01900d606a417381ff03ee24fc0fc832f04ea0d3449082ca801f002483d400d801e0034004c4c7001101d600591ba80cb000453d405780021c5a028c0010ec50026028800900aa0bdc04082cc8013002c00482d1059e0bfc02b886304a1015e1f3865900a220d408c80010012015c03a80a907ce1964028883507d23cfc01a80888013000403a80a907ce1964028883507d20f9400480651e7e3f3c7eb80351fce1664044830704c242fc1ad82af078e476c04185410f8e3a8a044c00107ce02a41f48fd71fce16647f2909b08f20222004c0090016003c1a5834105620434132824f02c20bea044c0090016003c0b0855704fa02c405a810d10b1020e083800900160dc404086e90bde0ac2040c32b065210fa03ac06507d219047d6406587ce1964028885080bb15d44958fe480a3002c085403f8002194a01dc0010e7100163208e97002a00143208e96800b00c476880050d8e208c7674005807e0e8400281d30002419c39e80311da2001401f88f1055a0cdc2c687430eb604fa002c03f00760bc400080050e72416c101821500a1001600280310d863b42028c001098e03241ed877f0e1e36da01dc0050076014400084c701921b0c3bf805d07d232546db405d80023aac70c87e51d7d014600083db098e032400282cd00761b0c42490b105a642fc01883e9055a069421081e503ce32d412a8eb51d56019445b84fd03a900fe00080a91d4900160028641002a3a62002c0051d6e00cc00086411d32131c06480051d6e0f6c013815d0eba01d486a90e71d4e00fc760807b1ace29dc6dc403f8002001475b83db00ea3a9c3208e99004e0574329909d1daa3ab476383e50b2646f404b400580ba00140d78e98800b00040288ec71d5a009c0ae86530f3a07a40028db9132a14141e94005804e001401f8ea6800b0004206800480bb017475380758c823a6401381c91da9017602e80270c823a6202eced500023b4c0288ec71d5a1b4c12084351d8203746dc405180ba131c028405d8062039a028c6411d3200c476a8ead00a2072475340518002190474c80c907d20144760877f0fca36e464a8e1a80a300041f4807b0d4e300201fced51d8e22041a9807700ae3b4c12080c11d8100ee0188ed0806f231401381908063190474b8027898e00d40644003838a3e0a000c0030c82000402886791f110006000802700060742013c0310002000c11a8026806300043208003098e020a013c4c70985000e04e802700ea00fc018821b006e131c320803b05e2031417b82ff03421724101800304aa0b4c40087b10456020402e8436810300fc1268341056217a435f8159216e0b1a01dc0d1059a0b8c16f8437125200ec03a8031006a131c3208001007e00dc15882670d7e326432a85cd04561abc356828f0f022954163403b80ea00c426380270c8200fc01b878922da095413882670342181c17881631252028c0d982df045600e683b8334806300c426386410192014c2424031898e009c01f8037007200c4064403980ea00e412a81a105e20b3416882df048e05a201cc075098e00d4056867500021e2401c80810112135430786090a3600ea044c63f0d7a13ac34986950cba1dc405b917a810301d42638035015a19d41ed803b8232411a01cc075006a00f401f80370072113c019866b17ca455c2a9855d08aa13e427d86ae807300fc01b8075098e19041158789043600d433a8027007a000401c86550826038401d867d0d5e0a04100880103d2402c0498d9080771954070803f043600d433a803d000200ec22d8af9012602ac2568eae8077) (ReplayFast.packedGroup 6 0x3d3c26380c90e4e01a406a80811b9d035608a84f71c6e3dfc21a861c80bf131c02f40d3853201cc077802b230e005a034c6eb00d1032e00a840a80d3002c26381fb11c601a400580151ff501a603480cb001603ec10a83eb013a37f2034c00b044a00d403440cb844a002c01a80690201030600a800a8093003c0024039801602ac2da803a801b01b4006402180720552005c64100421e1c01088b90016012413140218016234c06580210182453c03f80c90d3605ea065c021229e3ca40248fa901823ecc08f859310123eda060c0090042453c71540618012366a010c1db0092098c4048fb303b61b1401080491f523edc2c9815302323a5c0db8061023502f60048e3c80c3129414c87328043012401083a10c5a0464005c00b1f5900860308021024901861d0800b0381010e23e816880170fbc1ed80611f2201241128fb3008638fc7d4847d03023e8c360800b0a3a05cc28c400b8092002c7d4409788fa02d2030c09700c23e5a03ac0750831025e0248fa90b5e025a030c0cb0102018474b80c10d8602f2065c0611d2e01cc1b68dd681831c9c7db406180923ea42568149029e3ecc09c80c50d8611f47db8dd701820182062c0f307260eea060c1051c8501360078e448093013432086eb01be01247cf40bf87b62412026c64101be01ec1618fb70d9601344788353017d019e1f38066817f0f9c08c80679dd61ae409f8dbe809b131c2d0807b07ce0b0c7db86cb009a29c43788353108202c412a828105660ff486a81e70eea0b4c74b81a3001244fc326812100ce0ac2026c07b08ae013205ec2251f6502be27f80ea815b00240d6407d8c8201f2050c6c5025502761ed870e8133131c7ac408d8c7202aa025cf9f02320024775403d90763eca00cc1511d2d001e01e8809033a0d5c0048829132606640038001006a38b440e8f3d1e7e3d0c79c86c5001711f4060400783320d5c41486411326002447f82d310123ecc0038f291f2a3e0471e86c502ea180a003c00703320d5c32089931f6606747d4800b001223fc8b182d3101211f420f8e4100961d6c00c831e80971d5c3a880990d1e0e9415f82dc8033066432089931f6600240ce8fa9000e11f472086c5112a02b2003c19906ae20a4320800913263ecc404819d1f5223fc1698007009616343ab875b013a3eb2003c6411e523e0471e860304b6012c3fa87f10b1a1ee484e906b011e023423188f3033e03c425280bf0502066c74880070425002e0cc8357105219044c9800911fe0b4c404819d08f200640578fa91f6602847948f811c7a180c12d804b0fea16343dc808f033e002a050c641101206747d488ff05a60d5c025858d0eae002c3ad819f013a0c3c0508e40815f000401a881d1e7e3d0c0ad8f38814302747c3825b164602f204ec51f117a0c7a025c641013a2174858804b0142180c72080d51c790286320830f01aa3ca2025cf8701aa3e0200cc19d00120c5c1ab865708261a2c343867d0eae1d44193858d0b5611441bd80cb009623fc8b1832112820e94158819d0012032c1ab88290c8208ac16382810142006401340a1833a032c23c88091f520274432879f091603244798f8881331a5c34884f51a89002e1ab819b0016086204bce970a661d0428b85410b1a034203ad08d012d01ae12a86f0809323dc7d8804900d63e52024c8f700923ec2035c07b07ce01d47d9892b1f5e1b1c03540758d8601d47d4803f213a026472080091dde21cc6a48e96813300fc84e847d090603cc77787751d2d01d6361807b07ce01ae01f888302d501261f1801f10620ba47d98e970d86012439a8fa8809300fc84e887307423bba00cc00905d9005e35883ab0d5d00263208009002e051c0248fa9000200540508fc0802f005c1a981630c76452c149826504de0e9c89f82b0802f00243208019035201ac026801705a60b7c17182eb00923ea4000852102163cf47e08fd71fb60ac46f0851f030e086c60a4049892a082447c80d2802f06a40358017127e01d424a8209015e0124069407580d61904004804d1f52060c0008fc0809b00541038fa880130134004893f035201ac16685910a420c94158404d8012226c0c385e507aa0f1c49f858311fe01ac0268b9502fe01d422887450189013600482cd028224fa004c1a900d60b7c17185210562061c0048165009a01ac0d48197037e1002026c4570012013404c860b08a20f1c16f80c584fa1cbc08e40998bbe16fc0c59162809b002409380170286308a004c2e305be06a4035835f001214ac29082b1030e100484885b1032d00261af806b0132013400486b881330b7c0d4806b0bca167c290827c809b0b8c16f81a900d6005c309835f05d6005c04c804d0a7d0266320809906be06a403580170c8a14dc56284791f2e0d7c2c085770132190474b851d002e01fc18580c5108a435c07988c102da3e7a04cc457003206a40358017000202640b181450b2214840c182d305be0ac40c3847902760d7c28e810b04fa1c740648961231d04ee04c800108ae058c0a2818305d6005c0d4859100d6148416f82b1031a1c740138575030e11e409d81738b1a02d209dc18d02e6164403581a90a420b7c158811d021e005c460871d058a061c2258197037e04ec26a8b950cb21aba0c6c59100d606a429082df04ee0ac20c5c2c9027a18ea0c3c1a900d6)))) (q (q (ReplayFast.packedGroup 6 0x19046ec8fa91ba602a46e8824101423edc0be8fb28153190400f83e30232082a015c073004603140688fa91ba602a46e8802b0a9201c40bc40a99bb2028405440d180e604641078dc680e7008c320804d800a3eb2011c005018a131c00080730046378c79f80351fca03447e1869b009903460028fd707d600f2011c073000a008c70040ad823200240db4073818a01cc05680cd898e04643ba81b6815b00040568fd9000202e61f586c9007902b600084c7015a00d425f8f38815b00041448001098e02b40578fc0815b000426380ad1f7e02be34d8262815b0014000811900921a6c7e58885094a02743998161015a189c008892905d60a4455b4073898e031403980af00e2098a057c84f06c2000426381fb01723f240668f451fba00f401a80ae8173196426380fc80e7000426380c5017237a46ff807301861dec068865901f9034600a8def024603aa066cfa300023f4a062c005018a05c46f28e010eea0c62065c00b1f1103160008457017219040de40bf90221fd48a386030252024418a835d070e087a059c1e9213a0fdc28380e6809f00cc03b835310821bc489f8297086e013c0ca81ab034e052c09e86d1122604d2018c0051f2a046401840a5800a3e7c0fe8908807b027401b803d0012264c05281231ca1029601e8009006e164c05390d701ce393a04ec069006e00f4040c4c700123f147a08e4f1fd200d408f85931fd901a63208f8880bf0464024404d8c82012408c8005002a3e1a024c4c7036d00f626381b7023200de0028fe0806302f47744017a1aa005a016c2d90a4a1adc4124005844a0012010c04d1bb100161fd8031007a0004002864105b5005e30188bb02510016002804907de190400b803d006200047db80211c79001602f803d000200dc01686411f5204e42728004805b012401e80011f2e017c034802d000901a601e8001006e04e402c405f809200f400087790c823e5a010c5bd098e0082024c64100be012401e8001006e390c04088f91bad017e024803d000200c43208fb70b7a131c05f4049809200f400080598c823ea2024c03d000200dc01881090c823edc721808111d201246eb403d8c8201a41128017007a00c47f68fe90d860bc42638057042a02747a0403d80b201fc01b84c7002e0fa401e8f4101f604044b08237000a04e447c8fd8807b00c400b803c80b300c400b8059007b00f402f4059802e393c01e8feb00b2005c2638f4105a242fc0fd803106b60f141e38229013b005407d809d12c1016600b84c71e8200dc2158fd9044a04247f48fc5029a0404002869b1bc900f62ad8440806f00dc00083db002e3f4201bc64100b100c61f784c7006200dc00b80011e8100de22e8031814a00d4320883b1f6600f40188729002e0f6c05986c11f463e341b181571f52031401b40b3806a190401e8031021214bc7d4403d806a00c4320803d006a005c7c083e908923e6436080f5042a02741ff4031806202cc064801707d21cac0008e2c816700c4064864107d21cac71540318c8200d4052883b1f6600c46b18fa901663ed401a83e9029a3a5c3958e42816700d402cc3db1f4100c632080350aaa15441c4863f00623ea42db885a8063190401a85510712029441d8e4307d21cac2a080350c820f6c01880590a3216340688fa080b31264059865500b21af4349405984ee0162059c0350c8201a435e84990c823ecc02c8277021e176c059812d059e0cdc38586ad0502036c3608fb4818b3ea449e8fb681271d6c049873d014d027e06481331b95024612d809080d3005c7c4405f9fda1b1c7f540219e52000479c4017844a002c00a80690016131c22b83a1036e027c00280730042005c06a805f006a0fa4807872b0b32213c06984a50462150403a409f81aa01a409c806908ae0604010800b00be00d400a861e8043002c06a805f002e01a41f48021020204e4084800500e60894427872b1b4900861128021000a01cc08140218016035402f8017006a01a41f484ad018a052407f847d044a441427b80891ce1005e034805f01aa032c09c800500e602ac858803f213a002c263845701e206dc0808105006a0fa40c082e9019a1f24252802b00e61b3400580350f120a648b6825501de3564074834b03c6079c00b809f04f6085416984e905ee059c01040cb820a01a4005845700be1b3401a81810195041608286c10d8601a422b86cd0302042c081c0d500be002c24b81028217017c06a800b006a01a403680731cf6001423e80c4820b002c06a805f00d20fa40808139021200142ac872b1b4503c606a806901e204e42b3800481e3002c07880d500be125c03b86cd0207002c02f803500d2115c1f48181020503c603b805f0d9a002c01a83e9002a186420586b901aa017c034800b0202159c09c8dae81d729d4427872b1b4d035603484570302002c00a83db00be002c06a81011fea01a41ed81091bee022473040d587b6017c0058035044a10a2028c7c105a60bc40f3824b00a1017e26380c90f9a002c26380c90e4e0f6c02f806907d238bc06a91050b1e042400a8f4881ab0f6c263805f00d2115c1d081b701921c9c7b0859905321e2432a867f0d5e129405b86c311d9017e03484c708ae03248b6834b05321e24393805f0cfe06042e6405f80be131c06080c900e60fa4427822500d2115c1d081b7220a) (ReplayFast.packedGroup 6 0x1400580c3003e008401290351d960014256800b011239bc23e80e301e6016c1dd40258016030c00f8021098e0e840db8025005a00148548873095a166442f807520e2416c0dd402d800a007c00584c7074206dc01280c3125609a4256859900c601d2012c0050016030c07b892b02b900862638119074206da00fc0b121ce02ac858803f03d200740058089004a00440b0801f0042023410a88cf179610bc1e383cf07ea0364032402b81ba008a013d1af0515008e00280e51c01007605590b10016014443e4019801e008c00580c3003a006400184c7004e032401787c300560d4c378884105020a5405890e7040a0bc416586e30c9d00ae3b9801c804f0014011800b018600741d0859d0202002a00ec0050016007401a8023102a0402011c0190071007600c8003098e014c06440198032007400281ec803b007400c84350016086c01185cf010628d442688570ba61eb485890e7008e07840f182030ade0c4436783650059008e005801d003200ac21a802707e6174c01d87ef03c21b3c10d8087008e1ec43d68801109a1ea41018417071a0c3437d85650bf6008a015c4350016006400e802707e6086c83887af20b6105c3188047008a080c2a085650bf60564178802b0e0e1e9c289402b800a028c64e4027843610d4421884b03d241c43d7905b21aa00fc20b8047040607840f186cf0aca17ec18886fb06ca152c43782d8803b006421a800b003a2a5c10d810d07a61efc42185fb0f5e416c02387a9040615a4188838d0df6008e2a582f30b36222200ec005098e3db400cc4350032043400c84350a1a1c6200cc509086a1414032400f898e00140078027000600dc01183eb0032373421a801d12b63d0c362810c803b009c0018023001e00646e68435006e24ac06b8f44801f007401b80230032131c064800f01f238b479e847d017205a47a2892b1e85009e263801d006e0064064812f0ee5007600c801d1e81008e00c8023098e3ce2011c019098e00540f94019806e076c08c8641002e00d40118019036e00540158d33006202040138d2b1c963f6c0b4851f021a10bc0198de1119e085407d4033816243543d98641002e086c08380ed1582078421c838d05420d94042830d09ce309402040318c82005c01a8015004600647e2892905e20bac3208017002a00f408080571bc208540b08011119e04dc217851d0219008e002805c803306143208017002a008c00c402b80121222013c09d1f81008e24480270a3a141428f80230c82005c08082eb12521974377826105e21c540888de8804701e46f3813f0045009e08685ff0047037c001402185a6077409b81310406328c481401f8022079c13f81e28033109403c83e7002e1ae4067401783b6013400b8263002e3ea40268043001201340108003002e0064365806901621e7c7d4892d003e33dc67d803100b2024200fc0171f520084001804d0c360254120802b1c8900661f180171f520084001804d03b604640db801f004e45ac00c4017802e008402680330096008c037807f0006019c09f88f900c1012e08c804c8067005c3c2807f0061005e00b804d00471b140118fb2802f02c40658e430f3e005a010c0df009a3ea40258fb70d96164c0108fb30cba0c4c175892900d60a3c2e54021804201a47d4804b1f6e01b402685930d96147c019810d125e02da010c021081a01340ed801f023218b40048413022609e2036c005009a00840ed801b00d901a6005806880db3ea405e81b7067a0a1a035c33701263eda010c0cb009a037c7d480210d96010e0218fb680b3096c05580e101ea42c41c382a307b2180a025c04d0087076c22b8119000e06da01cc28f000500ae4958fb2804f1b143658fb313263eda011c00507ce006c4304003800619047d040038002001401380231f9e190400186cb005600e400a81231f7d00ae0158001000a190402540398046392432080011c7d009e0008027000a008c2638f3b1bbe3f3c0fd80030d960402015c00500463f3c08c80091df5009e0158039000200140118026807300ac26380231f9a3d5c01a81c9203100ae02c86410149009e1f38fcf02321be477d40238016005400280230132009c036802b000a009c01c800b0046026401a811705c202ea01cc0050046407c00280230016026401a90210d8e009c036802b807202246fa4023801600ac365802301360e841524023800a00ac36580270016131c0118043006a046440f811704be06da021c4c70e4e3d82011c00b03f6008c0af80268057009c26380ad07ce009c395802700da131c064803907ce073c01540278a4e009a015c1190d72370a013c0050016026401a9021004e010c002901300f60f9c0058099020221aa013c0051cbe009c01580050016026401a90210087062408b402b800a11f422b800b013200d481084c70906029c05a81b70f6e1634368819f00d6023a013c02707423c0a013c0051121008e364881f004e3e8a010c25b02dd004e320802b00e6008c009869b11a5004e06280231f5202a4015800f00e602bc009802100863e62009c0131f6602847cb40af9c7e3e44021c01300863eca054c02b018a01cc05780c5004619047d4800b00e602a47c68f351a3234540108f9908fa02cc05f40a98c82008c015800f018a3ea403986c90c823e5c0918e42805701cc01180c50056)) (q (ReplayFast.packedGroup 3 0x2c061800d0042004400c81ea8023008c010800f098e0044064801d00bd008e007807b0016131c1f380110192040400685888043001400fc00d1ffd006622b87eb00bd004e060800e8023003c0608011001e004c3e88005001e002c061800d12320404002800f001a131c0668f4c80270014063800e8023004c013800e801b003c00c8023098e003406480110026131c01380c88023131c65f80c8801b00ac011801f0006003408c8d6700ee0122006c00500060a3c014800d0016030c2638cbf004206dc02a801102c201f41e785e905d605dc8179047090639aa010c08b0005007e0158023081a007c0138012803f) (q (ReplayFast.packedGroup 2 0x164c00480971c55000e00280c9001601c432080011e520c3c1f3819d1e6e1b2c06f8003027e027a005c64100023b640028820800300040028011001e131c00580df0036004c206800d0232013c3114011800a004c00f400b801e002c00a800f0016030c006802100221b2c00c8ffd039e0f8200cc005001e) (ReplayFast.packedGroup 1 0x10c82005c001878f000a000c32083e30192001c187811904763b62003c0150007131c002864100020c3c794800b00063ea40038f370d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33320 : (runProg 6 (evenMask 217) (s33320,get4 s33320 0) p33320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33320 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7751,(R u65 Z19 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4971,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨(R u48 Z2409 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z261,Z3713,Z261,Z261⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z6114,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2774 118),Z7075,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z377,Z4560,Z377,Z377⟩,⟨(R u89 Z1399 89),Z5379,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2084,Z6417,Z2084,Z2084⟩,⟨(R Z3025 u51 51),Z7433,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 Z637 9),Z4858,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1560 96),Z5544,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R (R Z6632 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3254 119),Z7568,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7781,(R u65 Z71 65)⟩,⟨(R Z1015 u52 52),Z5020,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1808,(R (R Z5930 u52 52) u116 116),Z1808,Z1808⟩,⟨(R u48 Z2460 48),Z6936,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z286,Z3767,Z286,Z286⟩,⟨(R u32 Z1203 32),Z5263,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1970 118),(R (R Z6148 u52 52) u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2822 119),Z7109,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4744,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1440 96),Z5416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2153,Z6454,Z2153,Z2153⟩,⟨(R Z3100 u116 116),(R (R Z7478 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z692 u10 10),Z4905,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1603 96),Z5610,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z6724,Z2326,Z2326⟩,⟨Z3331,(R (R Z7599 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3632,Z7817,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5065,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1846,(R (R Z6005 u52 52) u116 116),Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z6964,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,⟨(R u96 Z1244 96),Z5309,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2013 119),Z6324,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2895 49),Z7149,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z546 75),Z4773,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u89 Z1497 89),Z5457,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨Z3125,(R (R Z7506 u52 52) u116 116),Z3125,Z3125⟩⟩,⟨⟨Z765,Z4927,Z765,Z765⟩,⟨(R u32 Z1642 32),Z5692,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,Z6783,Z2343,Z2343⟩,⟨Z3390,Z7644,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z190,Z3665,Z190,Z190⟩,⟨(R Z1119 u54 54),Z5108,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6064,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7003 u52 52) u116 116),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z345,Z3879,Z345,Z345⟩,⟨(R u89 Z1337 89),Z5339,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2044 48),Z6364,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2987,Z7404,Z2987,Z2987⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4804,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1522 32),Z5507,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,(R (R Z6578 u52 52) u116 116),Z2236,Z2236⟩,⟨(R Z3182 u54 54),Z7538,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4946,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5760,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z6821,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3456,(R (R Z7667 u52 52) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R (R Z7757 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z968,Z4982,Z968,Z968⟩,⟨Z1762,Z5849,Z1762,Z1762⟩,⟨(R u112 Z2429 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3724,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z5208,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1954,Z6124,Z1954,Z1954⟩,⟨(R u118 Z2778 118),Z7081,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z382,Z4728,Z382,Z382⟩,⟨(R u75 Z1406 75),Z5384,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u9 Z2093 9),Z6422,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3044,Z7452,Z3044,Z3044⟩⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5567,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7572 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,Z7794,(R u65 Z118 65)⟩,⟨(R Z1037 u116 116),Z5029,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨(R u48 Z2465 48),Z6945,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5276,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1984,Z6294,Z1984,Z1984⟩,⟨(R u119 Z2833 119),Z7129,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z502 74),Z4751,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1450 96),Z5422,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2164,Z6462,Z2164,Z2164⟩,⟨Z3105,Z7491,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z702 74),Z4910,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1607 96),Z5620,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,Z6730,Z2330,Z2330⟩,⟨Z3339,(R (R Z7606 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z172,Z3639,Z7830,Z172⟩,⟨Z1082,Z5078,Z1082,Z1082⟩,⟨Z1859,Z6022,Z1859,Z1859⟩,⟨(R u112 Z2483 112),Z6973,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u89 Z1281 89),Z5317,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2017 119),Z6338,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u49 Z2907 49),Z7156,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 Z556 75),Z4777,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1502,Z5472,Z1502,Z1502⟩,⟨(R Z2211 u11 11),Z6544,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3135,Z7522,Z3135,Z3135⟩⟩,⟨⟨Z777,Z4932,Z777,Z777⟩,⟨(R u96 Z1646 96),Z5706,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2347,Z6792,Z2347,Z2347⟩,⟨Z3397,Z7650,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,Z5142,Z1126,Z1126⟩,⟨Z1899,Z6075,Z1899,Z1899⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7010 u52 52) u116 116),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨(R u89 Z1342 89),Z5345,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2050 48),(R (R Z6377 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u121 121),Z7413,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 Z600 75),Z4812,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z5513,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6598,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3193 118),Z7544,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z920,Z4955,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5773,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6827,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,(R (R Z7675 u52 52) u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3524,Z7768,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z986 u81 81),Z4992,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5862,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6882,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z275,Z3758,Z275,Z275⟩,⟨(R u119 Z1184 119),Z5225,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u118 Z1958 118),Z6137,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7097,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z401,Z4735,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5391,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2104 u33 33),(R (R Z6426 u52 52) u116 116),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3049 u121 121),Z7460,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z659,Z4877,Z659,Z659⟩,⟨(R u32 Z1579 32),Z5585,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,(R (R Z6672 u52 52) u116 116),Z2311,Z2311⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7588,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3613,Z7800,(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1041 u116 116),Z5041,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨(R u48 Z2471 48),Z6952,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R u32 Z1221 32),Z5289,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,Z6304,Z1995,Z1995⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7137,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4758,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5430,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,Z6468,Z2170,Z2170⟩,⟨Z3112,(R (R Z7495 u52 52) u116 116),Z3112,Z3112⟩⟩,⟨⟨(R u74 Z714 74),Z4915,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5631,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,Z6739,Z2334,Z2334⟩,⟨Z3357,Z7617,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3645,(R (R Z7841 u52 52) u116 116),Z179⟩,⟨(R (R Z1093 u81 81) u117 117),Z5088,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1868 u116 116),Z6042,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2499 49),Z6981,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5321,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2022 119),Z6346,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2958,(R (R Z7162 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4784,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1508,Z5480,Z1508,Z1508⟩,⟨(R u75 Z2219 75),(R (R Z6548 u52 52) u116 116),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7528,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4937,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5737,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6808,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R (R Z7654 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1130 118),Z5156,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1918 u117 117),(R (R Z6080 u52 52) u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2616 113),(R (R Z7024 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4052,Z353,Z353⟩,⟨Z1360,Z5356,Z1360,Z1360⟩,⟨(R u112 Z2065 112),Z6399,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u121 121),(R (R Z7417 u52 52) u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z621,Z4820,Z621,Z621⟩,⟨(R u96 Z1546 96),Z5526,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),(R (R Z6606 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,Z7550,Z3207,Z3207⟩⟩,⟨⟨(R Z930 u81 81),Z4959,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5788,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨Z3491,Z7687,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3531,Z7775,(R u65 Z67 65)⟩,⟨Z991,Z5001,Z991,Z991⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨(R u119 Z1190 119),Z5248,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u118 Z1966 118),Z6141,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2818 119),Z7104,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4740,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1426 32),Z5398,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6443,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3056,Z7472,Z3056,Z3056⟩⟩,⟨⟨(R Z667 u73 73),Z4900,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5600,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,Z6716,Z2315,Z2315⟩,⟨Z3320,Z7595,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3617,(R (R Z7806 u52 52) u116 116),Z158⟩,⟨(R (R Z1063 u5 5) u17 17),Z5056,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1833,Z5991,Z1833,Z1833⟩,⟨(R u112 Z2475 112),Z6958,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5303,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z6316,Z2004,Z2004⟩,⟨(R (R Z2865 u52 52) u55 55),Z7143,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4768,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1480,Z5436,Z1480,Z1480⟩,⟨(R u74 Z2178 74),Z6484,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3118,Z7502,Z3118,Z3118⟩⟩,⟨⟨Z748,Z4922,Z748,Z748⟩,⟨(R u32 Z1637 32),Z5649,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3378,Z7630,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z1100,Z5101,Z1100,Z1100⟩,⟨Z1873,Z6054,Z1873,Z1873⟩,⟨(R u113 Z2513 113),Z6999,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨(R (R Z1330 u10 10) u25 25),Z5331,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2035 48),Z6354,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2971 u50 50),Z7398,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z565,Z4791,Z565,Z565⟩,⟨Z1512,Z5489,Z1512,Z1512⟩,⟨(R u75 Z2230 75),Z6572,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7532,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4942,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5749,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6816,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,(R (R Z7661 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1138,Z5185,Z1138,Z1138⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨(R u49 Z2700 49),Z7035,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z359,Z4080,Z359,Z359⟩,⟨(R u89 Z1390 89),Z5373,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2073 112),Z6410,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z7424,Z3009,Z3009⟩⟩,⟨⟨Z628,Z4839,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5540,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6624,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3236 u55 55),(R (R Z7556 u52 52) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z934 u81 81),Z4967,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,Z5834,Z1749,Z1749⟩,⟨(R u48 Z2405 48),Z6853,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3498,Z7740,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7752,(R u65 Z20 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4972,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1759,Z5842,Z1759,Z1759⟩,⟨(R u48 Z2410 48),Z6866,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨Z1159,Z5193,Z1159,Z1159⟩,⟨(R Z1950 u54 54),Z6118,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2775 118),(R (R Z7076 u52 52) u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z378,Z4576,Z378,Z378⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5381,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2086,Z6418,Z2086,Z2086⟩,⟨Z3031,Z7444,Z3031,Z3031⟩⟩,⟨⟨Z646,Z4859,Z646,Z646⟩,⟨(R u96 Z1561 96),Z5550,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6648,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,Z7569,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R Z7784 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1018,Z5021,Z1018,Z1018⟩,⟨Z1810,Z5942,Z1810,Z1810⟩,⟨(R u48 Z2461 48),Z6939,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z287,Z3769,Z287,Z287⟩,⟨(R u32 Z1206 32),Z5267,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,Z6160,Z1972,Z1972⟩,⟨(R u119 Z2823 119),Z7111,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 Z499 74),Z4745,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1444 96),Z5417,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2158 u10 10),Z6456,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3101,Z7487,Z3101,Z3101⟩⟩,⟨⟨(R Z694 u10 10),Z4906,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5616,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R (R Z6725 u52 52) u116 116),Z2327,Z2327⟩,⟨Z3333,Z7603,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3633,(R (R Z7820 u52 52) u116 116),(R (R Z163 u2 2) u3 3)⟩,⟨Z1070,Z5068,Z1070,Z1070⟩,⟨Z1848,(R (R Z6006 u52 52) u116 116),Z1848,Z1848⟩,⟨(R u112 Z2480 112),(R (R Z6965 u52 52) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3855,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5311,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,(R (R Z6325 u52 52) u116 116),Z2014,Z2014⟩,⟨(R u49 Z2898 49),Z7151,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 Z547 75),Z4774,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u89 Z1498 89),Z5464,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,⟨Z3130,Z7509,Z3130,Z3130⟩⟩,⟨⟨(R u75 Z767 75),Z4928,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1643 96),Z5697,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,Z6784,Z2344,Z2344⟩,⟨Z3392,Z7645,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z191,Z3668,Z191,Z191⟩,⟨(R Z1121 u54 54),Z5109,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6066,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2556 113),Z7006,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5342,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2045 48),Z6366,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R (R Z7405 u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4805,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R (R Z6580 u52 52) u116 116),Z2242,Z2242⟩,⟨(R Z3184 u54 54),Z7539,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4951,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5767,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),Z6822,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3458,Z7670,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7758 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z971,Z4983,Z971,Z971⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨(R u112 Z2430 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3733,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1177,Z5211,Z1177,Z1177⟩,⟨Z1955,Z6130,Z1955,Z1955⟩,⟨(R u118 Z2779 118),Z7088,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z385,Z4732,Z385,Z385⟩,⟨Z1413,Z5385,Z1413,Z1413⟩,⟨(R u9 Z2096 9),Z6423,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3046 u121 121),Z7454,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z653,Z4867,Z653,Z653⟩,⟨(R u32 Z1576 32),Z5571,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2292,(R (R Z6664 u52 52) u116 116),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7575,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3589,Z7795,(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1038 u116 116),Z5030,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨(R u48 Z2466 48),Z6946,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5277,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1988,Z6298,Z1988,Z1988⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7131 u52 52) u116 116),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4752,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1451 96),Z5423,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2166 74),Z6463,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3107,Z7492,Z3107,Z3107⟩⟩,⟨⟨(R u74 Z703 74),Z4911,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1608 96),Z5624,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2331,Z6733,Z2331,Z2331⟩,⟨Z3341,Z7611,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z173,Z3641,Z7831,Z173⟩,⟨(R Z1089 u81 81),Z5079,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1865 u116 116),Z6024,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2484 112),Z6974,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3862,Z329,Z329⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5318,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2018,Z6340,Z2018,Z2018⟩,⟨(R u49 Z2910 49),Z7157,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u75 Z557 75),Z4778,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1503 89),Z5473,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2212 u11 11),(R (R Z6545 u52 52) u116 116),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3141,Z7523,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4933,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5707,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z6793,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,Z7651,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3677,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z5143,Z1127,Z1127⟩,⟨Z1901,Z6076,Z1901,Z1901⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7016 u52 52) u116 116),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z350,Z3886,Z350,Z350⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5346,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2058 112),(R (R Z6378 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u121 121),Z7414,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4815,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1533 32),Z5514,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6600,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3201 118),Z7545,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z926,Z4956,Z926,Z926⟩,⟨Z1712,Z5778,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6840,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3467,(R (R Z7676 u52 52) u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3525,Z7769,(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z4993,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5865,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),Z6883,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R u119 Z1187 119),Z5229,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1959,Z6138,Z1959,Z1959⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7098,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z403,Z4736,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5394,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2110,(R (R Z6428 u52 52) u116 116),Z2110,Z2110⟩,⟨(R Z3051 u121 121),(R (R Z7462 u52 52) u116 116),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z660,Z4880,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5586,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,Z6704,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7589,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3614,Z7801,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1042,Z5046,Z1042,Z1042⟩,⟨Z1820,Z5982,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R (R Z6953 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨(R u96 Z1229 96),Z5291,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1998 u55 55),Z6310,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7138,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4760,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5433,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2171 74),(R (R Z6469 u52 52) u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3113,Z7498,Z3113,Z3113⟩⟩,⟨⟨Z721,Z4916,Z721,Z721⟩,⟨(R u32 Z1630 32),Z5633,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2335,Z6740,Z2335,Z2335⟩,⟨Z3359,(R (R Z7620 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z180,Z3647,(R (R Z7842 u52 52) u116 116),Z180⟩,⟨(R (R Z1094 u81 81) u117 117),Z5092,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1869 u116 116),Z6046,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6993,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3869,Z333,Z333⟩,⟨Z1307,Z5322,Z1307,Z1307⟩,⟨(R u119 Z2023 119),Z6348,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2959,Z7170,Z2959,Z2959⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4785,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1509 89),Z5481,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u75 Z2224 75),Z6561,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3154 u121 121),Z7529,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4938,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5744,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z6809,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,Z7658,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3697,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1131 118),Z5160,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1920 u117 117),Z6092,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u113 Z2617 113),(R (R Z7025 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨(R (R Z1383 u11 11) u25 25),Z5362,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2067 112),Z6402,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7420,Z2999,Z2999⟩⟩,⟨⟨Z622,Z4824,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5529,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),(R (R Z6608 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z7551,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u81 81),Z4960,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5815,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6848,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3493,Z7734,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3533,(R (R Z7776 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z992,Z5012,Z992,Z992⟩,⟨Z1796,Z5871,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6898,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨(R u119 Z1193 119),Z5253,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u118 Z1967 118),Z6142,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2819 119),Z7105,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z4741,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u32 Z1430 32),Z5402,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6444,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3075,Z7473,Z3075,Z3075⟩⟩,⟨⟨(R Z669 u73 73),Z4902,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z5601,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2317,Z6718,Z2317,Z2317⟩,⟨Z3322,Z7596,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3618,(R (R Z7807 u52 52) u116 116),Z159⟩,⟨(R Z1064 u17 17),Z5058,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1840,Z5994,Z1840,Z1840⟩,⟨(R u112 Z2476 112),Z6959,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3847,Z308,Z308⟩,⟨(R u96 Z1238 96),Z5304,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2006 119),Z6318,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7144,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u75 Z543 75),Z4769,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1482,Z5442,Z1482,Z1482⟩,⟨(R u74 Z2180 74),Z6486,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3119,Z7503,Z3119,Z3119⟩⟩,⟨⟨(R Z749 u11 11),Z4923,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1638 32),Z5651,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,Z6746,Z2340,Z2340⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3658,Z187,Z187⟩,⟨Z1101,Z5104,Z1101,Z1101⟩,⟨Z1874,Z6061,Z1874,Z1874⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7000,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R Z1333 u10 10),Z5332,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z6361,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z7399,Z2984,Z2984⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4794,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1516,Z5493,Z1516,Z1516⟩,⟨(R u75 Z2231 75),Z6574,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3158,(R (R Z7533 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4943,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5751,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z6817,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,Z7664,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1140 118),Z5186,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1929,Z6110,Z1929,Z1929⟩,⟨(R u118 Z2771 118),Z7036,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z360,Z4216,Z360,Z360⟩,⟨(R u75 Z1394 75),Z5374,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2074 112),Z6411,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3015,Z7425,Z3015,Z3015⟩⟩,⟨⟨(R u9 Z630 9),Z4848,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1557 96),Z5541,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6625,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3248 119),Z7564,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z936,Z4968,Z936,Z936⟩,⟨Z1750,Z5836,Z1750,Z1750⟩,⟨(R u48 Z2406 48),Z6856,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3500,(R (R Z7742 u52 52) u116 116),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7753,(R u65 Z23 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4978,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1760,Z5845,Z1760,Z1760⟩,⟨(R u48 Z2411 48),Z6867,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1160,Z5198,Z1160,Z1160⟩,⟨Z1951,Z6120,Z1951,Z1951⟩,⟨(R u118 Z2776 118),Z7079,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z379,Z4588,Z379,Z379⟩,⟨(R u89 Z1401 89),Z5382,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u9 Z2087 9),Z6420,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3032,Z7446,Z3032,Z3032⟩⟩,⟨⟨Z647,Z4860,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5552,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z6651,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,Z7570,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3569,(R (R Z7785 u52 52) u116 116),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1027,Z5023,Z1027,Z1027⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨(R u48 Z2462 48),(R (R Z6940 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z288,Z3771,Z288,Z288⟩,⟨(R u32 Z1209 32),Z5269,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u119 Z2830 119),(R (R Z7112 u52 52) u116 116),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u74 Z500 74),Z4746,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1445 96),Z5418,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2159 u10 10),Z6458,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3103 u116 116),Z7488,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z695,Z4907,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5617,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z6728,Z2328,Z2328⟩,⟨Z3335,Z7604,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3635,(R (R Z7821 u52 52) u116 116),(R (R Z164 u2 2) u3 3)⟩,⟨Z1071,Z5072,Z1071,Z1071⟩,⟨Z1851,(R (R Z6008 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6969,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3859,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5312,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2015 119),(R (R Z6326 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u49 Z2901 49),(R (R Z7152 u52 52) u116 116),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z548 75),Z4775,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1499 89),Z5465,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,⟨Z3131,Z7510,Z3131,Z3131⟩⟩,⟨⟨(R u75 Z768 75),Z4929,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1644 96),Z5701,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,Z6786,Z2345,Z2345⟩,⟨Z3394,(R (R Z7646 u52 52) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z192,Z3670,Z192,Z192⟩,⟨Z1124,Z5137,Z1124,Z1124⟩,⟨(R (R Z1896 u5 5) u33 33),Z6070,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z7008,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨(R u89 Z1340 89),Z5343,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2047 48),Z6370,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2990,Z7410,Z2990,Z2990⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4806,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1530 32),Z5511,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z6592,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3189 118),(R (R Z7540 u52 52) u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4952,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5768,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z6823 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,Z7671,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3519,Z7766,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z972,Z4984,Z972,Z972⟩,⟨Z1765,Z5859,Z1765,Z1765⟩,⟨(R u112 Z2431 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3741,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1178 119),Z5213,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u118 Z1956 118),Z6134,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2780 118),(R (R Z7089 u52 52) u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z391,Z4733,Z391,Z391⟩,⟨(R u32 Z1414 32),Z5389,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2099 9),Z6424,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3047 u121 121),(R (R Z7455 u52 52) u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5574,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,(R (R Z6668 u52 52) u116 116),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7576,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7796,(R u65 Z126 65)⟩,⟨(R Z1039 u116 116),Z5035,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1817,Z5972,Z1817,Z1817⟩,⟨(R u48 Z2467 48),Z6947,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨(R u32 Z1218 32),Z5280,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z6300,Z1990,Z1990⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7134,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z504 74),Z4754,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z5424,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,Z6464,Z2167,Z2167⟩,⟨Z3108,Z7493,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z704 74),Z4912,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1627 32),Z5625,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2332,Z6736,Z2332,Z2332⟩,⟨Z3351,(R (R Z7612 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z174,Z3642,Z7832,Z174⟩,⟨(R (R Z1090 u81 81) u117 117),Z5080,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1866,Z6026,Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z6975,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z330,Z3863,Z330,Z330⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5319,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2019 119),Z6342,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2946,(R (R Z7160 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z558 75),Z4779,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 Z1504 89),Z5474,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2217,(R (R Z6546 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3147,Z7524,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4935,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5720,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6794,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3403,Z7652,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1128 118),Z5147,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1906,(R (R Z6077 u52 52) u116 116),Z1906,Z1906⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7020,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z351,Z3976,Z351,Z351⟩,⟨(R u74 Z1347 74),Z5353,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),(R (R Z6380 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2995 u121 121),Z7415,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z618,Z4816,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5520,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6602,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3202 118),(R (R Z7546 u52 52) u116 116),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z927,Z4957,Z927,Z927⟩,⟨Z1723,Z5785,Z1723,Z1723⟩,⟨(R u112 Z2389 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,(R (R Z7677 u52 52) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3528,(R (R Z7770 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z989,Z4994,Z989,Z989⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5867,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6893,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1188,Z5230,Z1188,Z1188⟩,⟨(R u118 Z1960 118),Z6139,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7100,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z404,Z4737,Z404,Z404⟩,⟨(R u32 Z1424 32),Z5396,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2130 u121 121),Z6441,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3052,(R (R Z7468 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z665 u73 73),Z4882,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z5597,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z6708,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7590,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7802,(R u65 Z130 65)⟩,⟨Z1044,Z5053,Z1044,Z1044⟩,⟨Z1822,Z5989,Z1822,Z1822⟩,⟨(R u112 Z2473 112),Z6956,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R u96 Z1232 96),Z5293,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2001 u55 55),Z6312,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R Z7139 u52 52) u116 116),(R (R (R Z2861 u52 52) u54 54) u55 55),(R (R (R Z2861 u52 52) u54 54) u55 55)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4762,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1463,Z5434,Z1463,Z1463⟩,⟨(R u74 Z2172 74),(R (R Z6470 u52 52) u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3114,Z7499,Z3114,Z3114⟩⟩,⟨⟨Z724,Z4917,Z724,Z724⟩,⟨(R u32 Z1634 32),Z5637,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2337,Z6741,Z2337,Z2337⟩,⟨Z3372,(R (R Z7621 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3649,Z7852,Z184⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨(R Z1870 u116 116),Z6048,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2506 113),Z6994,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3870,Z334,Z334⟩,⟨Z1322,Z5328,Z1322,Z1322⟩,⟨Z2025,Z6349,Z2025,Z2025⟩,⟨Z2962,Z7171,Z2962,Z2962⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4789,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 Z1510 89),Z5483,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u75 Z2228 75),Z6568,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3155 u117 117),Z7530,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4939,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5745,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z6811,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3436,Z7659,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z5183,Z1133,Z1133⟩,⟨(R Z1922 u117 117),Z6094,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u49 Z2698 49),(R (R Z7026 u52 52) u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z356,Z4064,Z356,Z356⟩,⟨(R u89 Z1388 89),Z5363,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2070 112),Z6404,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z7421,Z3005,Z3005⟩⟩,⟨⟨(R u9 Z624 9),Z4825,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1548 96),Z5535,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6620,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R (R Z7554 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z932 u81 81),Z4965,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5816,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6849,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3495,(R (R Z7735 u52 52) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3536,Z7779,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1010,Z5013,Z1010,Z1010⟩,⟨Z1798,Z5872,Z1798,Z1798⟩,⟨(R u48 Z2457 48),Z6900,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨(R u119 Z1194 119),Z5260,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1968,Z6143,Z1968,Z1968⟩,⟨(R u119 Z2820 119),Z7106,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 Z496 74),Z4742,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1431 32),Z5407,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨(R Z3078 u52 52),(R (R Z7476 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z670 u73 73),Z4903,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z5608,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,Z6721,Z2318,Z2318⟩,⟨Z3326,Z7597,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3619,Z7815,Z160⟩,⟨(R (R Z1065 u5 5) u17 17),Z5062,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1843 u52 52),Z5998,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2477 112),Z6961,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3848,Z309,Z309⟩,⟨(R u96 Z1241 96),Z5305,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z6320,Z2007,Z2007⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7145,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u75 Z544 75),Z4770,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1486,Z5455,Z1486,Z1486⟩,⟨(R u74 Z2182 74),Z6488,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3120,Z7504,Z3120,Z3120⟩⟩,⟨⟨(R u75 Z761 75),Z4924,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1639 32),Z5652,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2341,Z6747,Z2341,Z2341⟩,⟨Z3385,Z7632,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z1112,Z5106,Z1112,Z1112⟩,⟨Z1879,Z6062,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7001,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z342,Z3876,Z342,Z342⟩,⟨(R u89 Z1335 89),Z5333,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2039 48),Z6362,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z7402,Z2985,Z2985⟩⟩,⟨⟨(R Z590 u11 11),Z4799,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1520 32),Z5498,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2233 75),Z6576,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3179 u54 54),Z7536,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z894,Z4944,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5752,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z6819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,Z7665,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u118 Z1141 118),Z5189,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u118 Z2772 118),Z7070,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z372,Z4276,Z372,Z372⟩,⟨(R u75 Z1396 75),Z5375,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2076 112),Z6414,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z7427,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z631 9),Z4853,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1558 96),Z5542,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6628,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3251 119),Z7565,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z941,Z4969,Z941,Z941⟩,⟨Z1755,Z5837,Z1755,Z1755⟩,⟨(R u48 Z2407 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3501,Z7747,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R Z7756 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z967,Z4981,Z967,Z967⟩,⟨Z1761,Z5846,Z1761,Z1761⟩,⟨(R u112 Z2428 112),Z6868,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z267,Z3722,Z267,Z267⟩,⟨Z1165,Z5203,Z1165,Z1165⟩,⟨(R u118 Z1953 118),Z6122,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2777 118),Z7080,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z380,Z4720,Z380,Z380⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5383,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u9 Z2090 9),Z6421,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3035,(R (R Z7447 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z648,Z4861,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5559,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),Z6652,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7571,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R (R Z7786 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1036,Z5028,Z1036,Z1036⟩,⟨Z1813,Z5956,Z1813,Z1813⟩,⟨(R u48 Z2464 48),Z6943,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨(R u32 Z1212 32),Z5271,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1978,Z6293,Z1978,Z1978⟩,⟨(R u119 Z2832 119),Z7115,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4749,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5421,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2162 u10 10),Z6460,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3104 u116 116),Z7489,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z697 u10 10),Z4908,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5618,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,Z6729,Z2329,Z2329⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3637,(R (R Z7822 u52 52) u116 116),(R (R Z165 u2 2) u3 3)⟩,⟨Z1076,Z5073,Z1076,Z1076⟩,⟨Z1857,Z6020,Z1857,Z1857⟩,⟨(R u112 Z2482 112),Z6972,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3860,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1250,Z5313,Z1250,Z1250⟩,⟨Z2016,(R (R Z6328 u52 52) u116 116),Z2016,Z2016⟩,⟨(R u49 Z2904 49),Z7155,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u75 Z555 75),Z4776,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1500,Z5466,Z1500,Z1500⟩,⟨Z2206,Z6538,Z2206,Z2206⟩,⟨Z3134,Z7511,Z3134,Z3134⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨(R u96 Z1645 96),Z5704,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2346,(R (R Z6787 u52 52) u116 116),Z2346,Z2346⟩,⟨Z3395,Z7649,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z193,Z3672,Z193,Z193⟩,⟨(R u118 Z1125 118),Z5140,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6074,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z7009,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5344,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2048 48),Z6374,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,Z7411,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z599 75),Z4807,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1531 32),Z5512,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6596,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3192 118),Z7543,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4953,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5769,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z6826,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3462,Z7672,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3521,Z7767,(R u65 Z62 65)⟩,⟨(R Z983 u81 81),Z4990,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z5861,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z6881,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3756,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1180,Z5217,Z1180,Z1180⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7095,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z395,Z4734,Z395,Z395⟩,⟨(R u32 Z1418 32),Z5390,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2102 9),(R (R Z6425 u52 52) u116 116),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3048 u121 121),Z7458,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z658,Z4870,Z658,Z658⟩,⟨(R u32 Z1578 32),Z5576,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2307,(R (R Z6670 u52 52) u116 116),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7577,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R Z7797 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R Z1040 u116 116),Z5036,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z6950,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R u32 Z1219 32),Z5287,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1992,Z6302,Z1992,Z1992⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7136,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z505 74),Z4757,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1456 96),Z5425,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2169 74),Z6466,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3109,Z7494,Z3109,Z3109⟩⟩,⟨⟨Z705,Z4913,Z705,Z705⟩,⟨(R u32 Z1628 32),Z5627,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,Z6738,Z2333,Z2333⟩,⟨Z3352,Z7616,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z178,Z3644,(R (R Z7840 u52 52) u116 116),Z178⟩,⟨(R (R Z1091 u81 81) u117 117),Z5083,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1867 u116 116),Z6030,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2487 112),(R (R Z6976 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5320,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2020 119),Z6344,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2956,(R (R Z7161 u52 52) u116 116),Z2956,Z2956⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4782,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z5476,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2218,(R (R Z6547 u52 52) u116 116),Z2218,Z2218⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7525 u52 52) u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4936,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5733,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),(R (R Z6800 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,Z7653,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5148,Z1129,Z1129⟩,⟨Z1912,(R (R Z6078 u52 52) u116 116),Z1912,Z1912⟩,⟨(R u113 Z2615 113),Z7021,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z352,Z4012,Z352,Z352⟩,⟨(R u74 Z1350 74),Z5354,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2064 112),Z6397,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u121 121),Z7416,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4817,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1535 32),Z5522,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6604,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3204 118),Z7549,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z929,Z4958,Z929,Z929⟩,⟨(R (R Z1733 u33 33) u50 50),Z5787,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z6846,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,Z7686,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3530,Z7773,(R u74 (R u65 Z66 65) 74)⟩,⟨Z990,Z4995,Z990,Z990⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6894,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨(R u119 Z1189 119),Z5242,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u118 Z1962 118),Z6140,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7101 u52 52) u116 116),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z405,Z4738,Z405,Z405⟩,⟨(R u32 Z1425 32),Z5397,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6442,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3055,Z7471,Z3055,Z3055⟩⟩,⟨⟨(R Z666 u73 73),Z4893,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z5599,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,Z6712,Z2314,Z2314⟩,⟨Z3318,(R (R Z7591 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7805 u52 52) u116 116),Z141⟩,⟨Z1057,Z5055,Z1057,Z1057⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u112 Z2474 112),Z6957,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z299,Z3831,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5298,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u55 55),Z6314,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7142,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4767,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1466,Z5435,Z1466,Z1466⟩,⟨(R u74 Z2177 74),(R (R Z6472 u52 52) u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3115,Z7500,Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z4921,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1636 32),Z5642,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R (R Z6742 u52 52) u116 116),Z2338,Z2338⟩,⟨Z3375,(R (R Z7622 u52 52) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z185,Z3651,Z185,Z185⟩,⟨Z1096,Z5095,Z1096,Z1096⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u113 Z2509 113),(R (R Z6995 u52 52) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z336,Z3873,Z336,Z336⟩,⟨Z1325,Z5330,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z6350,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4790,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1511 89),Z5487,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2229,Z6569,Z2229,Z2229⟩,⟨(R (R Z3156 u117 117) u121 121),Z7531,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4940,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5746,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,Z7660,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3701,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1137 118),Z5184,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1923 u117 117),Z6098,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u49 Z2699 49),Z7034,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z357,Z4068,Z357,Z357⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5368,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2071 112),Z6409,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z7422,Z3006,Z3006⟩⟩,⟨⟨(R u9 Z625 9),Z4828,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1549 96),Z5536,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6622,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3235 u55 55),(R (R Z7555 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z933 u81 81),Z4966,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5822,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6850 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3496,Z7739,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3540,Z7780,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1014 u52 52),Z5014,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1799,Z5879,Z1799,Z1799⟩,⟨(R u48 Z2458 48),Z6934,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨Z1195,Z5262,Z1195,Z1195⟩,⟨(R u118 Z1969 118),(R (R Z6146 u52 52) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2821 119),Z7108,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4743,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1432 32),Z5414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2144,Z6448,Z2144,Z2144⟩,⟨(R Z3099 u116 116),(R (R Z7477 u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5609,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z6723,Z2319,Z2319⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z7816,Z161⟩,⟨(R (R Z1067 u5 5) u17 17),Z5064,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1845,Z6002,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z6962,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3852,Z310,Z310⟩,⟨(R u96 Z1242 96),Z5306,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z6322,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R Z7146 u52 52) u116 116),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u75 Z545 75),Z4771,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1489 u25 25),Z5456,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2183,Z6492,Z2183,Z2183⟩,⟨Z3121,Z7505,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z763 75),Z4926,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1640 32),Z5671,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2342,Z6780,Z2342,Z2342⟩,⟨Z3388,Z7643,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,⟨(R Z1117 u54 54),Z5107,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1885,Z6063,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7002,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5334,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2041 48),Z6363,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2986,Z7403,Z2986,Z2986⟩⟩,⟨⟨(R Z591 u10 10),Z4803,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1521 32),Z5505,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2235 75),(R (R Z6577 u52 52) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3181,Z7537,Z3181,Z3181⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4945,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1657 96),Z5754,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z6820,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3455,Z7666,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1142,Z5191,Z1142,Z1142⟩,⟨Z1942,Z6113,Z1942,Z1942⟩,⟨(R u118 Z2773 118),Z7073,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z374,Z4512,Z374,Z374⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5377,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R Z3023 u51 51),(R (R Z7428 u52 52) u116 116),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z634,Z4856,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5543,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R (R Z6630 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3252 119),Z7566,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4970,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1756,Z5839,Z1756,Z1756⟩,⟨(R u48 Z2408 48),Z6861,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,(R (R Z7748 u52 52) u116 116),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33320 ok33320)

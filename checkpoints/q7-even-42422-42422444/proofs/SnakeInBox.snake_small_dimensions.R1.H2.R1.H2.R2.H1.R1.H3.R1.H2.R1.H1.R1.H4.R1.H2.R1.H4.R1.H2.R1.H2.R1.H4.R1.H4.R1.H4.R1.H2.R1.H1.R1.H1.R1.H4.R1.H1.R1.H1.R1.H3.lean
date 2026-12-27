import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s42246 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 3490079) (lf 9076870023447705403414) (lf 122889)) (node (lf 12483657899) (lf 6862900449926877265948) (lf 12483657899) (lf 12483657899)) (node (lf 2105505) (lf 8855364999165921312826) (lf 2105505) (lf 2105505)) (node (lf 1621361844068098088) (lf 5534689829625983565832) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 26939175854089) (lf 3293523) (lf 7748434242956652068902) (lf 26939175854089)) (node (lf 3288719401) (lf 8043708243428550230044) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 9372026973210245202010) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 747674506507796492) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 3416479) (lf 8781596032871411892274) (lf 1253401)) (node (lf 30239992635415) (lf 7896161313535881281566) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 765700457271476244) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319065) (lf 9372080975723843518480) (lf 1319065) (lf 1319065)) (node (lf 4094124085) (lf 9372062976718496792620) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 1157562554597195818) (lf 14832804045) (lf 14832804045)) (node (lf 140204578693311) (lf 9003074038853966594068) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 882803388063301658) (lf 40134926016521)) (node (lf 103915460059277) (lf 7895963154052764991516) (lf 103915460059277) (lf 103915460059277)) (node (lf 12101532535098593320968) (lf 9372080998813587701818) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315742763) (lf 1098953083653931016) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 9002956955159259398182) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 9298239962830412316700) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1157516372826439688) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014928) (lf 7748434228663000907788) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 7379382255796850196496) (lf 9224434994127162933316) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 7895990182247599030312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 10805755926) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 882786895388688404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30239724216359) (lf 7379409281792660979736) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 1126007669787672644) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 90170020102166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1206988891270283277) (lf 3391797) (lf 1071972167417741338) (lf 1206988891270283277)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 14631420108) (lf 8855392030659290234956) (lf 14631420108) (lf 14631420108)) (node (lf 13429734148749316948012) (lf 7748515291257270468616) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1243039680132481045) (lf 3342703) (lf 9224254835848416624682) (lf 1243039680132481045)) (node (lf 33538661834773) (lf 9371729702649489375262) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 725160913262510092) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 8781713105571002810380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990879889489035404) (lf 8043492064049366286352) (lf 137454792163436) (lf 990879889489035404)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 141302814277658) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 9076545763175022510100) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128457) (lf 6715425574329711493144) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819325103) (lf 9371765743541136310324) (lf 12819325103) (lf 12819325103)) (node (lf 1056849) (lf 16778535034) (lf 1056849) (lf 1056849)) (node (lf 3293453) (lf 97866601611286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 25840603766799) (lf 3227973) (lf 8560172045895129923620) (lf 25840603766799)) (node (lf 96218744414351) (lf 8855274910680699322396) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758931085) (lf 9372026966613175435342) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574767) (lf 8559928838321111941132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 3342711) (lf 9003083058147849257002) (lf 47830836387863)) (node (lf 134702591025317) (lf 7822257243650597011486) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 1157515273717448718) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672215) (lf 9529671694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 7822320286348798918672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 67623924883483) (lf 9372062974519473537064) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967399051474) (lf 11141390374) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345131196) (lf 8560172037099036901396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8560118009301034123428) (lf 8855364980474223640600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1056817) (lf 7896134305132256542774) (lf 1056817) (lf 1056817)) (node (lf 1712289) (lf 1157560360137310318) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 135249997512726) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 319503) (lf 3227941) (lf 11006148634) (lf 319503)) (node (lf 59926403964965) (lf 7822131141761518780444) (lf 59926403964965) (lf 59926403964965)) (node (lf 1459212463857270853) (lf 8855392020763685584954) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16175145161) (lf 8559955857719852957704) (lf 16175145161) (lf 16175145161))) (node (node (lf 82208726765350394861289480) (lf 3424597) (lf 8781532975879558823974) (lf 82208726765350394861289480)) (node (lf 3288702993) (lf 8043735265026314502172) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 9372081028500401651824) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 1125976880844062732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107194376) (lf 3539325) (lf 9224434984231558283314) (lf 84628054252200188107194376)) (node (lf 93694038668630720082395158) (lf 8043744273325080887326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907479) (lf 17248190484) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554745) (lf 9224443971639603740686) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4094074925) (lf 9150404811357684154414) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1157552659529269298) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 9224480003735157653524) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261177481) (lf 3326251) (lf 13153894426) (lf 110512261177481)) (node (lf 130304007577765) (lf 7895981168451274506268) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 8855365006862502707272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 7231871349203642138632) (lf 1941613) (lf 1941613))) (node (node (lf 1466517) (lf 3260771) (lf 9224443984833743274022) (lf 1466517)) (node (lf 32439284441139) (lf 6862945487022662680606) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 1157540562082611208) (lf 14027399313) (lf 14027399313)) (node (lf 9445818463007429755056) (lf 9224173754562449391628) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064576834289691) (lf 9297843639466133225488) (lf 130855977467986) (lf 1270064576834289691)) (node (lf 9076653868811560468630) (lf 6863008542915004121128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1157552657650221078) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 1071938082556821524) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348211239) (lf 9297870665461944008728) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 15570575464) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 6567788570245471715350) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293082253) (lf 3473719) (lf 1126030756914511898) (lf 95118293082253)) (node (lf 61026049810447) (lf 9371756723147742019612) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 9372026965513663807564) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 129751499767816) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441557) (lf 3457393) (lf 130853293113386) (lf 14295441557)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1157522970164740108) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908508340) (lf 9224479999337111142412) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1302559) (lf 7600815242275805528080) (lf 135256305746036) (lf 1302559)) (node (lf 16711622825) (lf 8855364989270316662824) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 141304022384666) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 93468420816916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716168335525) (lf 9297978751853001097240) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292319) (lf 9371909858729212428340) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1157559258746617938) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 9002812831175090257942) (lf 3440913) (lf 3440913)))) (node (node (node (lf 96217938927759) (lf 3375433) (lf 129753378816036) (lf 96217938927759)) (node (lf 131403384971407) (lf 7600959364060951412764) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 8855401042256591503444) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 6567707499954620760076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838725143) (lf 3449251) (lf 107764085456946) (lf 5838725143)) (node (lf 134702859460757) (lf 9150422816960100646942) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 17248141326) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 7231871352502177021966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 855771900802154638) (lf 9371864802941729341456) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 138001394393267) (lf 8043618180232095678508) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 1157554857747251238) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 115458653700116) (lf 2089087) (lf 2089087))) (node (node (lf 8560118009301034107016) (lf 8855401009271242670104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1564849) (lf 9150548930943806783542) (lf 1564849) (lf 1564849)) (node (lf 2023657) (lf 1157562559563251828) (lf 2023657) (lf 2023657)) (node (lf 3522841) (lf 8781596017478249103382) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1677860873) (lf 3162407) (lf 1062940778772611098) (lf 1677860873)) (node (lf 90673421238059478307651596) (lf 9150296715071022415900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 9150548933142830039098) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638012073) (lf 82472499068936) (lf 15638012073) (lf 15638012073))) (node (node (lf 82209907429036952849055752) (lf 3359067) (lf 127554489745446) (lf 82209907429036952849055752)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 88520619204628) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 8707610877302113878028) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094446217) (lf 3441023) (lf 129755526299716) (lf 101715094446217)) (node (lf 101717107859607) (lf 9150566932148176764958) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1157559254585868308) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641107641) (lf 82473304375316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 160532187676709) (lf 7895909108658213191704) (lf 160532187676709) (lf 160532187676709)) (node (lf 8389107757) (lf 9150422825756193669166) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 1157560356110778418) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 945838390623027222) (lf 1056889) (lf 1056889)))) (node (node (node (lf 109962438246537) (lf 3359023) (lf 14093533210) (lf 109962438246537)) (node (lf 130303739076749) (lf 6862972507520915324956) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045380) (lf 8855401035659521736776) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 68726792478765) (lf 8781397851398063046664) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1728691) (lf 3211625) (lf 8707664936990316838954) (lf 1728691)) (node (lf 102816619602099) (lf 9297915704756752678942) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823237144659) (lf 1071945231127920648) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 9224254819355742208012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 6862891436130552741904) (lf 129757942218856) (lf 51129237069845)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1157559254720086038) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 8560027921910960783380) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12282355879) (lf 6862945483724127797272) (lf 12282355879) (lf 12282355879)) (node (lf 8523341883) (lf 9150666020136072118318) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 15838748780) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 9076545764274534137878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 94568470151309) (lf 3375425) (lf 7748380198661611896868) (lf 94568470151309)) (node (lf 91277957943850287122169870) (lf 9297978754052024352796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052440094493409292) (lf 7896161339924160348238) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131957301805228) (lf 137448081276936) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 99516339658901) (lf 3178869) (lf 8781596028473365381162) (lf 99516339658901)) (node (lf 101716973740197) (lf 7600878300367170224158) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1157540562351046668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511223) (lf 675618011176157198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 7379481334988652527632) (lf 8781713144053909782610) (lf 34636696870927)) (node (lf 33539064487963) (lf 9298113868637915480104) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844770185242) (lf 11006148641) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792886373586534460) (lf 9224137730163476873236) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447402121) (lf 7600959361861928157208) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 1157559260223012968) (lf 1810649) (lf 1810649)) (node (lf 3178773) (lf 7748515298953851863062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 95668115996815) (lf 3539273) (lf 137449960325156) (lf 95668115996815)) (node (lf 131404458745999) (lf 8855337961075482624028) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 9298239993616737894484) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 675616911664529420) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671562903) (lf 3187075) (lf 127555295051826) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 7822320294045380313118) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 1157554856136638478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 93468018163726) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140627843072142) (lf 8855391997673941401616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528610987) (lf 8855392013067104190508) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 1157522972178006058) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 134150351650836) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1342104577880981547) (lf 9372026936926361485336) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1548465) (lf 9372062982216054931510) (lf 1548465) (lf 1548465)) (node (lf 2023591) (lf 6272523563778688778248) (lf 2023591) (lf 2023591)) (node (lf 3375389) (lf 9003056025554968707094) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 4899151881) (lf 3424553) (lf 11408850970) (lf 4899151881)) (node (lf 130304007577771) (lf 6862945485923151052828) (lf 130304007577771) (lf 130304007577771)) (node (lf 14228750533) (lf 9298140900131284402234) (lf 14228750533) (lf 14228750533)) (node (lf 136904835670185) (lf 738665108095582216) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3440993) (lf 135251071254566) (lf 97316511015049)) (node (lf 16174686383) (lf 8855419025868775440412) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 137449759055994) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107185) (lf 8707628891700623392780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576584) (lf 5756068777307456864272) (lf 137452107808836) (lf 7969822190145161576584)) (node (lf 135801968418967) (lf 9372080983420424912926) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 1157515274254319638) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854497302006923448) (lf 9224047658170929299476) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11544101029) (lf 6198817661073102192664) (lf 11544101029) (lf 11544101029)) (node (lf 12685107357) (lf 7822320302841473335342) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 1157552660737228868) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 1098960780235325462) (lf 2105593) (lf 2105593)))) (node (node (node (lf 24740957921293) (lf 3227955) (lf 16375513114) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 8043564128240474112028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766045320) (lf 9298239987019668127816) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 62129722466349) (lf 9224137723566407106568) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190542357) (lf 3309933) (lf 7748515309948968140842) (lf 46731190542357)) (node (lf 102266796671155) (lf 7379481342685233922078) (lf 102266796671155) (lf 102266796671155)) (node (lf 14430150867) (lf 1125988426656464904) (lf 14430150867) (lf 14430150867)) (node (lf 1675407238955171892) (lf 130851279847436) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280084) (lf 6198817656675055681552) (lf 137454523727976) (lf 85837127663781805736280084)) (node (lf 8120639513) (lf 7822320299542938452008) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 141299189956634) (lf 14564384921) (lf 14564384921)) (node (lf 139654890217658) (lf 8560036929110215540756) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 57727112241189) (lf 9297915701458217795608) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 9372062977818008420398) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 16375881844) (lf 761945) (lf 761945)) (node (lf 3424519) (lf 7748398205363540017174) (lf 3424519) (lf 3424519)))) (node (node (node (lf 918828892453732493) (lf 3506497) (lf 9224119724561060380708) (lf 918828892453732493)) (node (lf 131403519221931) (lf 7600896313666168111132) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906513101) (lf 9298122896727891165262) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574827) (lf 9224443968341068857352) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519273109) (lf 3211639) (lf 8781695107665167712298) (lf 954862087519273109)) (node (lf 99517816152213) (lf 9371765731446508404766) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785989) (lf 1098966829160628236) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923153974) (lf 82472901722126) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882882575) (lf 9150404794865009737744) (lf 9224444023316650246252) (lf 52228882882575)) (node (lf 67624193450011) (lf 9298122875837170237480) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967070931) (lf 1157554857613033508) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 8781451901190661357588) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128105521160357) (lf 9298059816646293913624) (lf 128105521160357) (lf 128105521160357)) (node (lf 499769) (lf 9150422830154240180278) (lf 499769) (lf 499769)) (node (lf 1777873) (lf 1157559260491448428) (lf 1777873) (lf 1777873)) (node (lf 3326229) (lf 127553416003606) (lf 3326229) (lf 3326229)))) (node (node (node (lf 113261375897743) (lf 3162451) (lf 93469628776486) (lf 113261375897743)) (node (lf 8781505959783715618958) (lf 8043699236229295472668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 9298239994716249522262) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735727) (lf 7748308127873434304524) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 3309947) (lf 135251876560946) (lf 118209782161559)) (node (lf 1499191) (lf 8043699237328807100446) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1157562552718147598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295481) (lf 127552879132686) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270361) (lf 9298239956233342550032) (lf 270361) (lf 270361)) (node (lf 1126004373065261234) (lf 8855419034664868462636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853205) (lf 1157552658992398378) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 8707809040083765051412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 102816082665643) (lf 6346391615862070296604) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515681) (lf 9371846811632964010042) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 6567680476157833232392) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 9003074039953478221846) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 188425) (lf 3522847) (lf 9224443976037650251798) (lf 188425)) (node (lf 12483674283) (lf 7379409283991684235292) (lf 12483674283) (lf 12483674283)) (node (lf 9445588753034933305504) (lf 9371873833230728282170) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621357445551554600) (lf 6051198663690790535176) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44531361898505) (lf 3342675) (lf 107763280150566) (lf 44531361898505)) (node (lf 3288719377) (lf 8855364982673246896156) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065200782) (lf 9372081016405773746266) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140203773255855) (lf 765688905285713932) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13745439023113) (lf 3441021) (lf 9002956961756329164850) (lf 13745439023113)) (node (lf 65424633258023) (lf 8043735266125826129950) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 1157518572655034388) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 4094124077) (lf 9372080991117006307372) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 11946696754) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 9224434967738883866644) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 11945787418) (lf 40134926082057)) (node (lf 130304812884139) (lf 8043537106642709839900) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255299691) (lf 6125057697579801018376) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252850312) (lf 3162467) (lf 9224317884044176670758) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 9372026939125384740892) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1157532865501102088) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014896) (lf 8560090967907697573900) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 9224444001326417690692) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 8855220874082240544808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 10067386390) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 9932324884) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3154452519) (lf 7600770210677578252312) (lf 3154452519) (lf 3154452519)) (node (lf 12684992669) (lf 7896134300734210031662) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 1157562556342026308) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 9002749780780306956310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1207006483456327693) (lf 3424565) (lf 1098993765584617498) (lf 1207006483456327693)) (node (lf 61026184060971) (lf 7822230220953321111580) (lf 61026184060971) (lf 61026184060971)) (node (lf 1687756) (lf 9298113888429124780108) (lf 1687756) (lf 1687756)) (node (lf 13429788191944845393964) (lf 8560172030501967134728) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1243039680132513813) (lf 3375473) (lf 115460130095146) (lf 1243039680132513813)) (node (lf 29140480991253) (lf 6715425577628246376478) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1157507577001721868) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110105300) (lf 9003074034455920082956) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 990895282853224596) (lf 6420223621556246741008) (lf 134156391448686) (lf 990895282853224596)) (node (lf 12416622745) (lf 9371864816135868874792) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 141303082745882) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 9224119715764967358484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 89464347826477860678582280) (lf 7896017195049270280216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819325087) (lf 8043618184630142189620) (lf 12819325087) (lf 12819325087)) (node (lf 663585) (lf 17249026170) (lf 663585) (lf 663585)) (node (lf 3326221) (lf 8560090973405255712790) (lf 3326221) (lf 3326221)))) (node (node (node (lf 43432789811215) (lf 3260741) (lf 9224254832549881741348) (lf 43432789811215)) (node (lf 131403384971431) (lf 9150422815860589019164) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906611405) (lf 9298276019115222040654) (lf 15906611405) (lf 15906611405)) (node (lf 62129856700463) (lf 9002650696090946486284) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838675991) (lf 3375481) (lf 9224443987032766529578) (lf 5838675991)) (node (lf 134702591025301) (lf 7896044219945569435678) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 1157516373229092878) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672183) (lf 1125977980355690510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014031999119) (lf 7896107262643771342864) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665770) (lf 9372080988917983051816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 17248337958) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 8707745989688981749780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8560081976655523119240) (lf 7896161310237346398232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788214909369626001440) (lf 7896161326730020814902) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 1126030759531855982) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 137449020801046) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 319511) (lf 3260709) (lf 945846087204503578) (lf 319511)) (node (lf 59926403964941) (lf 7895918118056491204636) (lf 59926403964941) (lf 59926403964941)) (node (lf 178125984563269) (lf 9298113878533520130106) (lf 178125984563269) (lf 178125984563269)) (node (lf 16175145129) (lf 8781316786604770230280) (lf 16175145129) (lf 16175145129))) (node (node (lf 82209907356971112272592904) (lf 3490133) (lf 9002893904764476096550) (lf 82209907356971112272592904)) (node (lf 7583703085) (lf 8855392004271011168284) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 9372081032898448162936) (lf 5436465169) (lf 5436465169)) (node (lf 62129856913489) (lf 90169349013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122774184073) (lf 3359103) (lf 9076870038840868192306) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 8855401012569777553438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315822102) (lf 1157540562887917588) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 136905775325369) (lf 675621309711040532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1315079681447624741) (lf 7379400274593406222360) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4094074909) (lf 7600896323561772761134) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1157554858552557618) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 747680004065935382) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3391789) (lf 1071964470836232218) (lf 110512261243017)) (node (lf 130304007577741) (lf 8043555121041219354652) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 7896161336625625464904) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 91268592222216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1728661) (lf 3309923) (lf 9224480013630762303526) (lf 1728661)) (node (lf 168228903354419) (lf 7822176178857304195102) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 1044909887320236040) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 5829873768000938803216) (lf 134154512400466) (lf 1286173)) (node (lf 3825655833) (lf 7896026211044618059816) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 1062938032812687382) (lf 5973385241) (lf 5973385241)) (node (lf 13946306041455445884986) (lf 1125981278890573844) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 100617059377319) (lf 9371657641756916432920) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228341815) (lf 8855401021365870575662) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 17248878696) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112710479126669) (lf 3522871) (lf 1126035154961088538) (lf 112710479126669)) (node (lf 61026049777679) (lf 6863008536317934354460) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 9298276018015710412876) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 130851011411976) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147990677) (lf 3482023) (lf 134151828045866) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 8043591150937750011934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 882794047046451212) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982617780) (lf 81373390077966) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 17044242358287) (lf 7822176171160722800656) (lf 137455329034356) (lf 17044242358287)) (node (lf 16711622809) (lf 9298086847040151207976) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 1157516374705487908) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 7748398204264028389396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 92919941079177) (lf 9371765728147973521432) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325175) (lf 9298239976024551850036) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 1157560358258262098) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 9076599807470062682134) (lf 3457297) (lf 3457297)))) (node (node (node (lf 113810124972175) (lf 3424585) (lf 130852890460196) (lf 113810124972175)) (node (lf 105015105872015) (lf 7822320292945868685340) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584177088541573198) (lf 81373255860236) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 47832447049751) (lf 3473785) (lf 7748515314347014651954) (lf 47832447049751)) (node (lf 134702322458773) (lf 9297996769550045495326) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 945844441963970574) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 91268994875406) (lf 17114783959) (lf 17114783959))) (node (node (lf 999887088878010510) (lf 7822347307946563190800) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 138001394393259) (lf 9371864818334892130348) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869853) (lf 1157559255793827878) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 127553281785876) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1400875) (lf 9298122867041077215256) (lf 1400875) (lf 1400875)) (node (lf 1564833) (lf 9371909859828724056118) (lf 1564833) (lf 1564833)) (node (lf 1908903) (lf 1126035157578367094) (lf 1908903) (lf 1908903)) (node (lf 3244315) (lf 9002956946363166375958) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2751602697) (lf 3211559) (lf 1071947978161569818) (lf 2751602697)) (node (lf 90673421238059478307602444) (lf 9297870667660967264284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 116561924391109) (lf 9371909862027747311674) (lf 116561924391109) (lf 116561924391109)) (node (lf 136905372803273) (lf 8707538817509052563464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 3318163) (lf 129753513033766) (lf 79724190736521)) (node (lf 11879702701) (lf 8855401011470265925660) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 141302814277665) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 8781397853597086302220) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 119309428007049) (lf 3473791) (lf 130855037943876) (lf 119309428007049)) (node (lf 105015642841255) (lf 9298140884738121613342) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621101266) (lf 1157560354097512468) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812360920) (lf 8707538824106122330132) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 9297996778346138517550) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 1157562555134066738) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 1044917583901573142) (lf 1056881) (lf 1056881)))) (node (node (node (lf 109962438312073) (lf 3457327) (lf 15570108442) (lf 109962438312073)) (node (lf 130304812884109) (lf 7379481341585722294300) (lf 130304812884109) (lf 130304812884109)) (node (lf 972891882211803272) (lf 9150548940839411433544) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 59930564993069) (lf 9002758780282980319240) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 115460667523220) (lf 3309929) (lf 8781451913285289263146) (lf 115460667523220)) (node (lf 12282405043) (lf 6862963501421172195358) (lf 12282405043) (lf 12282405043)) (node (lf 185823505580115) (lf 1098966828892192776) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 115458116829196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025421) (lf 7379400270195359711248) (lf 130857453863016) (lf 33537051025421)) (node (lf 8120639541) (lf 7822257249148155150376) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1157560354231730198) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 7231871355800711905300) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100067236446375) (lf 7600815246673852039192) (lf 100067236446375) (lf 100067236446375)) (node (lf 4228309039) (lf 9298239972726016966702) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 17248911468) (lf 778333) (lf 778333)) (node (lf 3358983) (lf 9224119716864478986262) (lf 3358983) (lf 3358983)))) (node (node (node (lf 112160656195725) (lf 3408193) (lf 8707610890496253411364) (lf 112160656195725)) (node (lf 91277957943850287122137102) (lf 9371765730346996776988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285802504204) (lf 8855392031758801862734) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 138554371571884) (lf 8560235080896750436360) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 117108525703317) (lf 3277173) (lf 9002956957358282653738) (lf 117108525703317)) (node (lf 134702591025331) (lf 7896026205547059920926) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 1157552656979132428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440148023) (lf 6124994650483552600078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 7895990169053459496976) (lf 9003074072938827055186) (lf 52228882915343)) (node (lf 67624059232283) (lf 9371900844932887904296) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853203) (lf 11006910500) (lf 14832853203) (lf 14832853203)) (node (lf 139105067245805) (lf 97866467393556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121808009) (lf 7822320290746845429784) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371806279240076607646) (lf 7379535399074901999670) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810641) (lf 1126027460996972648) (lf 1810641) (lf 1810641)) (node (lf 3227925) (lf 8781532967083465801750) (lf 3227925) (lf 3227925)))) (node (node (node (lf 113260302041231) (lf 3391821) (lf 8781596025174830497828) (lf 113260302041231)) (node (lf 8781505959783715651750) (lf 9298059818845317169180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 9372026969911710318676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 6124994649384040972300) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 3219847) (lf 129754318340146) (lf 12282175639)) (node (lf 9002839869819446395028) (lf 7896107270340352737310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1157555955648282638) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371592886) (lf 97866064740366) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1318945) (lf 9298113855443775946768) (lf 1318945) (lf 1318945)) (node (lf 138001260109995) (lf 8855401020266358947884) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 1157532867782803498) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 135249863294996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1342130966160048171) (lf 9372062965723380514840) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1548449) (lf 9372080996614564446262) (lf 1548449) (lf 1548449)) (node (lf 135255904026790) (lf 76974940848136) (lf 135255904026790) (lf 135255904026790)) (node (lf 3391773) (lf 9076843001849941131286) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 4899282953) (lf 3457321) (lf 1062942977795899418) (lf 4899282953)) (node (lf 103915460059301) (lf 7379454319987958022172) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 1117024664621220008) (lf 882780298318921736) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059465) (lf 3473761) (lf 137450094542886) (lf 114908697059465)) (node (lf 11879686313) (lf 9150566931048665137180) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1157502079175065608) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 9224137725765430362124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161560200) (lf 5829855753602429288464) (lf 8707809066472044118084) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 7379481348182792060968) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621101206) (lf 1157516373765963798) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854496202495295672) (lf 747678904554307604) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12080971941) (lf 6420178589958019465240) (lf 12080971941) (lf 12080971941)) (node (lf 16980091067) (lf 7896107279136445759534) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 1157554859760517188) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 1107967979624284182) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143965709) (lf 3277107) (lf 16509747226) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 9150368772665060474908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 9372026963314640552008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 97865662087176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 3211631) (lf 8707746001783609655338) (lf 46732801155093)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 1157562552315494408) (lf 14698586323) (lf 14698586323)) (node (lf 139104933028053) (lf 134149814779916) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 6862900443329807499280) (lf 130857722298476) (lf 85837127663781805736280076)) (node (lf 12416639157) (lf 7896107275837910876200) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 1318938) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663316666) (lf 8707610881700160389140) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57727112241161) (lf 7895981166252251250712) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 17248977012) (lf 761937) (lf 761937)) (node (lf 3178765) (lf 8707628897198181531670) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1171471) (lf 3522881) (lf 93469494558756) (lf 1171471)) (node (lf 97318524477583) (lf 7822257242551085383708) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 9371909873022863589454) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929871) (lf 5534662810227242549260) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 3252619) (lf 8781713122063677227050) (lf 1237015)) (node (lf 134702322573477) (lf 7379535385880762466334) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 1157559254048997388) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684412239320891446) (lf 8707538820807587446798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431767) (lf 9371765723749927010320) (lf 9224471044914414518380) (lf 52231030431767)) (node (lf 32439015923739) (lf 9371909852132142661672) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003676356819) (lf 1157555957124677668) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067180221) (lf 9076599806370551054356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104447385737) (lf 9371864807339775852568) (lf 128104447385737) (lf 128104447385737)) (node (lf 499761) (lf 7896107283534492270646) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 1157560360003092588) (lf 2105561) (lf 2105561)) (node (lf 3277079) (lf 129752439291926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187857) (lf 3195219) (lf 7748398214159633039398) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9298077833243826683932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448463) (lf 9372026971011221946454) (lf 14027448463) (lf 14027448463)) (node (lf 132507191861423) (lf 8781325796003048243212) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282224791) (lf 3342715) (lf 137450899849266) (lf 12282224791)) (node (lf 31339772796967) (lf 9371864810638310735902) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 1157507577538592788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950943320) (lf 129751902421006) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270353) (lf 9372026932528314974224) (lf 270353) (lf 270353)) (node (lf 1126004373065261226) (lf 9298140892434703007788) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 1157554858015686698) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 8781596016378737475604) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 102266259734699) (lf 6420178592157042720796) (lf 102266259734699) (lf 102266259734699)) (node (lf 2105529) (lf 8043699252721969889338) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 78074452492296) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 9076861016248450646038) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 319497) (lf 3178789) (lf 9076897045045469675542) (lf 319497)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 7896161328929044070458) (lf 1613893) (lf 1613893)) (node (lf 1621361843598065704) (lf 6124985639985762959368) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 26939175837705) (lf 3375445) (lf 7748515307749944885286) (lf 26939175837705)) (node (lf 7583703087) (lf 9298086840443081441308) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 9298276037806919712880) (lf 1712209) (lf 1712209)) (node (lf 1144046262788145326) (lf 801717702841548812) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107210772) (lf 3473789) (lf 9076743938051301589042) (lf 84628054252200188107210772)) (node (lf 65424633258007) (lf 8855392005370522796062) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 1157532866306408468) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554793) (lf 8560235084195285319694) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 4094124061) (lf 6863008546213539004462) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 17248436274) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 9076870022348193775636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001391241) (lf 3260715) (lf 1062947375842476058) (lf 92919001391241)) (node (lf 130303739125901) (lf 9297915703657241051164) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 9371864833728054919240) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 7231862342004387381256) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638256168252833928) (lf 3195235) (lf 8781713119864653971494) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 9372080982320913285148) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 10805641224) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 8707664920497642422284) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270046982769180699) (lf 7822104113566684741648) (lf 127557442535506) (lf 1270046982769180699)) (node (lf 9076626847213796245654) (lf 9150368779262130241576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 17248206870) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 945837291111399444) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 3691323431) (lf 7822131139562495524888) (lf 3691323431) (lf 3691323431)) (node (lf 16980091053) (lf 8855364992568851546158) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 14094180434) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1207006484530069517) (lf 3506485) (lf 1071986461069115418) (lf 1207006484530069517)) (node (lf 25841409253391) (lf 8043591149838238384156) (lf 25841409253391) (lf 25841409253391)) (node (lf 1786060) (lf 9371900864724097204300) (lf 1786060) (lf 1786060)) (node (lf 139104396091597) (lf 115457848393736) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537345173) (lf 3408241) (lf 127554758180906) (lf 10537345173)) (node (lf 64324987412517) (lf 6862999530218191224862) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 141296639623180) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105268) (lf 9224434963340837355532) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 990895282853224588) (lf 6862945479326081286160) (lf 135255903092846) (lf 990895282853224588)) (node (lf 16711622837) (lf 7822347321140702724136) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 141303619682330) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 6567806583544469602324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 89464347826477860678565896) (lf 7379517368183718068248) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325179) (lf 9298059832039456702516) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1157552661676752978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 8707664925995200561174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43433863553039) (lf 3293509) (lf 115459727441956) (lf 43433863553039)) (node (lf 105015105904783) (lf 9297996768450533867548) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738445) (lf 9372062995410194464846) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324303) (lf 9076437672385918910476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832447000599) (lf 3408249) (lf 9224471008630530801706) (lf 47832447000599)) (node (lf 103915996881045) (lf 8043618172535514284062) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 1157522970298957838) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 90169483231246) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606218043535) (lf 8043681215233716191248) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 9371765739143089799212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 1157540564095877158) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 9002893894868871446548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8560118005452542083208) (lf 8855392002071987912728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 2900074) (lf 1157562559160598638) (lf 2900074) (lf 2900074)) (node (lf 3473689) (lf 8560235088593331830806) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1179963994568507400) (lf 3309861) (lf 882796790993436698) (lf 1179963994568507400)) (node (lf 59926403915789) (lf 8043492070646436053020) (lf 59926403915789) (lf 59926403915789)) (node (lf 178126521434181) (lf 9371900854828492554298) (lf 178126521434181) (lf 178126521434181)) (node (lf 16712016073) (lf 675614712641273864) (lf 16712016073) (lf 16712016073))) (node (node (lf 82209907429036952849072140) (lf 3539285) (lf 9224254833649393369126) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 9298113862040845713436) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 88520082333708) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 7231871351402665394188) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462601) (lf 3383707) (lf 115461874925636) (lf 101715094462601)) (node (lf 101717107957927) (lf 9298122870339612098590) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1157552657516003348) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 6124994653782087483412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 160531650773029) (lf 7600761203478323494936) (lf 160531650773029) (lf 160531650773029)) (node (lf 8389107765) (lf 8043618181331607306286) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1157555958064201778) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 765694402843852822) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92369178460297) (lf 3457325) (lf 1098986069003108378) (lf 92369178460297)) (node (lf 103915460010125) (lf 8855211860285916020764) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 8855392028460266979400) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 7748380183268449107976) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1466519) (lf 3342691) (lf 7231925411090868355114) (lf 1466519)) (node (lf 168229171789875) (lf 7895963155152276619294) (lf 168229171789875) (lf 168229171789875)) (node (lf 1728595) (lf 1157552656710696968) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 8707745985290935238668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944730714125) (lf 6198808649475800924176) (lf 135254024044626) (lf 15944730714125)) (node (lf 8120639543) (lf 9297978760649094119464) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1071945232067444758) (lf 8120901705) (lf 8120901705)) (node (lf 13946297033705294348346) (lf 6125057704176870785044) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 11745435815) (lf 6420223625954293252120) (lf 11745435815) (lf 11745435815)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 15838576673) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 8707610882799672016918) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 3359035) (lf 7231871364596804927524) (lf 112711552868493)) (node (lf 61027123585039) (lf 7896026204447548293148) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573168844) (lf 134149546344456) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14295474325) (lf 3506545) (lf 135251339690026) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 6863008537417445982238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 1157532865769537548) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 8559955861018387841038) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 7895963147455695224848) (lf 137455463252086) (lf 34636696870935)) (node (lf 9150418326558640242840) (lf 9371873823335123632168) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 1157518573728776228) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 9002776801278559600660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824393) (lf 7379535382582227583000) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 1157554862176436328) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 9224173760060007530518) (lf 3490065) (lf 3490065)))) (node (node (node (lf 113811198713999) (lf 3457353) (lf 134151425392676) (lf 113811198713999)) (node (lf 131404458746023) (lf 7896107269240841109532) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 9298122900026426048596) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573166) (lf 7748299120674179547148) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5838921751) (lf 3506553) (lf 9224254840246463135794) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 9371783745845017919518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 1044923633766301710) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783927) (lf 7748380186566983991310) (lf 17114783927) (lf 17114783927))) (node (node (lf 999903581619609750) (lf 7896134284241535614992) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 105015911276715) (lf 7896134299634698403884) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 1157560355305472038) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 129752305074196) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 32438747504683) (lf 9371909843336049639448) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105535) (lf 9150666024534118629430) (lf 2105535) (lf 2105535)) (node (lf 2023663) (lf 1157562559697469558) (lf 2023663) (lf 2023663)) (node (lf 3277083) (lf 9076743922658138800150) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 4899086345) (lf 3309863) (lf 1107976775717404698) (lf 4899086345)) (node (lf 97318390292645) (lf 9371657643955939688476) (lf 97318390292645) (lf 97318390292645)) (node (lf 13691846853) (lf 8855419042361449857082) (lf 13691846853) (lf 13691846853)) (node (lf 136905372803241) (lf 8781325793804024987656) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 3375457) (lf 130853024677926) (lf 97316511015053)) (node (lf 11879702697) (lf 9298122869240100470812) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 141303619682337) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107241) (lf 6567806579146423091212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 134153572876356) (lf 6789122479188201341064)) (node (lf 135802505322675) (lf 9371927861033094037534) (lf 135802505322675) (lf 135802505322675)) (node (lf 999917878962176150) (lf 1125988427461771284) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445854497302812360888) (lf 8781325800401094754324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 98967590600869) (lf 8855139800492854706200) (lf 98967590600869) (lf 98967590600869)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 13154656324) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 1062931982679490582) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294652559497) (lf 3162419) (lf 15838576666) (lf 900812294652559497)) (node (lf 6936768500368374268044) (lf 7600842270470639566876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 9298122893429356281928) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930637) (lf 93467615510536) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3178861) (lf 9224173771055123808298) (lf 1220629)) (node (lf 12550840499) (lf 8043555122140730982430) (lf 12550840499) (lf 12550840499)) (node (lf 185823505596499) (lf 1157559253780561928) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768820) (lf 127552744914956) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 134155988795496) (lf 51129237069837)) (node (lf 3825541145) (lf 8043618178033072422952) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1125988427595989014) (lf 14564384969) (lf 14564384969)) (node (lf 140204578660539) (lf 91269397528596) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1384489) (lf 7895963151853741735960) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 9372026949020989390894) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 15973228654) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 7231889371298733047830) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161729937549) (lf 3440961) (lf 8781397866791225835556) (lf 112161729937549)) (node (lf 97318524510375) (lf 7379535384781250838556) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 8855401038958056620110) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399170220) (lf 9002956938666584981512) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 117110136316053) (lf 3309941) (lf 9224317886243199926314) (lf 117110136316053)) (node (lf 103915996995749) (lf 8043600158137004769310) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 1157554856002420748) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975031351) (lf 6272568603073497448462) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 8855220860888101011472) (lf 9224435001823744327762) (lf 52231030431771)) (node (lf 34638576115739) (lf 8855401018067335692328) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003542139091) (lf 17248321572) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 8560090972305744085012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128104984289445) (lf 7896107267041817853976) (lf 128104984289445) (lf 128104984289445)) (node (lf 516153) (lf 8043618185729653817398) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 1157562558757945448) (lf 2105565) (lf 2105565)) (node (lf 3277077) (lf 9224254824853300346902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 113261375783055) (lf 3457357) (lf 9224443983734231646244) (lf 113261375783055)) (node (lf 8781442908838841073806) (lf 9371846795140289593372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 9372081013107238862932) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6272568601973985820684) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429659287) (lf 3244411) (lf 130853829984306) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 8043681222930297585694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 1157559254183215118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 107761669537806) (lf 2039929) (lf 2039929))) (node (node (lf 270367) (lf 9371900831738748370960) (lf 270367) (lf 270367)) (node (lf 855787295844221098) (lf 9150548925446248644652) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 17248370730) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 137448886583316) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1342130966965354539) (lf 9372080980121890029592) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 2105533) (lf 8043681238323460374586) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 5534662808028219293704) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 9224416954439885979670) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 22541666230281) (lf 3506473) (lf 1098971775351734298) (lf 22541666230281)) (node (lf 95119232770189) (lf 7600815248872875294748) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 9372026955618059157562) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 9127018504) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3490145) (lf 8707809049979369701414) (lf 114908697043081)) (node (lf 11879686289) (lf 9298140883638609985564) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1157506477221642248) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 7231925394598193938444) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 6198790635077291409424) (lf 8781713136357328388164) (lf 32437673631771)) (node (lf 135801968320663) (lf 7527055300772736909352) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1157522970835828758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 765693303332225044) (lf 2056315) (lf 2056315))) (node (node (lf 12081004709) (lf 6641539518842936737816) (lf 12081004709) (lf 12081004709)) (node (lf 12685058221) (lf 8855337970971087274030) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 1157555959272161348) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 1125982378402201622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 3309875) (lf 16778215450) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 9297942725255005323292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537165) (lf 9372062992111659581512) (lf 14698537165) (lf 14698537165)) (node (lf 13429788193594314408012) (lf 7748434226463977652232) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 46732801187861) (lf 3244399) (lf 8781532978078582079530) (lf 46732801187861)) (node (lf 31339638579237) (lf 8043564129339985739806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 725157614727577612) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 135249326424076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 7379409277394614468624) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 2105370) (lf 16711885013) (lf 16711885013)) (node (lf 138555311210682) (lf 8781397857995132813332) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 57727649128485) (lf 7379481339386699038744) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341855) (lf 7822239241346715402292) (lf 8523341855) (lf 8523341855)) (node (lf 729169) (lf 16510099574) (lf 729169) (lf 729169)) (node (lf 3244301) (lf 9002776802378071228438) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2080514063) (lf 3547567) (lf 97867541135396) (lf 2080514063)) (node (lf 131403519221903) (lf 7896044218846057807900) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 9150666037728258162766) (lf 14832738501) (lf 14832738501)) (node (lf 62129856929839) (lf 78074720927756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080579607) (lf 3277175) (lf 9003074050948594499626) (lf 2080579607)) (node (lf 134702322573461) (lf 7527109338470707314718) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1125988426924900364) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537855774774) (lf 8781325797102559870990) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664234464075638292494) (lf 8043618164838932889616) (lf 9224480052113669275756) (lf 86441664234464075638292494)) (node (lf 67623924949035) (lf 9298239969427482083368) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846151899) (lf 1157522971909570598) (lf 16846151899) (lf 16846151899)) (node (lf 139105067049149) (lf 9224173758960495902740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128105521160329) (lf 7822347312344609701912) (lf 128105521160329) (lf 128105521160329)) (node (lf 466993) (lf 9371846809433940754486) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 1126029660020228204) (lf 1777825) (lf 1777825)) (node (lf 3293463) (lf 130851950936086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9346855575561) (lf 3227987) (lf 7231925408891845099558) (lf 9346855575561)) (node (lf 1450033) (lf 9371864809538799108124) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9372062999808240975958) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 9076473701182937939980) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429708439) (lf 3375485) (lf 8560235103986494619698) (lf 14429708439)) (node (lf 65424767508531) (lf 7896134291938117009438) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761367) (lf 141297176494100) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 130851414065166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319071) (lf 9298275985030361579536) (lf 1319071) (lf 1319071)) (node (lf 1126003273486450858) (lf 9372026947921477763116) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353243) (lf 1157555957527330858) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824415) (lf 8707908119275567382548) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 102266259734699) (lf 6641539521041959993372) (lf 102266259734699) (lf 102266259734699)) (node (lf 1450145) (lf 9371864826031473524794) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 8781289765007005958152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 9224434968838395494422) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 188431) (lf 3195173) (lf 9224470997635414523926) (lf 188431)) (node (lf 24741897609229) (lf 7600770212876601507868) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412161093) (lf 8043735281518988918842) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081641) (lf 81372987424776) (lf 16712081641) (lf 16712081641))) (node (node (lf 44531361882121) (lf 3391829) (lf 8707745999584586399782) (lf 44531361882121)) (node (lf 3288703017) (lf 7896161312436369653788) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9372063014101892137072) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 9395453964) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 3506557) (lf 8781713126461723738162) (lf 84628054252200188107210760)) (node (lf 65424633159703) (lf 9371900839435329765406) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 10805739540) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 9224317870850037137422) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29140078370853) (lf 6715317487938654404632) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107771) (lf 7896026214343152943150) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 1044932980890206258) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 9224443974938138624020) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 1125997771565187098) (lf 110511187435657)) (node (lf 97318390243469) (lf 6862963500321660567580) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 7822347338732888768584) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266859) (lf 90169080578056) (lf 8255266859) (lf 8255266859))) (node (node (lf 1237141) (lf 3228003) (lf 9224434977634488516646) (lf 1237141)) (node (lf 1466419) (lf 6715371534432717832222) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 17248092168) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 8781451896792614846476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064576834273307) (lf 7895891089861657165840) (lf 129756465823826) (lf 1270064576834273307)) (node (lf 9076653869361651826838) (lf 9297942731852075089960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 1044923634303172630) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 1044916484389945364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3691372583) (lf 8043492068447412797464) (lf 3691372583) (lf 3691372583)) (node (lf 16980091037) (lf 9150512897748741242926) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 17248698450) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 6272640665065582018582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530167821) (lf 3359031) (lf 1126029657402867738) (lf 1207006484530167821)) (node (lf 61026049810471) (lf 8855247889082935050268) (lf 61026049810471) (lf 61026049810471)) (node (lf 1786062) (lf 9371909871923351961676) (lf 1786062) (lf 1786062)) (node (lf 139104396091565) (lf 127552476479496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147957909) (lf 3441009) (lf 129753781469226) (lf 12147957909)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 1157518572118163468) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885252788) (lf 9224443970540092112908) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8117414157133615890572) (lf 7379454313390888255504) (lf 137454926381166) (lf 8117414157133615890572)) (node (lf 12416524441) (lf 7896134297435675148328) (lf 12416524441) (lf 12416524441)) (node (lf 9150562459341049888920) (lf 141303753916442) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727329366077) (lf 7231889370199221420052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121824421) (lf 7600878297068635340824) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 1157555960211685458) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 8781451902290172985366) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43433863667727) (lf 3342661) (lf 127554355527716) (lf 43433863667727)) (node (lf 131404458746027) (lf 9371783744745506291740) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906480269) (lf 9372081009808703979598) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324271) (lf 5534689831825006821388) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3691241495) (lf 3424633) (lf 9224480015829785559082) (lf 3691241495)) (node (lf 134702859460773) (lf 8855274911780210950174) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 10805690382) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 7748371179367729233934) (lf 16712130743) (lf 16712130743))) (node (node (lf 122608365592719) (lf 8855337954478412857360) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399648939) (lf 7896044227642150830124) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 1044926379994693665) (lf 6241869901) (lf 6241869901)) (node (lf 9445872510601273245884) (lf 9224254823753788719124) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8560118009301034123400) (lf 9298113859841822457880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1564857) (lf 8855401025763917086774) (lf 1564857) (lf 1564857)) (node (lf 1958121) (lf 1157560360539963508) (lf 1958121) (lf 1958121)) (node (lf 3490073) (lf 8707809041183276679190) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1122313) (lf 3326245) (lf 11140382746) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 8855148809891132719132) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 178126521466949) (lf 8043744288718243676218) (lf 178126521466949) (lf 178126521466949)) (node (lf 16712016041) (lf 6124994647185017716744) (lf 16712016041) (lf 16712016041))) (node (node (lf 82209907429036952849072136) (lf 3359063) (lf 115459861659686) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 9371900838335818137628) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 88520216551438) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 91268860657676) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119307280507017) (lf 3408255) (lf 127556503011396) (lf 119307280507017)) (node (lf 135802102669491) (lf 8855419026968287068190) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068499) (lf 1157554856539291668) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238713) (lf 6272568606372032331796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 160532187643941) (lf 7822122132363240767512) (lf 160532187643941) (lf 160532187643941)) (node (lf 4094009373) (lf 8855274920576303972398) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 1157559256599134258) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 10066542614) (lf 1056893) (lf 1056893)))) (node (node (node (lf 109961364504713) (lf 3506477) (lf 1126007667169984538) (lf 109961364504713)) (node (lf 130304812884133) (lf 9297933718055750565916) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 9298113886230101524552) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 8707610875103090622472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1728663) (lf 3178857) (lf 97867943788586) (lf 1728663)) (node (lf 168229171806259) (lf 8043537107742221467678) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 1157554855733985288) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 8781532961585907662860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 6420169578360718196752) (lf 137453047332946) (lf 33537051025429)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 1098966829831716886) (lf 5973286937) (lf 5973286937)) (node (lf 13946306040904549089338) (lf 90169885884436) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12282306727) (lf 6715371531134182948888) (lf 12282306727) (lf 12282306727)) (node (lf 4228341791) (lf 9371909855430677545006) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 15839010924) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552966797) (lf 3350935) (lf 91270471270436) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 8043600157037493141532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168812) (lf 135249057988616) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 14295670933) (lf 3539313) (lf 137450362978346) (lf 14295670933)) (node (lf 93091568025198314593222676) (lf 7379517371482252951582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 10805673996) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 8781316789903305113614) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 9297915697060171284496) (lf 8707908153360427843666) (lf 52228882915351)) (node (lf 1531963) (lf 7896161319033439420456) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 1157532867380150308) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 9076563777573532024852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335497) (lf 8043618169236979400728) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 1157555961688080488) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 107762206408726) (lf 3522833) (lf 3522833)))) (node (node (node (lf 113811198828687) (lf 3490121) (lf 135250937036836) (lf 113811198828687)) (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 9371909876321398472788) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666798638) (lf 9224038646573628030988) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10256777044239291973655) (lf 3539321) (lf 115460666966066) (lf 10256777044239291973655)) (node (lf 9002857885867424759972) (lf 7600959365160463040542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1157552657113350158) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 8560036925811680657422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609742) (lf 7896161305839299887120) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 138001528610995) (lf 7896161321232462676012) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369941) (lf 1157562554328760358) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 130851816718356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 58827831877675) (lf 9298239960631389061144) (lf 58827831877675) (lf 58827831877675)) (node (lf 1548473) (lf 9372026953419035902006) (lf 1548473) (lf 1548473)) (node (lf 1958055) (lf 5534653800828964536328) (lf 1958055) (lf 1958055)) (node (lf 3293467) (lf 9224317875248083648534) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 2751668233) (lf 3408169) (lf 882798990016725018) (lf 2751668233)) (node (lf 97318390292621) (lf 6420223628153316507676) (lf 97318390292621) (lf 97318390292621)) (node (lf 14228717765) (lf 9150566947541339553850) (lf 14228717765) (lf 14228717765)) (node (lf 132506789159081) (lf 9224047651573859532808) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3408225) (lf 134151559610406) (lf 114908697059469)) (node (lf 11879702673) (lf 9371909845535072895004) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 134151224172660) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107217) (lf 93467883945996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822190145161576596) (lf 3539327) (lf 135253084520516) (lf 7969822190145161576596)) (node (lf 135801968418983) (lf 9372026940224896368670) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 141297310711830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 9076473705580984451092) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98967590600869) (lf 9297861658262689251352) (lf 98967590600869) (lf 98967590600869)) (node (lf 12685107373) (lf 7600959373956556062766) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 17248583748) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 1071939182068449302) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3195187) (lf 15972810778) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7895990175650529263644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874296242312) (lf 9150666034429723279432) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 8781415865796572561416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004497941) (lf 3244397) (lf 107763548586026) (lf 29139004497941)) (node (lf 12550856883) (lf 6862972508620426952734) (lf 12550856883) (lf 12550856883)) (node (lf 120410953392339) (lf 1107974028146950152) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 129751768203276) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51131384569877) (lf 8043483056850111528976) (lf 135255500439656) (lf 51131384569877)) (node (lf 8120639529) (lf 7600959370658021179432) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 141298653020186) (lf 16711885015) (lf 16711885015)) (node (lf 139654890217690) (lf 7748380189865518874644) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 22542605918217) (lf 8855193843688383250456) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341879) (lf 9298276001523035996206) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 17248927854) (lf 778321) (lf 778321)) (node (lf 3408135) (lf 93468555034646) (lf 3408135) (lf 3408135)))) (node (node (node (lf 112161730035853) (lf 3473729) (lf 9002758795676143108132) (lf 112161730035853)) (node (lf 97318524510351) (lf 7527109337371195686940) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 9150548944137946316878) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 9076743914961557405704) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3342709) (lf 8707908131370195288106) (lf 117110136348821)) (node (lf 134702859460787) (lf 9297978755151535980574) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 1157555955514064908) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537923154006) (lf 6567716508253387145230) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696838159) (lf 9371729694952907980816) (lf 9224444009022999085138) (lf 34636696838159)) (node (lf 34638576050203) (lf 9150548923247225389096) (lf 34638576050203) (lf 34638576050203)) (node (lf 16846135515) (lf 1157552658589745188) (lf 16846135515) (lf 16846135515)) (node (lf 139105067245757) (lf 8707664924895688933396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101716168319113) (lf 8855337958876459368472) (lf 101716168319113) (lf 101716168319113)) (node (lf 516145) (lf 8855274924974350483510) (lf 516145) (lf 516145)) (node (lf 1810593) (lf 1157555961956515948) (lf 1810593) (lf 1810593)) (node (lf 3293461) (lf 115458787917846) (lf 3293461) (lf 3293461)))) (node (node (node (lf 927837191354318991) (lf 3490125) (lf 7231889380094826070054) (lf 927837191354318991)) (node (lf 8781505959783715651726) (lf 7822338307344378200092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61029271330831) (lf 9150666042126304673878) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 82472767504396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985504407) (lf 3277179) (lf 134152364916786) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 8855337962174994251806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 1157560353694859278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440393833) (lf 115458251046926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270365) (lf 9298122862643030704144) (lf 270365) (lf 270365)) (node (lf 9224227824150620029098) (lf 9298122878036193493036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1157540564364312618) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 8560235087493820203028) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1342130966965370923) (lf 6198817663272125448220) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1515697) (lf 8855337977568157040698) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 6124958618387998687240) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 8781713111068560949270) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 40133852274697) (lf 3522857) (lf 1107978974740693018) (lf 40133852274697)) (node (lf 130303739125925) (lf 7822176177757792567324) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9372062984415078187066) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255283307) (lf 1044909887320178696) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 8781596026274342125606) (lf 7674566190327676371080)) (node (lf 16174686381) (lf 9371927859933582409756) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 747672307484598280) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 97865930522636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859676187) (lf 6420151563962208682000) (lf 9003074065242245660740) (lf 50029859676187)) (node (lf 7010591510958326464662) (lf 7822203205952626606120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 10066599958) (lf 1777753) (lf 1777753)) (node (lf 69827377979499) (lf 801722100888059924) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1368103) (lf 6862900447727854010392) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 9150485876150976970798) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1157559257807093828) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 3326259) (lf 1062964968028782618) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 6715425576528734748700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631420108) (lf 9372081006510169096264) (lf 14631420108) (lf 14631420108)) (node (lf 13429788193594314407980) (lf 107761266884616) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1243039678521868309) (lf 3285391) (lf 9002893906963499352106) (lf 1243039678521868309)) (node (lf 33538661834789) (lf 8855220868584682405918) (lf 33538661834789) (lf 33538661834789)) (node (lf 119861130461395) (lf 1157503178955145228) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 137448349712396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 846764701413179532) (lf 7895918111459421437968) (lf 135255768875116) (lf 846764701413179532)) (node (lf 16711622839) (lf 9298059825442386935848) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 141301337702426) (lf 14564368537) (lf 14564368537)) (node (lf 139654822838458) (lf 9002758786880050085908) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 57727112224777) (lf 7600842268271616311320) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325111) (lf 7896026217641687826484) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 17248993398) (lf 1056857) (lf 1056857)) (node (lf 3260685) (lf 9224137731262988501014) (lf 3260685) (lf 3260685)))) (node (node (node (lf 5301739535) (lf 3178821) (lf 107763145932836) (lf 5301739535)) (node (lf 105015105904807) (lf 8043618171436002656284) (lf 105015105904807) (lf 105015105904807)) (node (lf 15906480325) (lf 9298239990318203011150) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574799) (lf 7748272099076415275020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 3309943) (lf 9224434979833511772202) (lf 30238650343447)) (node (lf 101716973625493) (lf 7600896314765679738910) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1157506477624295438) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 9224047654872394416142) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572614550798358) (lf 7600959357463881646096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 67623924949019) (lf 9372026945722454507560) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846119123) (lf 1157532867514368038) (lf 16846119123) (lf 16846119123)) (node (lf 9445872513900345131228) (lf 107762072190996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789194545579406164104) (lf 7896134288639582126104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1056825) (lf 9371864823832450269238) (lf 1056825) (lf 1056825)) (node (lf 2105553) (lf 1157559260625666158) (lf 2105553) (lf 2105553)) (node (lf 3375385) (lf 134150485868566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 44531361898509) (lf 3277139) (lf 97867675353126) (lf 44531361898509)) (node (lf 3288719405) (lf 7896134290838605381660) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 9372081014206750490710) (lf 14966972559) (lf 14966972559)) (node (lf 17114718383) (lf 9224047653772882788364) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386419859607) (lf 3391869) (lf 8707809056576439468082) (lf 963870386419859607)) (node (lf 65425170161715) (lf 8043708244528061857822) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426915254355) (lf 1157516373631746068) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319069) (lf 9372062961325334003728) (lf 1319069) (lf 1319069)) (node (lf 1126004372998078634) (lf 9298276000423524368428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853149) (lf 1157559256062263338) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 9224416953340374351892) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11678351531) (lf 6715326497336932417564) (lf 11678351531) (lf 11678351531)) (node (lf 2105521) (lf 8043708259921224646714) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098120) (lf 9076437670186895654920) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408159) (lf 9003083047152732979222) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p42246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c5175243944e0e4453252418f2214942c685c4a473128491c5223a44604f291fc3ed0b9a05ba91ec5c50ee2242c44a51a1873e05fc8d0499b80ca018c4cd523b852608ea91cc411086548de29d84f4a46b126c2d192310bc610f4666c53b08311aa63cd84a70d51332e6658ccd080548ce3cd86a8a46315e42bd8418937f268c03089bea2db214c1f14aef8bca45b40f9466f8d1219ba55ccaef00ca018c55c4aef95de01845cb522f83be17ac0f45217a42e0f8a916c19303d148ae1808f40a4531ec4450522783560c7a912c7ab11cd488e2e287f31202225a910c9011055487e0bf8589009e051290ec901110d22763d7889d0b89486e2b9863b042611544178877913e21da90cc82d1196241290bc85112172434485521592022102909c5410e314846094920f90fa1fae46d87eaa15b0d7c856520d86de482e18982b8a41313bc17752078c321c6a902c29b073a064c11a5203827a0b3c3fa920191d2210a8ffc193073a0bba8fec39d0536100a08ac181022905a60be8168a3f7161c3b351f9877e0dd28fbc2df23eb07240cd4d03917e2092680cd011a06100a8f9c1810a8604628f8c181023147be0be83c302d123e63f7889311f114161c991ea8a03141428085c4909b243442651ed86e6080a3bac78d0ee947ae3c7857707c604f442991e992021fca8f3c3e31192232c42b51e5920223128f1c87d23c3236c47a51df843a0142447c90d111d477644086b90f4a23528edc821116b23c445a51d38f3a22d431e51d185d606728e6c8a50bc91f6e45f87daa39717542e6840107da1584057816ca3471e6c3cb879517762ed431a8ba0a30317542e680b10ac145fe2ef840107fe01340505173848a07da408d1a51021458e0a481289aef1e6c3cc8d768f4f1e9c41451618f4e219a32dc65b1b3702b48b4465b87da196c3cd87970f2a0fd46cd86850e720dd413491b49b37196c24091b49aef17ec2fe8c768cb71e5c3ca865b0e6d35ce411818d0f4220226a7c4c723b1331e3d3880e96ff18948bd465b8abe1e5c3ca8739069e196c1b98b7f1b8e35dc312917298c71e6c3cb91c49897118420c4b7f8f2e1e5439c865b06e60d3c2ea855f0a921e6c3cc85db08020ffc1fa8b7f0d861b148c582dd09820aec0a184f3080a312c6a782350c9e0dcc8b08c631a9a12cc6638d7b10f208346acc79d100a06426a7c79b0f2e0ffc1fa84610c9a08dc02b4c63869e458c41187a110fa12ca625cd7d1ab64734310918104122f3e0c88bb9a34a20825bfc34f0a922dfc6ef8d7d177212cc43c887f0f3a1e8c42f88a90bca18848e58dd69773130426391cd1b3a18842f28419114e11848bf4b7f869e2dfc8b88d7e96ff0d3c2a48b7f22c2179445388a90f421e8c411887f0966132c8b180a91a052dfe3cd879707fe0fd4326864f08ce112422f8235030a2dfc3128d73098e2ede2598b81881e462443c4b7f8bca229c45487a10f46208c43f8d4f098e12ca4bec79b0f2e474232dc65b1b091f4647887d08cb7157c2a487970f2a1ce41a7865b12fa369a4bfc12d024d25f63cc879712fa12cc26086c31b7525f63cc879711021e9441e82ad05761b146dd465b8cb636da359c6af0d5a199615691c10965197644988808cb70a9c1fa83ed06ea369c3558549033e1e6c3cc87970f2a0ffc1fd897d107620f43d187a51152220425984c70bca18743328b7f190e322c32d865d0d6631945dc8bcf087a07e413c806d05de193462691a3170225fc01e8cd496ff199430e84c10f361e5c3ca86ad1912196c5bf8c668ccb1874260879b0f2e19643328bb70d5a2dfc62f4bb789821e6c3cc879718ba2dfe21e864d0832366a4bec2a707ea0fb41ba834f0a92067c3cd87990f2e1e541ff82ad2336474c8ed91dd190a322c330865f176e318c0fc827900da10f43278b7f12fa312c01e863919aa468c6ac51dd8d6247628ebd1d70bc9476e35991d98bca12cc8ebc8a923ab22fc43f51d385761e6c3cc87970f2a18748eb91d90cb619748e991d51771474e15d879b0f2e1e543578c67177610f40fc864d23a547663cd87990f2e1e5464386af1911475e30e82bb0f361e5c32c866723ae1abc8ea8bb2a3af0aec3cd87990f2e2ec48eac1f90c9e474e0ce8d58a3a3087c3274d4f8f361e5c326864f08be08146a7821f1ae6473e12381f2a39b1e6c3cb8dd7238a36728e5c79b0f2e1934224845f1b3a131c20751c98c4a471e1ad9192a38b117c32651c3896a0abc8e0c881112620f28dfc1b9031d46f618191938bca464c15751bb817634428dcc79b0f32177c2ed84330c3546de09680c2a36b002467451b3860234ca8d8c4dd0d8546be18182aea35b22a42f251ab858a466c8d4c191234f20d48d2c8f11009468e2ea840107ea08740ce80572343032c0a1519fa33646768c985e4a3370b1415647bb91e21eea8ccc2c7232f17948cac2ad232722a48c8c8bf1075463e8b781f4a31b1b545dc518b8f321e5c16d86c4a2e318948b8518991e2217a8c3c09300e946160da81a8a30704b40235181a2c607d41048d5aa2ff335c3d0820b22fb208c0fa517b8bca45b40fb517991b6208a8bbc7a122eb229c2f251739b8e35dc8b8d16322df17948b6c82322d7236c453516980163492409c8f31025459e12391658c4a07da8b1c24703ed458630e86251af5457e2ef85db0861) (ReplayFast.packedGroup 6 0x2cbc9328caf087607a431b863516ca2f7c0c9841117821b2c3578cb4a4cb1e543cd8bef0f322fc45f585f9165e17d43cb8bf324ea00ac01489cb12b605e424b926517be15cc31a926b006e02443e387a910e61154202915ea4d71e543cd8bef0f2e2fcc31a80d10baa10041fa8cd5007649ea932c7950f362fbc3cc8bf117d617e4597802912b600ac4e5927724ea03442ef85d508020fd49328473082249e49358b65007249ee0a28a52a4d71e543cd8bef0f322fc42fc8b2f01a21e5c1ff83f5047e49ac0c986caa4f31e5c3ca8bf30f322fc45f286ad01a21e6c5f783ff07ea335466d86370d962d940c9823ea4cb1e543cd8bef092e1e645f8853102f2175420083f5006e02443e487cb0f561eb43f188571136042408380b502b649860a18a5282b7036c3cb879517e61e2c2e6840107da15dc1c985c507c6056c0b68ad897d703443ca879917e21e6c5f7879717e6177c2ed85d524f218dc31a8b6517be49f493d926508e600dc026804f12b6294c0bd82910aee0e4c0c487c70f521fcc09d813d016a4984279852509722faa93ec7950f322fc42ed840107f60ce493b91f19396046c05391f0a4f71e543cc8bf117ca1e5c5f986ad24f61b0c65a527b8f2a1e645f88be50a521e5c5f986ad0f161c0c47587ad1036239c3d587c90f362fbc93c863517be18dc5b280d10bbe17541ff83f524ea0624239823f085a06146e881c50d96064c5974189806e01344ad817b031149e60688db2a4ef0cdc19c8b2f0056272a93ac28f05222cbc014895aa4cb03443ca879b17de1e5c5f9841117be18d4657842d1b99498606887950f322fc43cd8bef0f2e2fcc3c585df0bb6175420083f5016a13ec0a186ab14a61c0c2e1812d11ce18dc31a87ab16ca2f7c3e48473009a256c6f4c2910313125c04840d18f2a1e645f8879b0f2e176c2ea864d03120344294852d0a622f945ee89cb082213c427980d50d8903460c4879b0f2e19343ca879917e22fcc2ed85d501a21aac3568be508be13c2068cde9016a498431487950f322fc43cd8bef0f2e2fcc3c585df08020ffc0688a5302ee15dc1c985c30ea20f7419b833911fe241c59789cb0f521ebc46287f90d2604f42498497006e2f744ad802b014903466f480b50f361e5c326864f24c218a43ca879917e22fbc3c592650e06239447388ed0f521eac3d788ff118e1f9c06889cb02f204240078da312b649ce14884970d2503463cb879517e61e2c06980d117ca2f042b79271871a1d42932c3390666272c0688bc09bd306243cd87970c9a193c3ca85d508020fd46ac8de924b7294c02781469bd3498431487950f322fc43cd8bef0f2e2fcc3c585db08020fec2bb83930ea2170c47f83dd066e0ce43d48b2f1396231408d86930056124c5ee4d598f2a1e645f8879717e6176c2ea86ab0d5a13d45f245c3872615dc381875111ca138648088fe83131e6c3cb864d0c9e498431487950f322fc45f78bf30f16175420083f503122cbc19b828f09c202d42e18d590e06239447387a90f5623fc46386930b76125c3a8895b072601349324d598f2a1e645f885250a522fac25c8be48b87138405a879b0f2e19343ca879917e22fcc2ed85d50d561ab45f2845f09f513863ca879917e206245978337095a1e6c3cb864d0c9e49845f9878b0bb610041fd8d5917ca13846f4925b0e061abc5e085c324e2368c4ad801d1396035408d4da38bbe10041ff8da2a4e3327465684df2371170e3ca879b17de0a3c3cc8bf1066e4984314878b001e071440c881b0f561eb446387e50d26170c249849702122f744ad80271395496e3c587970f2a2fcc3cc8bf124c212b40c48b2f066e35642708be50f362fbc147864d0c52177c2ed85bd0a5a1a4c5ee88c708221eac40c81c5001e10ca6f4c7950f362fbc147879917e20cdc3cb864d0c9e4984314878b0bbe10041ff88e711d61eac3d688c710361a4c0e28497001e256c6d1c04d0149356635685290ade1c0c268921d11c913860c4879b0f2e1934224864f040a49843ca879917e22fcc5f28d591a1a138426f8dd11b321abc6cec7a5081d35663ca8be50f322fc4224879717e61e6c2f585e70c36106c2088d5905761abc3628d6b1bbe196c6f4862324b535664078d5f1b3a196c6d1862310cb17946ac88a2901f10243d2c867198e06420c4c79b0f2e1934224864f040a1e640da880f0d861b1426084dd0576064c6aa8189101a1e94432840f1b2d49a6406916191262192407c7950f361e5c32783fb24d249c20c5cd571b32062c4079161081d49a63ca879917e21e5c9348bf2a4e32f0405891fea4df104421852698d5e36ea930c7950f362fbc3cc8bf10bee2f743cb92610c9a49a4208926aa4db23a4481526b8f2e1e545f9879917e22f943568dbaa4d31e543cd8bef0f322fc42fb8bdd0bea457a933c7b10fd149960a38a52a4c31e543cd8bef0f322fc42fb8bdd0bea177c2ed92610861498e0c981e0a4c31e6c3cb864d0f2a2fbc3cc8bf10bee2f7420886c2a4bf344c37b8d0ca4bb15dc09e525b9b3e102c92cc5e510be495e47888a2a4ab1e6c3cb864ea4a7175420083f5028949461fa83ed0cb60de26bdcd7b1bae091c6b4524fa2f221f2926c2c90321492e3cd87970c9949263ca85ad0bc5491e2bf8144a48b185438d522f832648ba921c29b0326077a517d243070e)) (q (ReplayFast.packedGroup 6 0x29244b44d599ab235a26ccc7990f2e0aec36287950f2e313c3cc8c4d06660e3435782bb17be06143c58d99059621043d488e50e0614b46128611033536665ef87990f2a31343cb8c4f0d5e35fe15383fb07da17ac2f48d6b1bce35661908bef860603425efc3f524960ffc3ca879b18921e5c6278dcd0c6e2dac11d862b0f3231345ef8dd10d5e1d0c5f78dd497e320ec43f82ab0da612c25f7c7970f2a1ce41a783730bca46546c44bdfa4961e543cd8c490f2e313c6e6862b0f32462c6c486c50d860aec2608bdf1b8a13746cc8beba4b2103a5f2c8a30bc92f7e3cb87950bca22a43d1883b10fe0ab4259834f0e4e1ce46ea4bdd9bbe35fc3ca83ff07da09cc6b5824717412f06205926903192d963cc8795189a1e5c62783fb07ea1aac35786ad178e311417b80b501ae035453e89db02ee15dc1c9813d0a620ce40848ad98fe624043f04a538f5a2322524c12b040a18dc01c805919a9256e381842311d6232c436418b8f321e5c3624189817602e4524415b80d22eea068c79b0f321e5c3ca878b0bb617545f98bef17e22fac5ee84930a5a17dc5f2818b1ab2272c0bc833903122d9414586370d26231c3d587e310d603440848da30845034606880370f2a35644e58beb17ba177c20083ff001e007c052895a81a31e543cd8bef17d62f74249879917e217dc3cb8bf303122d9431b878b05161a4c46487ad1136215c46387ab0fc623143d4882b031603446ec86af17820e446ac89cb067205e45f2852d07f60fd4109818505ee02d406b810502b6294a0c4c79503162f943cd8bef0f322fc45f58bdd0bee03443cb8bf307f60fd456c86af178206245ef86351b9a49f406782f6a4fb1e6c3cc81930c35368e2028b2f816a13ea0c4c7950f322fc46ac89cb067205e45f58bdd0a5a1e6c5f784931b462cbc027804d14a6256c14881890f921f2c3d587ad0fc6215c44d815b020d2cbe6d187950f322fc43cb8bf315b21abc5e08d5913960ce43cd8bef17d62f742fb852d092603442ef85d507fe0fd4239823f080a06140c98423165e21c414781c50f62207a56cc7950f322fc46ac89cb0672062c3cd8bef17d62f742fb852d092603443cb8bf30f16177c2ea8dd90e0618d44758bdf0f5a21b46d1842315b210142394da38f2a35644e58beb17ba003c00f8da312b535660c58dbb03162f943ca879917e21e5c5f983fb07ea1abc5e080d51ab249e605882f0a4ef076c0cc418b97ca1e543cd8bef0f322fc45f58bdd0bee124c3cb8bf30f16175420083f50d561b140c58b65051618dc1c88693118a1ea447f87510aee294c935c0d70285062e0c587990f2e1e6c5f586c50bd6186c3558be501a21e541ff83fb07ea490c0c9800f047e2b644e580d524c3496c1764ad9806e1e543cd8bef0f322fc45f58bdd0bee14b4249878b06721c0c47387ab15b205e43e48a530092256c148809095b300dc3ca879b17de1e645f88beb17ba17dc296879717e61e2c2e18ad90c6a256c0268bdea4b7176c20083fb015a045a0c5c6ab17ca13043ca879b17de1e645f88beb17ba17dc29680d10f2e2fcc2ef85d51b9a18dc31a8b6517be496c2398037009a013c4ad8a5315b20cdc1998b2f1782064c0c5525b8f2a1e6c5f7879717e603443cc8bf117d62f742fb8dcd0c6a2f7c31b8b650d562f9429685db08020fec1fa84ef24b600dc026804f12b6294c56c86c5066e0ce459789cb0326045c05682eca4b71e543cd8bef0f322fc45f58bdd0bee34342ea840107ea334c0a38a53237304b46a04be58f2a1e645f8879717e62f94356927b1b752fae06887950f322fc43cd8bef0f2e2fcc8dc8bdf0c6a2fac5f286ad24c12fae2ef8beb001e176c21c85f524b610143ca879b17de46e45ef848f0f2e2fcc31a85730f322fc43c583fb07ea49ac01b845510e621d43d487ad118a241434983db05160a3c3a88b65165e1aac3578bc1019e064c17b526b8f2a46e45ef8beb001e177c20083ff014a49ac4ad525b97d6003c8f8c5db0bbe10ca8dccbeb001e177c2ed925b23e210448dc843aa3e31e543cd8bef24b62cbc5f5800f0f2e2fcc2ed840107f649dc31b8b651b46256c00e91f0a4ef1e5c3ca8bf30f322fc45f286ad01a2498693d8dd8a4b72fac00780d10f2a1e643cb85df0bb6175420083ff07f60fd492d92771bb249e42fa843b03d210445f286cb05d6343c08d89cb0172498293dc7990f2e1b0a93cc0d124b618446e652778f2a1e645f8879717e6176c2ea86ab0d5a1abc5f28bc124eb104406784faa4b72fac00780d10f2a1e645f8879b17de1e5c5f985df0bb6175431b927d16ca368c4ad925b08e610ec01b804f0bea294c93a8be524ee2b6435586af09f6033c5e0527797d6003c3ca879917e2176c20083fb0a62272c064811a95b31e5c3ca8bf3072615dc3cd8bef092e0a440bd879917e21e2c2008ad8a4eb1e5c3ca8bf3072615dc3cd8bef092e0a440bd879917e21e2c20086ad0a522b6638188e511ce1ea43d587f30f92226409d808d0b8a054c02d923f15b1496e3ca879b17de1e5c5f9863716ca49f45f5800f0f322fc43c585db0baa10041fd83f5080a10445f286ad0a5215bc93a85f50e0623943d4888709a602d408d89cb0172496a93acbeb001e49962ef85db08712fae06887950f322fc43cd8bef0f2e2fcc2ef85db07fe0fec5f585f50bf2) (q (ReplayFast.packedGroup 6 0x2bec0a6850514fa01240628969005a276c00e8cac8c571e643ca8c4d0f3631241658b430bf236240698d5707f60fd468682ed0c55040e3cc8795189a1e6c62482cb168617e4069924b03420fd41ff823f0baa173420083ed015202b492d8d0d02863504694816d13b6014c0818afb10be32b2165c0d3249606841fa83ff047e1e543cc8c4d0f3631242e6840107f60fb40f482cb184a17dc6a087a11b1202a4056925b1a5205b40178afb10bf024c0a58cee8f431e643ca8c4d0f3631240d080d307fe0fec0f482cb184a17dc64984930a5a492c1fa823f006e1e5c627878b0b9a10041f682a70f420bb406380b5019e032c053802f188a29f4694816d012615c41c9922315f6056467747a181a6492c1fa83ff034208fc01b83fb03d2003c5b287990f2a31343cd8c49059630942fb8dd11926355c2968797189e1e2c5e386cb071a0ccc16187031a1a239406687a914fa1fcc92e462b85862f1a165d24b07ea0ffc069823f0f2a00dc0078799189a1e6c62485d5080200a4015896900a6276c0bd8291092e024429883390f921eac3f18109049b02d40a141a181a6492c3ca8799189a1e5c627879b1892175420083ff07f60fd45b586371b9a17dc2fc8c25168607a40148969149229f402a814481a7034c0cc879501a62d0c12683ff07f60fb410e82cb231618ac2f585e70bd209cc1908ba101a206846b1462b8596462c126821d0f321e54626879b1892034c5a185f90f2e0fd41f6862b06ea1ce2315cd891af21e541fa83ed1baa0ddc1ae8bfc8597093410e82050f321e54626879b1892034c5a185f924961e5c627862b059635e46e686210e8637543cb87950e7217941a788a70f4245f2165c7950f3231343cb8c4f0c561ab462282cb049a08743cd8c4901a62d0c1478337006e492c1ff83fb07da17ac2f385e904e62e846bd874710be02d416c80d7064229f40688177076647aa42fc2cb1087176c2ea83fb07ea205e178879d816213d2315c24d043a1e643ca8c4d0f3631240698b430bf237442f585e717b90b2e0cd80d3849a00dc0c287950f3231343cb8c4f0f3631243c580d3184a14b424985f70c562dac0c98bc70d5e0e34199870311ca1ea442082cb031635fc6e8462b851618dc1c882130d26479441540d3849a00dc0c287950f2e313c3cd8c4901a6003c014896902f60a4424b80910f8e1ea4415862b178e064c5b586370722084a315c79501a600ac4ed802912d21e646268797189e1abc31540d3849a1e543cc8c4d0f2e313c2ea840107ea034c35786ad178e31140c9926b00ad034e1268037030a1e643ca8c4d0f2e313c2ed840107f6034c4b4879d14fa015c2bb839303262f1c1998843016a02dc40b484382ee480a3cec401049a492c3ca8797189e1e6c62485d507ea01245b586371bb21e740ce40d3849a492c3ca8797189e1e6c62485d508020fd403d80d303262dac02c86371bb21e76175814281a71e6c3ca8c49092e0a440bd824d006e06143cc8c4d0f2e313c3c585db08020fec5e3838d066618ac4ed811b016a0b3c42088430f521eac3e388530fea02341f180d324ba29f2069c05b0f321e5c3ca840101a648fc3658afb02a23512315c7950baa10041fa862b016a02dc0a18a7c8c571e643ca8c4d0a620ccc3cb8c4f071a1e6c6248497052205ec1268037030a1e2c2e6840107da0b3c42087a90f8e1f84429808d020a0f8c02d80db02ae05c457d424d830a1e643ca8c4d0f2e313c3cd8c490bbe176c2ea840107ea09342fa85f70bf230945a1840912d218ac0bd879d03262f1c1c6885f028e29f421c8333001e00ac4ed8531016e042416792150fc1217e3cc8795189a0ccc3cb8c4f071a1e6c62485f9168617dc61280b5059e21043d487e110be003c01589db0a62042242fc5f524c91e7631587950f3231343cd8c49049a17dc61285f9168610244b4924b0f2e313c2ea840107ea2dac31b8cd51bb200e453e91d1028d18ae3ca8799189a1e6c624824d0bee30942fc8b43081225a49258797189e175420083f50d5e1ab45e38c4503262dac5248a7d01ae051a204c5df08020ffc01480a4849b492c3cc8795189a1e5c627879b1892175420083f51b322f1c463824d0326368c5b58a7d0c6e051c6ec80d70d5a3112126c8c717be17ac3ca8d99178e492c3cc8c4d0f2e313c3cd8c490bbe176c2ea840107fe0fec5a1861b083617a412686ad188a102427d842d014a046c4b489db003a3284657865b0e8632ea204c3fb07da0b6419080d11aba10246b483031bb51026356862b0e86179445188a90f3a1e8c42f84091bbe357c6b684df17e235926efc3030cb637b26aecd8b1aba1d0c32d8d92849b2f7c3cd87990bce1e546268b43066e186c46385eb1b322f1c0c28d7f049a0b646c748c797be17ac3ca8d99178e06143cc8c4d0f36175420083f50d560bac0a38a7d1b462d0c30d85e7066e09363ca8797189e0fd42ea8401028e29f41c9857702ee176c1fd8ddf12d20934007801d102f046c4ed424d8f361e546248497051e1e5c627878b07fe0fb40e2881710321ea43d588ff0f9221544638751011e0f8c348805b049a09e48d14ddf8f361e54624828f0f3231343c585df08020ffc052800f004e07144ed881b0a621eb447587029b471e546cc8bc717be492c3cb8c4f0f3631242ef840107fe064c0ed8b6b014a) (ReplayFast.packedGroup 6 0xfd41778185041e03f458b8c9513e21e5c64480cf18e615bc6b581ed1b152d0e1fd83ed0646034406f8d311a521bdc6994afb97e2083a463c7990f2e231c361420f8f2a1e6c0e083fb07ea0bb417881850bd6072c0c98b7d1b3207b410748538f2a1e643cd8c870bb61734699851715f520ae3cc87972361083e3ca879b01fa2c5c64a89f101a2037c0e08799190e1e5c2ed85cd0be21b0c26e851318f603fc5a141ed8f2e1e543cd8c89072203f458b81c10f32321c64a89f1067205e401b878b07ea0fb40d58bb5077209fc1f188530f5220ac10781eb03da0dd460e4d998f2a1e6c2ef85db08762f7c61d4d6d87c6041c42a8d4791d21f8a07ec0fd15b3173420083ed015a05b207ec3fb07da03f442380fb0645211e2f881c081fb03f4068430b954615dc05b8d5915b204120c4c85507c503f63ca87990f36321c2e6840107da06243698c7b01fa05b20c4c5cd08020fb40b680db0382067c3ca87990f36321c64a89f1067214c43cb8c890f16175420083f507da029c0c481430d562a8c37f85770726238c47287b50f52211c47f830b0e9a0eac38e8d1b86f230720e0c79b0f2a1e646438d1b015a070458b80fb01fa034463d86f30da6351c6b68d910cb649446f68d5d86be30720e0c7970f2a1e6c64483f51a36175420080a702862a8c1c98c9513e2062435580ad01b61e6464383390a6205e43c583ff07f60fb46cc87a90fc2214c47281070e061bfc00785f50d9a079c1908b5f01a207046ae4d998f2e1e543cd8c8907ea346c2ea8401014e050c55183930aee32544f881890d5602bc0bc80370f1617343f988ff02761d3408f871d1b1f158464041898f2e1e543cd8c890f32321c2ed85d508020fec1fa80a7015a02bc17884f502862f3463981890d5e344268dc7950f3632544f885cd08020fec1fa83ed1a36363c6e58dcd1baa36641784dd58f361e643cb87950bb617341fd83ed23160c7c36180d101ca31ec25c85149b9b363c3cd87990f2e1e545e686c50f2e1e543cd8c890f32321c35785d508020fd46e64dcb8f2a1e6c64a89f11a36363c3cb8c890f32321c2ea840107ea368c5e686af1b96373668880b702862a8a6e5cc951a361e543cd89f11b1e062c6d1c79b0f2a173420083fb07ea0fb41768d99856603440b680df162d363e3cd87950b9a10041fd83ed015205b418f8b171b17037c0684d8987f60fd417780a905ed346e8b48d1a9aff104427d4d7b82f204240488d798fc623a43e4488b8f5e222a6b5c0b50f2a1e643cd8c87192a27c419c853102f200dc3cb8c891a62041435686af0fc231cc5e687a901ae1fcc6ac8aa2992b1acc64a484b8f2e1e543cd8c890f32321c35686af18e603545e646b381b61e6c3ca879719121e64643878b01e235ac07a80f3015a02bc58b8aa318f6034437985250da60cb41da8d471b96364408f811d0d66307437f925111de0c2c3d8884a9ad7175420083f5018a050a64ac03708020fec2ed8117016a1e5c3ca879b19121e64643878b0baa17341f680ab0192031c062816d18e62f343658aa3162e15bc356838d192a35646a287f9023e1ebc64089070ac21c743a64d6991da359644f87e69abf358c6ba82471b6d35761da83e29ab30e4c09e4d578d5e49c25efcbdf1b2d14166c78d6b07f60fb42828d3096cb1ebc0bc87e70211141618f850496831e6c3ca8b410bee2d925a0c79b0f2a2d0461d4d4387fe0fec9164d41995e2252687c5c519771f8c47488988f5b1eb43e54caf921a1ff2650c5db0b9a02ac0538514992749b44444c4d82122b6409e4c49906e236647988d897e32fc493d4c4786be464a612c1cb03352ff625891c105552fc6067818a97bf329c20f8daa949336cc3cd87970f2a30fc31a8c3a82071e6c3cb8795020629246444bdd8f321e5c16e86c4978f49a42064ba19b16376c1fd83ed1ab12dae052897a96cb17f45af4b418bf22d024f9c9f30da627b257dc6d318f529f63cc87970f2a322c3698c7e949318e45c141038f361e5408149db8bee36aa4b4c79b0f32186c3ca8c8713e22d7c61d85fd004632b237ecd91236635b2081c6350c762df2069c0d3016a29244b486ab059600dc08185f50f321e546268797189e1e2c2ed85cd08020fb405580a702da2bec0ba80cb14fa15dc1c9813d0fe61ea447287030dfa14943668517188d032e3cc8797019a032c36540d3820625a406987950f2e1e6462685db0b9a10041fd83f507da17a436282ed0566496c05680b101a2276c0b6851515f6311c06f8b438da634ca524c0d30f2a1e6462683fb07ea0ce4199832d13b62f1c06880c705660bb24b4c969015229244b480d30f2a1e5c6278799189a176c2ea83fb07ea0bdc92d84f5178e276c62286af2375292605889698f2a034c1fd83f505de2f1c3cc8c4d0f2e313c35781031afe363a463c3fb07ea4824176485f885a10523d0c40f0c5749a40c7450586020342165c0d324961e6c3ca8c490f2e313c1fa83ff047e2dac31b81030b9a10041f6925314fa0b2c05380a91a8605b457d811d17fa49442f58d6885971e549298a7d24961e6c6248797189e0fd41ff80d3047e2dac31b8cd51a1e04b46a141a18f621f3a081c7990f2a31343cd8c4905962d0c2fc8c93051e0cdc92583f507fe034c0d0823f006e1e5c62785cd08020fb4081862b016a029c6a08d2902da)))) (q (q (ReplayFast.packedGroup 6 0x175461d852d01ea31cc35687510c52105c23980d3080e040c6cf84d30d96064c0f640f58f2a1e6c07a81ed02ba2f3405b830b93e210041fd80b50bb61acc08b41ed81961e6c3ca8799190e2d0430d91b919a5057607a80b500fe1ea447f87970f2a1e6c64483930aee032c3c585df0baa0fd41f6819310861aac8c5874d0ea21c743148103059611cc26e815d03170de4100415d8e3a1e5c3ca879b191217542e683f507da0ddc60e87271b1d03d6041818500fe1ea442087970f2a1e6c64483930f32321c07a8bcd02ba1aac0c581db0383033c3cc87950bb617541fd83f519f60bc427a88470a220c64379418b8f361e640198b410c360354686415d8f2a1e6c3cb8c8900fe1ea43cc8c87072621040c280f5179a057493e81931682033c686415d8f2e1e543cd8c89072601fc3d488ff0aee1e2c3a880830f32321c420818501ea2f340bb87f31ab20ffc1fd83f507da2df410581990396033c67f8cfb1a0202b4928820081eb1abc19982ce810701fc3d487f30f2e1e543cd8c890aee05dc0658799190e177c20083ff014a25ec07a8c7303821aac3578bcd02ba356401c8b7d0326020c61d896901aa062a041c7950f3601fc3d480f5010631ca0aec79b0f2a03d463985df07fe100406580a512f621cc3f98797191215dc2ed85d507f602d40ae811b09f627c4202841101a600ec24881ed08a907063cd879500fe1ea407a8c7311fe1fcc3cb8c89072615dc3c5874d0ea218a40e0808302b907b60818c9b032600745af415d8f2a1e6c20083fb0bb602d408d89f1016e2f342ef83ff019602944bd8c3b12d205740c9803916f9070638e87950f36177c1ff8401019602944bd879719120e4c2bb81770baa17346ac813900760b2c23984111876062c27784df0ac237242a78c8083171e543cd85df07fe100406580a512f6176c1fd811b193a007c4f840f58f2a1e6c2ef83ff0802032c052897b11fe221c3f9879719120e4c2bb81770f32321c3c585d50d5a14a43a8862901ea3564269803b080a11cc16540f58f361e542ed840107f602d405c80f482bb1e543cd85df07fe100406580a512f61e5c64483930aee05dc2ed83fb027a326c05a801f01eb046c4f840838f2a1e6c2ef83ff0802032c052897b00fe1ea44398797191215dc8f884050822034c01d849108a101fe3cb87950f3632241c9817701961e64643878b0bbe176c2ea840107fe1f84472818b179a01fc4f885310672041c082800f016a02e40528c7312f6007400f8b5f187603d40c2819316fa00e40ae843b010613ea0aec289080a10440698491243503d63c583ff07f60fd417b81e901071aac2fa870280ff1e543cd818b179a1e643cb85db08020fec03f8117109603543618d3080ff239406587950f321e6c643878b0bbe10041ff80f518f6149403f897b014a07b40858025004e2d7c30d833719a63434380812d02b901fe3ca87990f36321c07a8c7b0a4a062c5e688e5112e1ffc3cb8c890aee05dc065878b061607041ea8337065a2d7c068885301ee042c58b85990b8a0584041807f193507063ca879b03162f3407a8c7b018e23941fd87950f321e6c64385250f160fd492d81c105e21aac37f485388020fec2ed811b001e1e543cc879b190e149444b87c70f2e32242bb81770f1600ac61d84950b8a023c2cc805b247e2c5a185c79b0f2a0fec1fa83dd051a0a245af8b7d032649843ca87990f36321c3c5884b02161c0c2fa8d4283171f843ca879b0f32321c07e89f1031614942948c7b18e6176c20083fb01ea032408b418b8f2a1e6c3cc8c870fc203f44f883330f2e322435788e50f16176c20083fb0dfe062c05a81c1022d07b601280271681057644b87ff0f2e1e543cd8c890aee05dc0658799190e1e2c2ef840107fe1b4c06880f7162e16642e2815d00b601fc050897a83831e543cc879b03da321a0c5c7950f321e6c643879719121abc15d81c1031634420f6c0f501e631ec36980d083831e5c3ca879b19121e6464386af014e2fc469840fd866605dc29880b70209032e3cb87950f3632243cc8c87006e32544f881790a620ce40f68bcd01fa0c2c2ea840107ea050c07e87970f2a1e6c6448799190e07b45e686af014e032c69840fd8f2e1e543cd8c890f32321c0f68bcd0d5e03f458b8c9513e20ce429880370f160fec1f680db01be03440e083230d9a1bfc47287a90fe6231c4298aa2918f05e42bb80b71ab1214e3ca87990f36321c64a89f1067214c43c58797191207b45e686af01b603f458b80df01a20fec1f681c106461b3437f88e50f5223fc420838d0baa10041fa8143016a0b3406580cd1a8a31cc2b7874d0e3a0d7c68d41c18f361e5464a89f101fa2c5c0708c7b01b607042ed85cd0be2083e058851683db1e543cd820f192a27c40f681c10be2231c8c580ad01620acc6d1885301a1231e0f687950f3603f458b8c9513e2231c05682b31b1634c2463c1ed041e1e543cd879719121e6464385db0baa1ab43ce8c72908f497c688420f815207b60e085eb03da177c10785db108e10e240dc8cb1035211e5a181ed192a00b44238093118e07b40e085df0b9a06648bf85ef0906110a5a1c1ed22be083a57dc1791899211e3ca879b01fa2c5c3cc8c87192a27c41fd83f505e2029c4238b42841f3254019896883db083c05387950f360fec57d91ff16fa) (q (ReplayFast.packedGroup 6 0x2d8c4fa890d113e23a401281170ffa23b43e4898101b603e407b86fb012231fc58c812d0a06057a429c07f0f2e1e543cc8c8b0bee10042ef85db07fe0fec08d8cad13ea008c00f8b631302350c052846100ad14063ca8797154a177c2ed84390f2e1e543cc8c8b0a02142619b833916c600ac4fa4501801e20ac5f886ab0f2e1e543cc8c8b00fe1e2c2ed85cd10a627d429885010bf22d8c01489810522125c43f86ff0d9a144c63f8509189e104463a80b91a1114260bb8575007602443e787cb10ba232c45087e50b8a1424083487f80fe125c14887970f2a1e64645853102ee239c47688e9113e1f243f38091021200ec05c8c4f082231d2280c7970f2a1e64645885313ea14c4007882b02ee2fc4355807f0f16176c2e68d0d1b8a1c0c05c88e711da31d4474889f082222643f38c4f020e123c2ba80db0a02145463f48538f2e1e543cc8c8b00fe00ac5b185f91b55212e24985f70a5a256a421c7990f2e210615d86c4902f0c8c3fc48038f32322c03f85df0bb610c44ed8c3e8fff13bc20b47f98a222fca3f9c0a70f691fc605580a702da2c642f487b58f2e1e543cc8c8b0bb617341fd83ed0a2e0c8c63f80d10da603ac69947b184c201e23d7c5771ab21e7c3a841ed8f361e5c0f680d28f5701fc3cb87950c6e00e455245118f2e1e5453e851118fd1ea626086c28f4705e419c8531020a35a438141398aee0e4c3a881390f3f241c359c89f0ff115463cc879513e514460728d3285970b2c54f8a6702462852165c2cb15da047c60d44df882211ca204c40909be0d7c1b08d7089bf36041ad8d92889b1ec440144099a6e35241ae8d38863317e419b830ba3ce1a4a165c121023a2c52065c36103e901fe1fa80cb0baa10043ca879b00fe051455141ed8caa040c66a415d87fe0fd40c9924b047d03d619683b307c5020e1fd83ed063e17c4191407f80fe036c065879b0f2e1e542e6840107da05b458b80831902047c2c98cc501ea27c406f80d102ba02dc5e681ed0e6e35220f6c7970f2a1e6c64483f507da1c743938c1d05620de20aec7950f321e6c64383390a621e5c64483930aee05dc065878b0bbe10041ff81390fe61ea43f0889702121714007808716d503d63ca879b07da173403f80db080205b458b8593023e1e5c64483930aee05dc2ed83fb07ea045c05a884b027235143f887b51122154438e8727183a2f741bc408380fe036c3ca879b0bb610041fd808301ea27c408b884b17e2351207ac0830f2a1e6c1f685cd00fe036c200816d162e1e5c6448799190e175407080df18f6034407a815d18e612dc39c856082bb0ce429883930aee05dc3cc87970f160fec1f684c10d5a02e46a2813919fa1b2c16e87f302ba0c8a07ac07f0f2a1e6c1f685cd01b610040b68b1701be03843cc8c870a62020c2a4879719120e4c2bb8177069e03d463986ad0172351409c8cfd0d960b743fa8d390f56470c44484d081eb1e543cd83ed0b9a01fc06d840102da2c5c2ed80e101be31ec06884b70de2145a041c7950f360fb42e6807f01b610040b68b17023a30740a7879719120e4c2bb8799190e1e2c2ed83f501060de438e855f016602d407a8c73019e03245e689f10d5e0ccc29880e10e9a31ec47f851702bb1ea436688e50dfd03d63cb87950f3632241c9857702ee032c3cc8c870f16177c20083ff0d5a14a43a688ff1206241c3d487ab0f5e1f8444b88890ff217142698d59089a0b2c21e8c610916121c4bd8c3b014a1024013800f16be27c419b81088107036c3cd87950bb610041fd82b70152034408b80df13e101fe3cb87950f3632241c985770f32321c3c5807f0f5223fc041815d0c5203d20aec15d02ee1e5c3ca879b19120e4c2bb807f0f521fcc09e80b50196330c04183fb07ea1acc05689f105da231c5e6415d82ba1e543cd80cb07ea0ffc041823f16fa177c2008039041608344bd8d4d1a3202840ff8201015a09849288d4a82bb1e543cd808300fe1ea447f879719120e4c2bb8799190e1e2c07acd570ea22f343558d8881071e5c3cd80830c9a1e6c3ca879719121e64643839300fe1ea447f85770f16020c31487510d5a31cc3558d57179a03d42ed85d524e9020e07a807f0f52221c3cb87950f3632242bb80cb0f32321c2ef85d5010611cc202841118e61ab4294815d09a5020e03f87a90bb617540f6808306160c642788bf109e50c6605580af19f604b468b430b810601fc3d481ed0fe61e5c3ca879b19120e4c2bb81770196176c2ea8cc3027a02d40e0c0af09e5020e03f87a903da1e6c3ca879719121e6464385db0baa0fec1fa830b0d561abc5e68083016a205a041c7950f361e5c6448799190e0c2c3578bcd0d56020c07a842d00fe1ea40e081ec861701fc3d481ed11fe1fcc3cb87950f3632241c985770f161d34185871d0f2e1e543cd8c89072615dc0bb80cb07ea0fb409d8cdb23160de46ae8cc886171e5c3ca879b1912034c1c9807f0f5223fc2bb878b0ea21d3430f84c10196177c20083ff007625ec05085e5114a22a43cf87a3117621fc221844508ea12042a484bb0cd612cc6e341ed81a623fc3cb87950f3632241c985770f32321c3c58c730d5a14a43a881ed110e1fcc2bb81771ab2113c26941ed8f361e540aec0b9061503d603f87a911fe221c3cb87950f3632241c9857701961e64643878b0bbe) (ReplayFast.packedGroup 6 0x50c05a80f50f2e1e541fd83f5154a02e405b8c7517a2104417b819300b1012e3cb87950b9a0fb420080db02e22c6405a878b0baa0fd465f814702ae056455283e3026e1712024c7950f2e01fc3cc8c8b004a17dc61f85f916c600a44c0802b13ea177c2ed85f50862077c00784010baa0fd401b80490396057432b804b016a051c5528039016e2e0c0c98bd0809700dc03f84970f2e1e543cc8c8b13ea14c419c817901ea1e2c08487e7113e23343479253154a1eac01d8b83189e064c2088bd1038231d43588d10809300dc03f87950f2e1e6464580250bee30fc2fc8b630052260401589f50bbe176c2fa843101ea0ffc1fd81e10092012c07c8d890383494c06c40f9806e1e5c3ca84010baa0fd42088c4f00760514552404b81ea1e5c3ca8799191617c4423404981ea1e5c3ca84010baa0fec1fa80b5028e0bdc55280b717a100963cb87950f32322c0128509004a077c6d5842d03821e543cb8049130205ec007804b113e1f3404880f9119e217440f88c9119623ac3f3879919161e2c0e18b630056076c4fa853102121c0c05a828a81f300dc03f87970f2a1e2c2ef85d50d2618a407c8d968387070c0cf832c80971e543cb8049130200946d5842d0382077c0078799191601fc3c5881d119a1a4432b815d033e07445b18337038501260128dab085a077c00780f50f2e1e543cc8c8b0802177c1ff80a10052009c01b8b6313ea0cdc0bc85310096133463a85011706012455280b908a204241c587e717a2227c6c4881d030a0712280c7950f2e313c03f879b040a18e432a8db2899b03d42ed85d50999012e3cb87950f32322c298803701ea176c2ea804d00962e0c552838f08a231d4266c4fb015613c2228c0b90ae22bea0e0c00f01ea1e5c3ca8799191601fc20085df0bb617541ff85bd0b76125c2478981189e02840148027009a012c01b8b6313ea2e0c5528337071e2bec05c81c083bf01fc3cb8795051e0a445b18029130100966d587950f2e077c4fa87990f36186c0e8802513020cb62f3815d8bbe17341ff83ed02b90a2e07a87970f2a1e6464585db0baa0fec1fa82f709f62f443588c7483bf1e5c3ca879919160ce461f852d001e077c06d8179020e01fc24987e910ba21c421041df8f2e1e5461f800f01ea10042e683ed02e22c6419689f50516374467781df1a510a2e3ca8797065a27d461f800f0f361e6430d81d103b61e5c3ca85cd07da10040b88b1901ea36240f68bd10516114468c81df19c10a2e07a85db0b9a141469880b10a2a0a2a228c7970f2a17341f6840102e22c641648cfb19be077e0ac81de865b1e5c3ca85cd07da10040b88b190f361e642ed83fb022e36ac30d81d103d90a2e3cb879507f60fb463f80eb17e617a419341ed8f321e541fd83ed015602a4650831f0de61ed20efc1750f2e1e543cc8c8b0a5a01fc2fb849301ea1e2c2ed85d50b9a0ce40708c7f0a361b3438088e711d623b447488cb113e226443687e70b8a108c08484cd080a070605a84fb18e9057624182790f2e1e54633807f1776198c3cb879518ce1e6c5dd868500ca33ca0adc8cd01fb227c3e640f78522125c04640f581ee17d45f886ab0f2e1e543cc8c8b0f1610042ed85d50b9a0fec1fa83ed01ea003c2f5815b028e2a940bb80fd13ea0ce4298870311da227c3f3810701b617a428d83270ff103f63cb8bf10baa100407b80f501fa10b43cc85db07f605720adc0f701ea03f42168bf10f2e1e543cc84010bb617541fd815b13ea057608b81c10d85056e01b80f5001e03dc2fa86ab0f2e1e543cc8c8b00fe1e2c0bc83390a621c0c47388e90f92056c6f4898082b71e5c3ca8799191614c419c80f5001e05e435580f70bea1e2c38188ed113e1f9c08380db0802176c2e683ed012605c458c85e901c2146c63f40fd87ea2fc41fd80f701ea1e6c3cc861b03b61e5c36282ed0f2a03f492d89f481fb0fd45f883fb01ee03d43cd87990c36076c3cb86c505da49ec3ca8c3f001e1aac645807f0f16176c2ea83391096101405884f281eb177c2ed80f508661e5c3ca8799191610041fd8bf10bb6046c4fa853106721aac07b85f50f161c0c476889f0fce05e40ad80db020e03d4472890110e6177c2ea83ff07ea10140ef8411189e0a2c0a380a5154a260407e801d00762f445b1815d03d90a2e03f848f0f2e1e5420085d507ea00dc0a18aa50aea11420efc7970f2a1e2c35580f70bea10041fd8bf10bb6046c4fa87991916056c06d87a30baa0fd463a815f8172050c552415b81ea1e5c3ca840107f62fc42ed811b13ea03dc2ef85cd07da10cc41585150bd214445f985eb064d040e3cb879507f60fb440b40f58f2e1e543cc8c8b0d5610041fd8bf10bb6046c4fa833901ee17d43c585310e0623b444f87e711ce23a442a879b0b9a0ffc1f68c3f0c3617a42f586c503be490c8c58b8324aa0c845d08bf30206313c07a851b0a2103d63cb879517e601fc1458799191627d4298833902f21e2c20085df0bb617341ff80db020e007c4c080a50146012c55280af071e144c07a815b01fd03de1fa8bf10baa10040a180f70f2a1e5c40140f9889e11cc62740f78f2a1e5c4218bd1154a05dc5f886ab0f32322c03f878b0802176c1fd84051056140461f84930bee14b46868dc510a6003c425842307aa0f741968337067221a4437886b17e6))) (q (ReplayFast.packedGroup 6 0x200e5d88b230bfa2e723f9c76b17dd1fc63698dbe8dfb1e643ca807f18fa17e45ad44bd887a1932041c6fd07ea0fb41bd87f30106370c6db8d3d0be20d842fa879b0f321e5c3ca85df0bb636fc3b5807f183e1a242fb84bd1b65198e5d68b210bf22eaa25ecbf910061932041c3f507da0dec37e87970f2a0ffc1398dc30106198c40b8b93172a1c848c08b8c81071bf43f88dc307fe0fb413983f506f61e643cb87950baa1734204881717262e543908b8d0ac212f405780830de5205e37e8d5e9007117c21847fd8a0a1e6c3ca8c010cc2300a3f9c7f30bd636aa3fcc8290e5e213c47d47f38fe217a46d547f187fe0fb437e827307ea0dec6e18d5f0f2a36fc3318b950ed636da3f1c79b0f321e545c58b9517222e3c5c286d10cbe378237ecd750dfa1f8a3f3d1d709691bf624084472302120422385ef07da17b41fd832107ea0ddc3cd87950d0a09042f385d50b9a15842048dab0fce1bf46b787e98c4e45ea3f3c5ef0bce1e6c3cc83ff07f62f5c5ec85f90bee2ca45e981e7239600a403946fd8bda17bc05786fd06060c1c68e47e38bde1ed68da8ce28f571eac3da47cf97ce2cac2fc8be88f571eac3308b4918ba17f461447cd8f321e545a08b608f970c048c946d38f321e5436947b58f361e645d38ba50bee2e5a3d5c7990f2a2d0463247a398b6198462a46d388661b4c36886cf170d1b4e3ca8799086603443698bae8df723cc45d46b18bee2d5a348c8ad0bc9198e1b08d3c8cab18848c745bd8cbe25540318abe8a5b0914577451183960662284cb690e462dea282c6690cc601fa280c06300ca2af2266c17701720cd408444b9803e0a2401c8d7a891f1e4c14785fb0d2510de14e80a0886b16943c44433971246345d64337886a176421b432d894215ec2f1428b8f261a42126c4a9014107b636085830ec5077e3cb83450d7a1c5a0a3c17f028d07460fc923a83870a7411d41c187261d3a0afc5350b52126c2f1415d8b8a35040b041598c9610620abc17b007615d409e411982ee0e3c01c813c82070b141648f5281eb0ce429885c51976041203ec539022d012604c81d3006100960ab87950f2e00944fa804901ea1e6464584010b9a0fb408580c717a202ac06480a918ea05b43588b190a0a17c43da4025804a0124007805b0f2e1e543cc8c8b00fe1e2c20085cd07da05e419c853100fa04243f387e3113e23a447687c90206029c05580a902da2c643da86cd0e0217dc2fc8c3f16c6077c0148981092e023a03ec0b502ad012602487970f2a10042ef85db0b9a0fec1f68157016a02a405380ab023205b403e89f516321ed43668159086630fa0acc7970f2a1e646458531067205e40ac81eb004a016c03f878b07f60fb42fb80230e022d8c47188ed121a227c41887e7020a037c5f99227063e2eec0cf82850772093a0acc1570f2e1e541fa83ed02b9055e3cb879502ae0564552415d81520dd461087390811056602480f50f2e1e542ed85d507f60fd427d8c75020602f405c8bd113ea496c17841038f2e1e5407a85db0092175427d8c750f32322c1fd83f51a22341435884c717a249e4685404982b21e5c3ca84010b9a0fb402480a90fe10126024815901ea1e5c3ca8799191610042ed83fb07ea0574688842d023627d40818c750d622f4417882b3015a2b645f98cfb01be2c62024c1590f2e1e5420085db07f602d40ae842d023627d40818c7501720124552410381ea176c2ea84f5016212e405785e9020505760ac80f50f2e1e5420085db0baa0fec20b84f50bd202c425c80af0206045c4fa4159804a016c3cb87950f32322c03f84010bbe176c2ea83f502b231d42948dab0bee17e461f8b63087200a4015800f03be26044fa817b092e023c19c87cb11961f9408480b502bd05666d5802500b603d43cb87950f32322c03f85df0bb617542fb85f9187e2d8c21c84110052003c0ef802b189e26044fa848f02f60ce4298808f0f9e1f2c42e88cb11421f9408480b509ea12e425d8c7f1906159c92040f984c2080a03ecca301ea32d43cb87950bb6175465484f1098e31d2025c337038900963ca87970bbe0ffc2008025014626042ed804b01f210e2025c04b0f2a1e5c2ef83ff0802009405189810f32322c03f8c3f0bee05646778cad00fa334a0acc7950f2e177c1ff8401004a028c4c080f98bd60cb2025c7970f2a10042e683ed02b203e42ef83ff0802009405187970f2a176c02581370866029c0f68c3f0bd62f7a09bc46100a5012e3cb879501f22a9401b85df07fe100401280a313021e64645807f0bb60fec08d89f5026e10140ae8c3f0872012c0128ca682bb14c424b829102f617dc00f809108461f3c42e8870826f1e543cb840107f6176c08d89f501ea177c2ea843309f630fc63a801f0172327207cc7970f2a03e420085cd07da055c09b815982de2c620abc4010baa0fd40a1413780fe1e5c3ca8799191630fc2fb80ab015236ac2f487f281f3177c01285db086603e4066c0cd189503e601285db0bbe012421c87950f2e0ffc20080a313020fec08d8c9d13ea012e00e861116c5012620085d507ea0932012c7970f2a1e64645807f0802177c2ed85d507ea003c01285f50bee17e461f8b6303be10c4015802913ea26040bc83390a62125c02480911af61f343e787cb016a227c42e88cb10b222843f281070096) (q (ReplayFast.packedGroup 6 0x20c2068c24f031901fe1128200804b0fd41f6850501a2210c1bb85cd0bbe009402d82850bde120c03f81af035a17c420487e30ffa36da068c28500fe06b4101850507ea0fb4184837880ff0a142f58dab050a17c46df82850bde01fc3e6830901a236da03fc2850b9a177c012805b0bde120c2f5807f0802176c1ff83fb086210e405780ab022e00b405085bd88c2110a282c0b100fd0ece37b86da861301fc3cb87950abe1cda069c8bf11b9020e45f88f680ff009402d84010bbe176c2e683ff07da0a142f585ef0be2120c289807f04ee020c6d58d75105636dc12484431b7e1b4c0d7865b0862197c23080a081070ffc14285ef07da009402d807f04ee176c2e685f10a26177c24187970f2a020c223854906121ce406981af076616f428287f08b7b1e643ca8de11b8e35f46f28d8d06ba470c60986d118210ece3ca87970e724602069c5cd0bbe009402d82850bde120c2ed85f10a260ffc1f6807f04ee020c2f58dab01a6198a184c025050a17bc2e685df00b6120c2ed85f10a260ffc1f6807f04ee020c2f5882915b21ac4069c5051b6d020e2f885ef0bd61e6c3cc879518aa316c62b87a31bc2373c36885f917c206bc5a3407f8bb6173414285f10a26009402d85ef0bd61e6c3cb879508020c242ea8739069e48fc0698dab1b6e020c0fc864f1b661a2430e807f1b7e361436a919281070a142f785cd0f2a1004012805b247e36dc2ef848308861e6c0ff917f010614142de895700c62b02041c5cd0bbe009402d82850bde120c3ca87970baa1ce422181ff22fe0fd490f85f10bb6144c200923f01a620ac6db85eb1b561124184879907f61bf40da81af01fe029c08d81cb01060bb436283b28dfb17342ef802500b617bc24185eb0f361e640d987ab0cbf177c2ed843901e600b2069c5cd0bbe009402d85ef0906110c2f885eb0f361e5c2ed87cf036206b40fc864f0f1636ac06987b50dfa10c423081990fe6197c4358dbe8fe71e646f08dd719ae356c368820d16e91f3e012805b03fe1ac48bf87cf15fa01844b6478b8f321e5462d8c5717c21e2c3688dda8f9f0194033893e86130c242eac5cd050a177c012805b0bde120c2ea8561088d196e3cc865a8f6b1e6c3cc87ce8f171e6c3cb8c5518b218dc5b646b180b61e6c3cc87950802177c1ff8ba317562ebc5d68abb0cbe018c6e789530cc617dc0518029173519868b791728cb71fcc40b8b250bee2c6a142c0250012358a069c79901a60a122a8c20903e90c263cb879506e61ce2069c799103e35dc358408387fe0fd46318137047d009667480250f2a1e5c39b855f0106196c13081ff0f2a1e5c01287370a921ce41b9834f0be217bc3cc83fb07ea0fb46db80d305f20c8c0d780fb014e0c2410e819b05e21b0c2608d85055e20f444988810fde12cc69f8d0b12fe3342184c083004a1e543cb87390e6e196c1308079087a22a41b9834f0be217ac3cc85df0bb60fec1fa830905da10e4362841517be15446c88d131bb6379c30e91988aa336ac2ed85cd0a261e6c3cc87cd109636cc3678689186d034e32d85f101a636fa078d1a70559034e32d808304c206cc2f785f10f2a1e5c012873703fe36dc2e685db0a2617ac3cd87990802177c1ff86d301e225f40e5821d0872029403a843d082a2f7c0698a490cc221ac3678c3681a71e6c0698661184503c60da80830cb61e543cb80250e720dcc13081ff0b9a17542ed85eb0f3210042ef83ff07f60fd41f681e9061205b407880a705da1b1427a8551086200bc035844308920ece6d38d091b7635546cb83b31b0915461ff83f518c6312c11f43098106196c13081ff0f2a1e5c01287370e720ffc1fa80711152024c11f4025861200921d9c2c309961e82012c0250cb617c42f785eb01061e6c3cc879719f233946798cef19ee188c3b5807f0d1233c4327897d040a338443282bb058a1b1467a4309804a196c04183f507da0984429402581620092142c81f186617e459d424f8bca495c402402599d2196c04182610106080c32d85f10bb6173428982a70bde067c0f582b7056a02a492d8dbf0da636dc01280d18ed6370a012c7950f16009403f80d10aa20a141d981790656093c41988cb10ae21241f18309071a03945e4465b8cb61ed2456c61d235922962a484b48f6b22943da48a98f361e5c326864f087a07e403c48a59b36358a448c8db1179221e311887f8ed6153c43648718c461dac436472f8ed61cba436c72f100745dc47a47b58f321e543da85ed100636dc6e1862310da1bcc17c8d851b86311c69e486d9b8617b46db862309fa369c6e18d3d10ab153c3f348039ac602bc8b447f38f361e6440147b58f6a0fb41fd83211b6e370c6df8d630fe636123dac3ed0f6a020c1fa826910a70de4101482b90a636fa3d1c79b0f2a1e8c5d14083810620ac2f8865a908f081c0fa482b8f2a1e5c04187390f32176c2ea85cd108e17ac41580b10a2602a415a80ad0d8a13d46df8dab1b4e34946dd8d090a0e2152435c79b0f3231dc3688be690ab132c37b8c6a90a7369c2838d2490971f343318661103f1e6c40f482b8f2a1e5c4158082908f020c32dc65b1ac5210e3ca879710571ce4414c3f507da0dd2041c0831ae9207e5aa8d7718611f363cc879500fe2d043e685fb1879207639791e30969198e3cd87990cc5205e2fc85fb173d) (ReplayFast.packedGroup 6 0x2bb262ec21d033121be182886e83ef1e9c0fb4c5b8d9a1dc262cc2c51839315e0e5803293e727cc3214c558fc62f92627c2c9031d304e609868e9197081446546d78dee1b5a626c62503e51e963d2840a8ff31fe40fb4c3f8106209261ec34f0e7130ee406818c986f08940ff4c3381f605b2611c4e10f6d307e60f86dc98430d748c94c1f81a646b260ed19d055518168e687f10c09306e1238aee9827294c4894c1188ce110a068c20701a1300e1ae865e98031a0c3c34bf9867e1c625f9c17b0f9a1ee43d68d47011e0f740844bf18406110c0378be897df029c0b64be9879a05ba5f3c68913e619025f0c07900e62f7e14b80a497bb1bd436d4bd9800a002c7084bd78332066c10282bb07fd10061ad840097a734a4693840297a313848b64bcd8a0e12c25e4c0031db92eee0038e14976b04840234bb18c321b1a5d7c20b231d2eb60028e4a975702bc7e34ba78832130435c48e9840a23a242bc85703e92e961ba873e97470a6c11d4ba1872a0dd25cfc305055d2e6e0b68078972f00147264b91873a0a4c2014aa38e7e1ce42be8aa2971f17bc8474b8b8d821cf25c4c0051c752e1618181a89707131c35c4b7d86060aaa354c6a905461054251923296f7131c79f4b75853e1a925b6c2bb03352dae0028e4496c31d1c2b485de96bf002c7ee4b57800a38725a1d2170ee51aa635482a3053e06625a0c0011c552ca60ec82df03352c960ec8b2385c2066a590c4a5086d2c66413883d10e52c5e105804495fb1bd436148c18f4e230256cd161081d2b0639e8739079610d255fc73f0e6e0e6c3b34abb860a2262551c3a10ecd2a7e19f871694fb17bc89443ff83ea0ca61ff82ac864b0ca41f3832494cf0d6c8d74a4986b6466250ac305232527d618291c68ab7112420c45558aaa156c2f149f3916a2f924f8c4dd0831276e17186c6937f0004772499b8ed21b724c0c7410c7d25f6344860292f740b42658f2092db132c2584969860a24324adc42d082d255e3e1886691bf09240f9440186061002400c80107c5214e42988de92ab00247724953885a0014713493f882e105429985810bc5042e0858032921b0b1415549018836130420b48ff8ed21ce247bc209032123d6049803091e71124260841891e30bac61248e9836a0662473c41f1c39239637b86b691bb214c2f248dba2ea46b48bc919110e5234e17091f491a30b1c15548cb84822bba464c4a5014522fe172819c917b1adc45dc7e3106922de10488a691630aec15648af898222ae15d86c69153141c7d048a7837e0632451c1b50319228632e880c913f1f04413489b874a1d9a44cc2c31101225e26582c717f922566b981f2912713244274889858a22068d482aa90eb0d6c32f487386b6216a437d1cd11b21b6a435c3970475217644e89148bab0c14157834f0ba9216e15681f510b30aec42bc2050339214e32e84b090a3106c2248414909f2e04258484b8d1e212652987cc908715ec2b04319851e0c6241fc177244512e624a84b881eb05e407a47af82ee1eba2e1c78f0b8520ee0bb91ea88a314ac228413982ee04e2419c99b137d133629584cc83831e3c0e048318f22355a3ccc799248920b61a091fc90571e6490347038f221c0a380c7910e0104ee0bb813a827b05dc09e47718f1a1dc23b9c78d0ee51dbe3c6876e811305ec044408b82f6022a37fc7910dfd1d2e3c7874a812305ec048408d82f60232349c7930d2504260bc8108820b05e4082410782f2041a3a6c78f0e991d463c787508e931e3c3a4474f8f1e1d3a347c7930d1d1fee42e87fa9053227c4374801913e2002411c84f107d1f6642787d88f87213c3e147ef91261fba3eec8930fb91f5e44987d68f83224c3e0481f919621d240cc8cb1059124e4748492902f23a44444805920221ca3cac90d0f291ff645f88d28fdb22fc3f647d5917e1f523f9c8db116d1ef646d87bc8fe323cc45847e391e223423e7c8f1115d179645585e48b8b22842e247cd913617123dcc8990b891ede44b85c48f6722542e243e390b20f8a3cbc85707c500363db800c8f2b1ecc00644938f720032047c17b011d05860ba81608613188c184448f8926123a21ac795086907b63cb81ec8f6b1e649094437830610da126c183049901f60c0807c83a30e5c0e840f782f603da3d5c79324e51e8e29d92388f3705fc923478b8f2e47ea3c4c34123fd02960c180a4813f060c04f40a38306028a0a1c17f028502860c180a0828305fc0a0413f82fe04fa0a2c17f028905c60be817082db05f40b646a78f361a9a352c79b0d491a8e3cd86a28d431e6c350411b8302046a08bc181022d1d9e3cb87668e371e6438d47878f2a1e2238cc7990e311c5e3cc87168e2b1e6438a47138f321c4a0b5c17d02d505be0be816e8f0b1e543c347838f2a1e123b2c7950f051d8e3cb87648ec31e5c3b1475f8f2e1d8237ec7970ebd1b4e2bf91a08d630e8c90f466391d2206232fc2af07fe07d232dc7410e79177e1f185c52452216a2edc4ef0831175636e84b50ed2152439f43778bca228c478880506ed17361048aee8a0b21441f1440987c6217442d4401855e07dc1ffcd0310750fee3b4873e87eb024c02a43ed8412179445388a311b623c4411880503e6068c0c64377837208240c643098c4a187486f427b8bca45ac45e427584ea0fa413d4285921a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c92e8c15092e497c38c92450d9a1ba46038775181e148442e525f8bea18641458bf5119a14bc44e525d8bc20ff430a9232a4af05f40bf92570595496e04787ad0f2d495e2eb83f30e3a1d8c92a92530ed6195c2f083fd0d4a30546d786891b5217a46de480181be0cac4008160a4ab05f40bf87290e4632fa929c17d02fe1c845cacb9515d5494606481168803091c200524b8abe111c600873ea48f0f3c33f82790be21e1a6b3c293047d33ee2bf8cfa9957081c0c64c9f8a7e046a356c6ad195606e464f46ad836e06fc6b345298a521ab437f41478bce1e1a027c04f028d49161a286bf0e35490e14e80a4a483138c274837ea47f117c22245518c42154291ec269040518c631886b8a47345a42a79210a46b111424c8446a4531d4c39e5227883e06fc45386030fe2201a911c673243f1274353521b846245ac23881ed8ca207b43295217898e2392909c6250bc9482616d86c8a40f099412b837ca4071b0c1a286c88883118422051ff858647f60c882ad23f708148fac34f040147c6101873f04ca09a43c351eb89aa105a8f3c4c90965479630e8be4a3c7081c8db81910faa202a8efc4b323c61cb28e5ccef0b4611128e3c7530e7a1ce41e7867f08690c3e18782d3057146ee1b88d9f0e7d46e6849861d212946d61a78664a36708340c6481d8a0e20728d8c2db033546a615d834f0559469e30e8be6a347141c8e1481d8c4620728d0c623235946560c1817d00e546368d482aca3170b0c8cb518185860ab28bfc74313e545f66a38188a2ef0e4c3a6462b817202dc315436986d21ce26d9c49f1b6545ce3eb916101820064206516b846206726a6c1d706fa086c6a68200a2d3153c25a423d805a00cc2548436847308e41f8823ca2bf0cec0cd4edd806600b429a84a906fd38561488497051535e619c8531020e14766bc808e8a3314742e485189bdb01841dc81609bd317242184de7867a0a540d581e69bcb0ce437f41718b6205c25a0c009168137862a784b29bbf118420a4ddb845e08a41be4227844e08b41be4dd99aba1a9c25580309baf1d4c39c415982b21b2a6eac481088537463ec88669b9f168c241424d849a0d0c0cd4dcd843a0802126c02d049a315a6e5c7870e7d37261e885b102dd371e2be87629b8b1d8c3644dc38402080c10d821504be0df26ddc21d1b7536fe24e8d1103fe085410f92329b7707fc1008b9118b936de2f685e919a5365e2c38d969b670a5c03680a09b57087410f84729b4f171c2394da38b4a1cd43c14d9f879e0f141014d9b8a8214f420b4d25878e34926ccc3cf1801365e67487631b270e6c1004d8d9b1a110a6c8c5a106fe14d429984169b1f057c2d484170a660dfa6c6c419088a105429d85a30af2126c1bf432d8b420cb26c5c4a50149362634486409ae7087c3294c5d843a31746af8d73033936163a186b89b03308c3a64d7d848207fa6bac20103fe06640ce8d71072a35d26b9c3951ae535de10081ff1aeb0f046b9c29506f9051e2c481469ae306741a081989adf075c0cc4d6b896632a665488e49ad3075c0cd4d63883e102a6afc21d18ba0d040ce4d5d894e1a9a6adc1cb1aad35662bd84729aaf06641ce819a9aab086c1004d4d872a06721cfc21b23be0e7c0ce4d4b87320142600c5ad180135260e781b29a8b13043634d438c3207a26a0c3a506f934fe101839703fd098e13181fe865b14d41964223844634f61b582009a73089402a4d37840607fc699c29b072e0df2698c4b30fb2220a694c1b31a4b0efc1014d1d842a07fa68dc1830302072c0164d1984c201c268bc183030200b20f6c3a10c8a07b420c4d138c9e19441d085870ec1344624e867b05321a9a686c6531a17193c684c4a30d4d341625386a09a0716a41bf4c218c4e3082680c3c30b4e05b267fc2db057133f604983f500a633ee1d1814299f3029414b81fe99ef1b9c54f4cf58a6e1c62415c349105504ee2bb84e123d248843a7813b06c208423cfc577007e18ec09d879f0e9d0cce19986af0dfd33ce10181ff072e0a7411f4cf18c4207ca677c45f088533a61d2864b0ec533962a2834b0235338e2a285390de5338616b82b88c13182433a86a6962f1824919489f84162c5c44f81f299bf157c2224cdb84c630da66bc47108292e460ff83c1040124fe34a8650804b00945c8482d804a24fa2aac0250aa90cb6012832c82bf00940af45e3804a48d2201c02510590dfe01285e286fb009420142f586fa0f941bf42f385ea0fbc1794cd5821e3202669c6a70d420a64668c21903fd2b4e0a5830515a5332628881cb009a00c2662c549088d330e26091d8997f31cc5894cbb841a21925cac11f14c91fa61ae87e897272e4c5ca8721171932d68b088d4995b1ae42598ca98cba2352450c8a10965329e1ae91968c5718ac20648e98c0623a43204ca388c2217a650c4cb23b132762cf83bd2479326e1de8772992b0adc8fc4c8b8b3e0ef42ef4c89858e3072643d1cd0fe225f2641ca0b01be26424c3c9ff01c2261a55aca7915f204745fd4ab385e206724fcc9f9156a04845594c81812600ba63ec50711b931ee1c385de98ef2ab45a38063129931d6104818d234a18845f2427b84f619ba639cc19023a2a72635c5fd0815319e8c882aa98cb17ec0c64c638fe6190240ec76b10391f9e28387e698c309248bd4aed8e42) (q (ReplayFast.packedGroup 6 0x4740c18941070a142404583f902e605fc1f98237155e0074146833506660b2c6478b0f0f26125c12983ab15aa361c58885f90a5235ec04880b5016e1f2456592250cc61c0c02586ab030a0bda294c335051a00740be817f07e60ff401b8039025a27e4084823f0fca061440d804a84a70cd4146801d07c6094c07e8528991f060c0be894102e617841fe86a50cee0a1457f8077157a122c28083ad191e496a199c509066a060c0be811d12820a3400e838502e617841fe878d0762094c20483e3025a245c07e80910b6e125c3b98b0f0cae1a9211bc17d04a204740c189410a12022c0b9817f07e6175c199823707aa0cac19c833115aa2c44565925d161e125c6c382cb0eda1b343748b090b2e1dc448a889d134e2a7e35e87668edb05f40bf811d1b0e0b2c0c18941092e0e142ee83f902e6077c38c8a9f134e2c4c39d85f50d5637ac3a68905120e294c44e876d1c29361e2ee85cf07f20fac3718d43828e1c6211bc251023a05f40bf8237075a0eac1d88abd15aa30041654c918b9e0fac42e4c018b9e0fac33f8a9d8dda1e1a42ec73d0f090a162f083fd0cf21a9211bc251023a0ccc0c1817d1282022c0b9817f07e617842eb83fd046e0a0c1488abd161e1a9454d86570cf619e457a8aff05961cfc24a859b0ec61dcc4d3885c846f094408e8333030605f44a083850a12022c2ee8173081206241f189091a8e03f44758af5050a2b2c11b8b1110561aac35e89a70f131d34589423784a204740be8285159614240c1894102e60ccc1c281891a8e0f8c07e88eb15ea2a6c5878505109a102448483f30bae08dc3b386c106c62c0a142c17304a2047419983850312351c28480b7050a04221b1c0b90022042211bc251070a0474045817d02fe0fcc1fe89a7162607043a686af0c6e1aac56589f90f12064c153823703d60d8a54dc5e107fa185c91948eb803e1254380c1090a5304b4048433382fa1e4c3c88b0f24ba2c42142c25102fa0474284818300222502128c50907f2060c0be817302fe0fcc2eb83fd0302283449b83af06662a743b386ab04a21af435d8a4501b22a241c08331017614ac64882531446497454c82910312351c9008109059e003c00f81851a8629ba129c01d051a45f408442518bae0fcc0bf8333153a1d9c355817d141a0ebc0c189370a1217841fe8a9b067214c4294923315320a4424b870104a20e0c1c08351145629141298a23003a17e43818d8711d60b6c3d6823f006e0242129c3f907e60ff40c9823703c206b4101425182fe060c49b8497052214c419c87910d5605f450685cf02e60fac204850507c623bc4678caf050a03f43818de50bee1b3453787870cae1a3c932825304a201840318a3918022a02128c65702fe094433f8a38a4cb05fc0c1893702fa28342ee85e102a6023c3a2c00f0871094e31086910c42173c1f586cd0f0e195c0bf8183126e0a440be8a0d0f4e094c51c81f31802082c540806301ed094e6f680610016094a380c17f06662a742eb83f30c6b1cfc3b145298bae0fcc3b1873f09e3173c1f585e9028d0cce0be817f141a0ebc284838724ca2a6c19c85310cb61e3c0bf8183126e05f4506808b0b9e05cc2f083fd07d6377419987830596167c27885f524662a641488689168513c60be817f141a167c3c78183126e05cc2788a990522125c20485df11de1d1438144f182fa05fc506859f0f1e060c49b81730bc20ff435286570ee6244448a8917244a102438182830e8a28e444e867b09162a02199c78f02fe060c49b808b02fa05cc2f086cd066617d438088e311de242c204828905060a445158a3915322dd433c86570ede0b2a199c6cd011637743c7817f030624dc2ee817d02e617842eb83fd2466374c54c82910bee17e431a8637081229bc5118ab5145623bc37f852906661aac5448a450f12104405884f0a4cb0e1c3c7874102fa05fc50683af030624dc284808b0bba0fe40b985e107fa499439d82cb1bba49ac91987190e36374c54c86cd0d561a24148876f121e245c27084090e9a0cc42b78a4524db1afc544526b811605fc0c1893724d232e400f801d14de18645115269830606049348619005949a60c18181005d49963a085cf07d6499439e8782a4cb1d040be817f141a142404581810dc61b8452780ff01be1cf469a408b8b9e0fac38e808b24c31e0c2f68784a4bf060c0be893b05222b9a531c17d02fe2ba408f8a62972b05f40bf8b94a4af060c0be893b092e122c573867715bd26260be817f0302262408f899e981f03dc096810497272a6c08e8b10934f04742bb8b128a1305f40bf8181134e04744c9408b8bae0fcc38e8763030605f40b9817f0bc20ff40c082cb0f1a49549298ae512ba306452f89cf0b3e15dc92b8c0f05120a4414682830a12305459a8b9316ea48cc30a86170cf6305c5fa8bff0a62007c24a80630f9a2fcc3d6812d0115303e0bf8a5f0bae0fcc38e8763183215dc1c9817d15ca167c1de8181139e060c4ae878d02e617841fe8c0f0812245c47787750d9a497c60a92330bea498460b861317ea125429785dea4c3175c1f9871d0ec630640c089cf0a621c0c3a18daea4bf05cc20488cf0302273c0c1895d0bba0fe424b8e150bbe17d42988719182d303e0be8ae50b3e0ef40c089cf030625743c685dd07f205cc19a832b06720cc459a8bd5182e) (ReplayFast.packedGroup 6 0x173c1f5858d0b22282c16584f102fe012c0aa8121024605f42c78a070b2219f41654155830605f42f083fd02aa24ec1288497092a2b9c58b8ada84a3012c4c4825114c614c419c84df02fa05fc0aa8a010ad6060c49d808b02e617841fe86350596164444e85c5122a068493386370d4a195c3b983d711d61bfc56d801d15362aa231bc04b13120944531853102e605f40bf8155140215ac26f8635059616443a34635809626241288a630a620ce426f817d02fe0554500856b030624ec0b985e107fa18d42e286370d4a1c0231bc5e107fa18dc0be815509be012c4c4825114c614c40bf8a010ad605cc31a87478b8a0ce40c1893b0e03497c00886ffa4ce06843804635809605f40aa858d0b1e2b8c56f854b8cfa173c1f584f18dd61e1a1c6c5e90f0d094626f817d02aa012c0bf8635071a09442c6859115c614a416544df82fa05540bf85e107fa1e4c3c68ae7059613c4919438d82fa05540bf8a010096262404585dd07f214ac293852f15c22b8c56d85290596152c92f84df0dfe1c6438d92450dd21aec5628acd172a0e3405b8331076e20ea37fc17d0a52060c49d81810c322aa400e873f005a32e226fc17d030624ec0bf8a010bc2175c01b803b09be2b722a5c5e107fa152a31ac17d030624ec2f083fd092e12545738adb0a97184c9194251809605f40bf8155140215ac0b9889d0b8a241c933804b02fa05fc0aa8a010ad6262404585dd07f2094435583638e3617a438b425182fa060c49d817f14020fcc2eb917715d61d9c35d86bd15c22b14198836282ab0fcc2eb82510c6a152c0c1817f0096047c498828514c2125c148817d04a20b2c3c681550b2626240458173172a1cec2b48ddd1bc61a246e986ff14c60ce429885df113a1d1c47687028dff060c0bf893124d232e400f801d14aa186450c454b830605fc025811f12620a145308497052205f412882cb0f1a05542c98989011617741fc817307e6175c32b877312262454529828b0bea1cfc3b18b950ad222742988a630e361aac48784e1122a05cc0bf85690e9a22741c6852b14821afc52d42858bc20ff4331425182fe012c08f85e107fa0a141288a60850b05fc025811f1312022c2ee85cf07f205f41f5818110360a142a58a631b0e14a452580ff01be34d43bb8d428a97060c0bf811f126228c403084970f26164c4c481730a62152c3d98caf01ba37b22a5c17f0bba060c0be83f30bc2175c2b485650a96299452d87670bce19f403b8ced19d617dc26e843114a90a16025811f02fe206c5188155030624c42c989890b9e0fcc2eb83eb0f0e1e1414286cd14c614c437f856914ca1d9c3558de50dd61bb44718a5d149632bc0758dec903705540258593023e26242e7817f07e6175c1fe83eb0cfe1e1c3c286cd050a298c29886ff0ad229943b386ab1bca1bac92386ed11c6297402d8a4b195e03ac0b046ff809626242988339030605fc08f8931092e1e4c2c9817307e6175c44e88ed0dfe1aac3b3873c850b173c1f58787030605fc08f8931092e0a443c9859313120fe40be817307e6175c1fe81811b0e14a452580ff14ba037c1958d2b0a4e34b43448bd30e0a1d9c6978b61172905560c1817f0096047c498898902fa0f5c1de8151029a0ee41da82cb1462292c1428d8714c2298c24b80111af1012e02585e107fa055460a86638d4a18de2f39232838b167c64d41558302012c4e781c5182e14c419c863702fe297c0c1895d02fa2b941fc817307fa0a4424b815501ee0e2c1c7812f02662f0c5b48d7b001e00749178b3482ab06044e7818312ba05f4572817f077a05440a683b9076a0b2c6bc8b8d17aa13c4007801d1bce2cd207bc155092e0a442ef83e3026204d407e8d6501ee052c08241558522055207ac2910a620ce41c980f502ab05540a9814f07c603f46b28c0e81eb0e4c2bb8497052214c419c85df0b8a05440a681a101ee04b407a41c58c6e012c0c089cf02fe297c0c1895d02fa2b9404585dd07f205cc1f985d7153e071419a832b06622cd45ea8bc324ba361c60a82cb092e167c33187670e2e20ac63986cd17ea15dc2978c9c8cc706044e7817f14be05f457281730d561afc35e8c0718e615c42958d808c6f012c0be817f0bc20ff43c9878d182a0b2c128c6710d4907160258deb153e09440c089cf02fe297c0c1895d02fa2b9404585dd07f205cc1f985d707fa0f8c8b6818901fa359458884e10cc62fd46478b35003a1334603881b0ece1c6c63985f50c2615dc0e081c5182a061424b863701222da401b823e991f012c6f58a9f04a2060c4ae808b24ba323c24b8c149bd705f4572817f077a0ed41658d8717a92a7e0bf804b14be05f457283f30bae0e2c1c98bc3153e31ca647c181139e05fc52f818312ba05f457285dd02e60f8c8b68d6509c22c445fa882b1036301c2b8852b0172177c0a781049623359407e852f11d5206e35586bb18e615dc3a64251830625741468291166a497460a404b8116060c0be817302fe1424128811d070a250402585b50b7e16e429585270a5e14c45818b0915ea2c44199852905961b843c48409051a0a445578a9b161d1e262ee817d066a0cc45578acb0d7e20aa370c5dd07f205f448b89090ee21b3438b86ab0d761e22294c5dd0b9e0fe41f586e11a850cce0be817f07560ec456a82379b0e0b2a025c17d04a2))) (q (ReplayFast.packedGroup 6 0x18446f340f582fa2b9469d85cf02fe17841fe83eb01ea0ef41dc82cb171a0e2e33c838d0d4d03d60c089cf02ae2a6c2988791026602dc097818312ba012c314817302fe17841fe83d90bea1a9c1c5840901ea24245b4803919b201643228acd097315dc3a8438b8302273c0ab8a9b0a621e4405b812f030625740be8ae51a76012c314817302fe0a241418b69171a0e2c3248679159a2fec16585770ea212442cf8c2287b31e4431485c30e063064477864708120a245b44157826602dc097818312ba06044e78d3b009618a42ee83f902e637ac0ab8c970e3617d41858c150f32184c59a8035003a32ca0abcd3b1bd604cc05b812f030625740c089cf02fa2b94025862902e605fc914863505961e340ab8c15052203dc20485b90a56242460387510d7630620abc17d02fe34ec02592290c6a2e4c1654133816e04bc0c1895d0302273c0be8ae51a76012c314817302fe0f7c19583390662292c54d8bc31b0e0b2c2cf81330d7a1afc5668c070aee14ac05c87510f5e241c01c803b113a2da455a84970c923052099c181139e0ce454d832b1496177467b40b78302273c2ee86ab016e0cac19c8a4b19ee2a6a05bc3f30bae1aac0c089cf0bba0fe409980b5017202dc1ec4133830625740998b69051204bc0c089cf1a7605cc0ab85bf0b7214c408c8a9b0d6637ac1f14157830625740998b6900720a240c089cf1a7617740be817f0bc212e45fa81570b7615d42b88d7b156a301c007801d08222cd4308843a82af060c4ae8181139e04cc5b484b917ea00e414486ab025e05f45728d3b0bba05cc08c8afb0fea1acc00e8d47166a0414415814d15361e441f141338d5604bc0c1895d0302273c0be8ae51a76012c2ee83f907e60e2c566878f0aee03d41ee828d05222cd460a87990c922a6c5fd86af0a62124401d8bc303260bdc05a813d107e1fd40a78d47020903d61c58acd0aee060c4ae804b0c5203d460a864917f6124401d813303062574025838b159a03d460a864917f600ec0978181139e17741fc83f30bae1fdc0ab88c7016a02e41eccbc305e21e7460340f58aee1e3c097818312ba06044e7817d15ca34ec02586290bba0fe40b9817f01ea125c54d871b1bd617d43d588cd119e294c07e840917a60cac59a8a4b1056361c5fa82cb0a5e167c3e6438b825e060c4ae8181139e012c323864b182a2fec01d857507161fdc09e80b50172301c1ec80b717850f662eb85dd09ea0fe41f992788717060c4ae8497009618a4099c81f08a504be69d804b07b20f6c1c78133071604bc1c98b69178630643238c15162e060c4ae84970302273c02586290bba02446bd80fd0a5614c44668c0715361a4c2fa9244962f060c4ae81810022273a587c7510922308a185c291092e0c2a575c17f030624dc52f8d3b00960a241488a2b0c8e2592562c64524a5212624b88490f552a66248803b0f6e2014229408782fa05fc69d804b24522a6405d811f15d60b2c2c8878d030624ec2b589890d5605cc0c086bb0d7a03645708ac50a5602e41988086817734ec54c8989009648a43558629030605f40b9817f030224c45008aeb0b260b2c3c68b0f0d761af406c8a5b1482159429583310176021e68a854f09a219b4446921d1982499c3db808702112c3e0be817f14020ef42c98183126226242ee83f903022e5492985690e9223f4482890b14a61dc43b986cd0cae1c642fa87ab14c218543098b6114312a6602592290d5634ec31485dd07f2060c0be817f03020484091892b13062bac16587290b220ec454c8a13070e1d2c47e89051216294c3b887730d9a195c38c85f50f56283c30a861316c227da54cc17d030205fc4c186bb0d7a036450489fd01763452166c17d02fe34ec025922915d60b2c50683af0a121aac0b9835324aa0d7c35d86bd1512291419880bb22da4854166496582fa05fc54c811d161d1e0e0be817f1a76173c1f58783059617741fc87190a12012c0c181810d2a1854309803517aa2c5c00e802312c92f560be817f144604745574b93962a2e4a5e9c01d066a02440998408972717741fc8719030625740c089cf00961a5430a8613166a2d8601a801d162f32e465b876b19612c562f083fd0e0a2bb62f686a695d7173c1f586df0f052a6e69d8a9b182d2b3669d817d02fe32fa54fc21f03f92a6e0be817f1725292e69d817d02fe2f54566811f14952996241843e94bb0b148ee84b0922b2f943f186b89227081c43248e38be217bc3c3484b8c961cf241dc6831921206e3128c1a8e9b120422347478bc20ff41f586750d4e17ac139470185221a3a37dc291092e212a352c76b0db919b623384448c6f112422246358b9e0fac93044df89820a2e15d86c8850b1bec3364251860630720aac61f22fd012e0258d3a8117022c39387231629022e5768ae4809717741fc818302fa05cc0bf83f30bae0604045804b02aa048c090898312560a1450787930522125c12884df0cae18d4165873f07621d8c3b98a13121e244c4858569070e138452987b30e9a0a2c29886ab0bea1c6c508463589be012c0aa8123024205fc0c1817d125619fc33e89fb00ee281c0328ce689bf05f40bf804b02aa048c0908285141e06044c185cf07d6137c3c386eb0bd21bb407f8a0b13fe03946968d2b0d12349a26fc08b0e7e3702128c04b02aa048c0bf817d0242) (q (ReplayFast.packedGroup 6 0x41a040c17f030624dc1468a23050628e41448a2b0302264c1fc85e107fa003c00f8085010229bc30b81e903ce1a9c118826f1979023629883391ad901860bf8183011224dc0be8a0d00ba0184046817f0112297c69d817d141a0ebc0c08993030624dc0b983f30bae02dc38e83530ec218d4165878d0b3e0b3454d83390a0a1e5c65787ad02c2000c04740b782fe02240c08993030624dc0088061011a05fc0448a5f02fa28341d78183126e012c2ee83f902e6023c07e80f7025e2a6c38b80b703be48a45228c9907020f8a097c17f0306022449b808d02fa28340c089930bba173c1fc83eb1af2036c06f80e1149e2a44107832281ef05fc0c18089126e023404787c5121603f452f817d141a0ebc0c089931a761b3407b8a9b1af2037c070814f149e2a443b886ef059503de030817f0112297c0be8a0d075e05cc05b812f07c60e0452286df01ed04be0bf8d3b02fa1e3436f82ca816f06040bf808913260cac1988a4f148a361c07b4061811a05fc0448a5f1a7605f450683af030624dc05b85b3023204bc1658061026a023c3e281331216316a09ac18102fe264c0c18011126d04ce08c817f0112297c56683870f1e05f450683af0302264c02586290bba0fe40b987c701fa13841f1874b06721aac38b8a9a80c305f40bf8089141a060c49b85cf0bc2016c0318a81090602240bf817d141a060c49b80631502018451c8d3b025e0b2c08c808d14be012c31486570cf607146098964825f05fc0be8089141a060c49b8133150204bc030883b147104be044817f159a02dc2b78a8902fa34ec2b98ab50b66297c1c3878f011a28341d781811326060c49b8173025d04ce0bf8089159a02dc2b78a8902fa34ec2b98ab50b66297c1c3878f011a28341d781811326060c49b817300c604be4008a4f1b0e2a6c19c87970f5a023c007801f0f4629ba05bcacd016e046638e85cf07d605f40bf8d3b159a022452f872324c20b2a05bc17f0112297c1c3878f011a05f450683af0302264c69d804b0c5217741fc81730e9e23f448389091216102419583390662293c54d8a451b0e0b2c2cf8771113a1b34295926d0e2d02360bf808914be05f450683af0302264c0c189371a76012c314817307fa17042dd8491092e122c55a8965150219243228acd145e02343a7890908120cd419c8a2315361854911408d9a76173c0be817f07d61c74391808b859619dc3c240899a76012c314818302fa02dc284811d1282022c08c808d07aa0d641998a9b0a6204bc56689a70382240c4828d470f5a04cc0848107025a001c04441339a7602dc08e817d03062504284808b023202341ea804b0c520d6409789a7159a07044838b1115ea241452983ad157a0eac56a800f003a2abc6f385f50c2e1eac4b2412f9a7602dc284811d01160464046817d02fe0ec416583ad157a0eac56a8357030625041c2804b0c5204bc4b28497026627e43258af9007615d409a88cd10ee114a09ac18302fa250424b85cf07d61c0432b8a9c8267125c01c8211105e488407e88c501221a4c007801d0bea379c557412f8b9e17841fe83eb071504660c1817d1a7602dc08e8941009605fc3c9878f12ca2c4c322864715f2016401d8c8c8117060c0be8d3b016e04744a0804b0b9e05fc1f5828905060a444fc8abd12ca191c045867910b9022e0c1817d1a7602dc08e894105222594025817f051227e43248af90076191c5668283157a1cec0458cdd00fe1d1a046c17d1a7602dc08e83850a1205cc0bf83f30bae02342da85b90a4e14ac298852f16122c0c54d8af50a521e2416584090dc21c7492a86bb0ec102360be8d3b016e0474284804b0c5205fc046832b06720cc456a8a9b1596361c16580f7159a269c39d92550382241c47e890b0232165c58486e90f061db44b24119830605f469d80b7023a25040b9889d092e1dc44b286cd0f0503de1f985d70d7a03d639f8760811b060c0be8d3b016e04744a083850a12012c31485dd02e605fc2f08797081245b41f18819103e294c48491e91aca2c4457a80f504a6023407b85df134e15d40988571156a04245818645001e10444b2843b0bea0c2a07bcd3b016e04740be8aaf15ea060c4a08385009618a42f083fd0b6603dc34789650c2e1a9c08c8acd0e9e022c33b86790a022bfa08cc18302fa34ec05b811d12820e14284804b0c5205fc323864513f22be401c8213023218ac22a40f780b605f469d80b7023a173c2f0865708ee120c57f408d82e602dc1c2916d01ea1024484879714a61eb40c1817d1a7604744a0804b0c52173c0bf83eb026a02342d98039007627e455a864b0c922b344b2874f0e021c7404586570f0903d60c1817d1a7602dc08e8941070a012c314817f0922125c55a89650c8a192456689f9007204ea05bcd3b0096060c0be817302fe0ff40c08ae5139e257409780b70266055c54d87910a6203d4914863505960ef407b8c1507b217d40a8922317fd05460b98d3b02fa2b940c1895d0302273c0ab8a9b0f2214c4099812f02fe012c07a92290c6a0b2c1de80f7182a167c05b86290916018c09a828916d2191c5668577113a241c3a841358f2e177c3d68135011903d60c089cf02ae2a6c2988791026604bc0c1895d02fa2b9469d817301ea3054148849701ee05440a683b9076a35e45c68a4b001e007400f8b3517ea) (ReplayFast.packedGroup 6 0x21669d80611312060c0bf8931002205f40bf8d3b009600f49148635059601845008593030624c4355808113120ce429887910c5205cc042808714c202241ed8289144e19243238a57161e2e52044c17f02e626240c1893102fa28042c9808714c20ef409a849101ea2b1452b40878522125c09a408582fa05fc5008d3b009600f4914863505960ef4030818312622624040879102e615a42b38565029e2e5452b8a5b14c2192c3608291144e29041c480dd011900f60308d3b010e047c4c4808b009634ec0308085010e047c0bf856714ae159452d8183126200f45308081131218a402e8088811705fc0c18011126102260c1817f1262125c14883390a6217742eb808f0f9203f46a388cd02121eac05a85f709f6104452a4085830605fc0308d3b010e047c498803d14c2125c14885930102262419c85310f2205cc2e281a100220214047403d830605fc0308d3b010e047c49885930102262419c85310f22012c31485cf02fa05cc1f5814f0116286404485c50f9a22740d09267103e241c09d8a27051200f452b864502662e54517871d0e42177c16583b90f0a19e4518413b829e060c0bf893113120ce4298862907f20fcc1fe8647172a20c4520819305ee02d4084800f003e07a430b8a54807b060c0bf89310bba1784144803d01221154007801f080a295430b843a8267053c314817f0c921914517874f172902260308d3b010e047c0bf808b1432060c498808113120ce43c8804b02fa1244245849514ae296452a86490c2e289c044828905960ef409980f48117012c69d8061023e053c0c1817f1262164c0408989067214c43c885cf02fa05cc1f5813b0922122c52b8a590c8a2e540a6871d0e42022a0a6c11f02fe060c49881731312164c0a7813b0922295c3228b950c9228bc00e828d0c5203d43a7814d1206351c083414f82fe15a42b38b950c8a295a09dc01d051a04d604285c50342023a07ac18302fe24c431481730b76124452b86490c8a28bc5ca840912121d3a043c0811a7601844c483390a62012c2ee818302fa05fc2eb893b140215ac0438aa9003a04d416580f50266124424b8add15ce192432289f90e760e3c01c8cdd08a22bec2388b2f15c104d60be80871552060c49d808100c234ec02585cf07d604d4248849724ae2b7457387850c8a1cf209ac98902fa060c49d801d051a05fc500856b067214c43c886290b9e05cc1f586ff119e17142c78adf02322b9c0448677071904662fc87aa810f05f40c1893b1a76012c0bf85e107fa021c92f8289050627e455b864915ba124407a860b0cf21a9a043c06102fa05fc500856b030624ec0408d3b13120ce42988791009618a40b98087059616440978adb023204cc07a8491092e122c56e8ae715be19243228d1113f22e5455b838f0e9e0eec5e840f59a7601840be817f059604cc2c88a010ad602044c485310f22012c314817307e6175c44e8907038203d45ca413387e6175c38e876124a504660be8183127605cc2fa8617023104be00f849501771bfc2e2408780c205f40bf8a010ad6060c49d80811a76262419c85310f22012c3148173010e02ec2fa860b0233212457340bb82fa05fc5008183127617740b985e107fa046457386a724ae17140d092670dfe23ac05d41198c52173c1fc817307fa0fac24b86fb0b8a195c37f8787001e17c40f3408782fa34ec03089890102012c31485cf07d616dc2c7858d15be2b8c043808915ce13c40be817f1402060c49d83390a6217742f086570e0223344678b110dfe02ee3a28ada811317841fe86770d4d021e0be85b70c5217d404386930c162b9a043c17d02fe28040c1893b13120ce44668b110c222b6a040c0611a76012c31485dd07f2060c0be817302fe0604040811f0ad6048449d899f15d202ec043882b0e361e6456d85f501122b9c92f852f0f261eac4668b11113a0cac2c882371495021e05d80611a76020408f817d02422ba42b5804b0c5205fc2f083fd0d5648a431a808705962e542c8925307261d4447e890b02320f5c92f87730c2a195c35341198d56020469d80610242047c0be8ae9010e2e541c9856b009618a43a8890514a623f4485817f245218d416592530b2202ec0c1893b0bba0fe408c83d50ee21b3438c85f50c2a02243498ae682331aac0408d3b00c2048408f817d15d2021c5ca83930ad6012c31487511212241c0bf92290c6a0b2c3c680bb02e6102408c83b7149504660be8181133e060c49d85dd07f22c4456d86190dce1c6205dc0611a76020408f817d02422ba40c0899f030624ec025817f1552007405d92290c6a021c16592531a2e32e205dcd3b00c20204090817d023e2ba42ee83f906c5022624b849515ce184c56d408180c234ec04480bb01020fe42ee85e90e3503de0cf817d02fe0ff41f5805b049609e44fd40b7919a20a4210408982fa05fc53181231421020603085dd07f202ec38b40619a7617741fc818302fe022452f893700c20a341488a2312ca020454d87990c2a2c5438c4081809602240308d3b02fe297c0c1893705222594040828d14460a0c51c83dd02fa28340c0899307f20fac29880b7020e036c06f80e1149e2a440d586f1064d02de044806115d62b340bf8183126e0a24515804b1a76297c14889650c9229e42b983db0c521f8427081190e9d02160a581531a1e)))) (q (q (ReplayFast.packedGroup 6 0x1d1e30f862322751d16391913b0c4a431a391c61d0c424322380cc650c811bfe26384c91ee11bee2248ad88de3024c8c38073079b0f340b646ef84d2461a374c4cb11b918e631c86028dcf187c76f46e1822a045c2a180308b1314cc279405180a201542c481428da3187c5f246cf996a1ada359c4470886168442146af80a2232402b4693998e493233cc3450e35145e2338517182118ee92c81328c6b05fc0c180508c671d0c30f89148c6314245f2462b8ba6120a30bc39d072a0802185c175061518463a1872c8c131fcc40445fd81620bca2fbc0b101560bca2efd1c10961171636980568b87189434845c186b6208c07682ae8b7f10d439c45bb9dfe131c77b45b986b60ed22dbc3bf06f90eae22d83aa8b6b0e640a145b38e660e6c3b04593860a30722c8c35b233d163e1ad82ac8ad7111c91a8d0289f7171c2e484fa8ad32efc56180e1138105ae2d3816a8aa3154456480df1385159e78086f71df1159676b8ed506b63b422a8c0eb01ca26722a5c61d0bc914c614b80a28a5710f425f4529831e149e633880a846708cc115837c8a2f168c66d8d39093e120a284d1a523121f8c0c7840d0bfa1ada280c8bb0d7113e68c4813289ef0b142588a5d10f246948c481910c76103a278c82323fd124691a85ad090511de1b0916688ab15e42c0844488a300146fd443b8a9211121f1c47908b6110a1eec2051af90f6e0058ed487b313e42e884f687af0f641eb840f10ce218c66387fd0c6206421ebc6330c5e06441eb86b887b346b43488beb0ffa331c35c863b03210f5e3fe880a87ab0d741da43bd9e06187c77d43b584122f3c2a843b188ea3312110c2211a790ebe1af854f23850eae232837e80231584008438d858a0e2e1af854f0cc90e260058ed88707157c66f866d08ca2afa1b1c5c90ac10d662218447089215245db4353a3b22fac199c5490c6d0cc6095820500ad0c6610b825903fd0c2e3c68c8a84f7187413d40bb867a02ea046c17901190b360bd86fa85970a64304428d8c3a321a144c6270ff10a0e3c8831884df492c101424d83960932129c3c118b903d624c80f481ef195c07b4237867a457a109c45f2395083e12f8d2883cb490c67c41e387221e7a0efc2551a3904e63c781388383125c38041a18a7e49420b9c1e507ee078a0b8c42923d5055e2bb81c0807b0f1401e404f8746013a0a9c3d102e105462a0882a829f0f146d1414d8b0e33a209dc2db19fe0d3c42b4135843e0672099c41f081904be1a3811682330e942c1876281fb0b9c0cb40f58936105206ec4dd082d02ee1e3808b864e02b41904089872e0fa41b68234810f15f43b040858686035417840818546182c911406184620662025c457082a126c221403d8e6a16943c2401182fa05fc69d80110596018401e812302420204025858f140e16342a58a0a81031c7431a404b9a76018401e8121024605f40bf804b00220b2c1d589ff075a30044fd404b82fa05fc69d808100c200f409081810246260c19c8531030624ac3c8804b0c5217740b985e10112022c4fc8383010e15a42b38565142628145048645010a283a043c9090c5205f40b9817f0b8a1d3c0438a12811705fc0c1817d125605cc04585c50922125c5028649141d022e0be817f017502260408d3b00c200f4090817d030205fc09189830672060c4958791009605cc04589f9011202ee2b485671426192c50240899a7605fc0be8061007a048c0b980810f2204840c1892b0302260c19c808b13f200441658531009618a42e783f907fa0fac0448a13010e1f345298647141e0a4437d88490232177c32b85f513ee0e043c389fd032617c40f0408b87060a242044089810234ec030803d024205f40c0817f0246260c19c8531030624ac3c8804b0c5205cc1c3874f0812241c1488289113a283c4fc84910c922812008c0811a76018401e812102fa06040bf812313060ce4298818312561e44025862902e61ca42c883b10022284c2b483870e9e241c484889d0812124424b8289140a283c32489f8802300f41d88061010234ec090817d030205fc09189830672060c4958791009618a42ee81730bc200442b38565140a2824322864b141e27e41c18085861617d42fb926f140500460258d3b00c200f40908123010e0ec42c88729010205f40c0817f13060ce4298818312561e441fc817307d61ecc2e2890b24ce1dc436686d10d9e27fc50580890022041c06d8084811305f40c0817f1306060c49585dd0b9e145c06d8011020d021e0bf818302fa24ac2488497140a1914507408581620c8a01ec0810f22018469d804b0c52060c0be817302fe26242988339007a1aac9148085023e15ac49d863505961644043801f092a04bc045889d07b60a24483875113f2191c5ca408780c205f40bf8d3b009600f49148085023e18d41658591030624ec2b58081131214c43c8862902e62a640308d3b010a047c0be8adb02fe012c01e92290c6a0b2c2c8856b0d5602044c483390a621e4431485dd0bc22b740438089080a022c3228b950b8617d4218408b82fa060c49d817315ce497c24b80ba811305f40bf8d3b009600f49148061010a047c31a82cb030624ec2b586ab0102262419c853107f20fcc1fe83eb01122b842088da124a6192c33689f90072332a044c0b90212134c90e87e0810f05f40c180111275) (q (ReplayFast.packedGroup 6 0x149c4ae47038c3a31f22a6c54f06c245a4074c0e9025113de005909e898b2da462d441d80123c1a15ec50709ee0c1430e8c7d115a21bc2f28c1d2326131426187db23aa1e448b082bd096a1534091800301de05e40848d651a8e23b43dc841d0e0521d6310820910e932f660e886f115713044554cb9858a0f5265bc1b9080d32d63a0872c996726043644cb1996202b40548f1699633d6c0538fca995f1a244c04cab840a32762278be68eeb18743ba4c9b8c3a32662648352992f3074455c6f5115532461828940979f153c5e746a5a35a034c3524853898e214a647c7410d91323600180071bed22fe10d88be9917000470748b191621b22643c62111b5245e310887291d3141c2ef8b9e89f313e48f247758d1223a2226c54f194105863ba8161089a245a639cc73015a029c7ae4c739f9a02a478c48598f4621645754c678e0a1b1a5facde110fa2fd44414c6585d61c146a24c63843a474262ec21d0339316e7bd80a71fd1311e0ce81198d8e04643624c1b8016286260cc0031c3d305e0058eee982b0b1c6c24c1386022502607c737180f0f143c34c018b0e11ca31acdbb043a18d25ffc2e703392bf63a08afc97f70d1467a4bf5a2f2208c4394bdd9f360c0480a428b8e820a2a5ead1bd06060d3c60e8203057609048c2819a97a72f743634bcf86be21c25e5c48104d233cc03a4bc380123b2a5e0cbc1014e02bc7b44bc19fae02ac7884bbf815a3e3a5dbc0091dc12eae7c780af20612e567d58b9380123b625c6c0091de52256163906c903f20d43f188e49033091c44a47e5903202c47f443399f2e02bc8204131899e0b1c156883d106a1f5c8b091730fc646dc06080c3081a103c35b81310a5e123419c810708a6207c3f241f786b6464c34881a703ed1c06227820d0e012da605580af1e292d861ca82f0966b1e148aa4b2f8c3a455a1ccd0ef01523da209fc399027d2c5e3518d05054a07340184b15a3b61902337c61d0cdd18c626782c90c612c4e26791b6911b133c7a5444b86fe155426d84be883b1074225840a8ff709248b2413d827a1fec4464b118c422a72587c0e3109d2c262e0869096070d6c312919301da237257fc54f23b12be690990f48a130b242844af58c423bc4240872295d7113c096895792ae103a574c20b234d23fe3a088fe95cf3cbc054905c95cb3d2405490ae95c7408c570c0a91e452b7e049805291ef2af447b4adda1ee02a47b84adb815243c2429c507060a214c1d94ad582962b5256cc6f70a0e21ba56ad21109652b360038ef89597002c8074ac9800e3b82562c41f05192b0e0059096957b458432e8ab7881e0ccc2594aaf8016413a300c449234d101e26091e5116a1f3c8d28689051a18040c784070dea0aec557863c956b0d7c8674aaf8e821b2a554c44f234d2a7610488c49077120441d4a9b8d12489a54cc00b1e692a4631082090e012a263518d05054a0a8c0184a819f9202bc88145af8126461c03882030b5e29e61e1816c94df02ac78f4a6386e2080a52cc26914b11f3640f87cc9483298c0578a4094c73ee40558f0e92cb25943484a619f16029c78d4a5fa08602bc7cc4a5d9f6a02bc85c4a59840601e41a79162948b024c3cf415382d647bc0a9873e943329140558a1894af352c02849158c422452527ca4f0156029c7f34a4f9ef202bc7894a4ba07e02bc7ca4a45943202bc7854a41814e3d2a3d1c44f0f4646da51cc0470f822032518c2c7055928be105897c944f0b1c5214a23899e14224abc957008d286679280a71f2128465088e79014e39b2508c0af0156399a507c5af02d928360dc8caa9413081c310844f0e01281e106924c940b0d6c501c621175d28062278bea93ff04b452143a3827e0e641d1820093fb153c1af88038c3e200c308499d899226724fdc4c9098e3e024fcc61d21b127de14f9232939f0b144e1c35b1383081c8c649a7a4ce24224cfc4cb236d26762638f4c93271fbc41e49898a7614fc640476d858e163a22dc76d088d027622d809d088525f631081f492cb331c4ae43d7899e0b241eb495d8586063a4a0c61f188d196e32d86b889e3331c278424f8c46093a062c8ad018a479249dc62104120d6c8c74937a18240bc1ad90ec92630d6c16183b49257187430f9122922b093c47748cf919e42ec312911c91f70b0c1ea48f78c421792477c2c311ed233e30e88ce91d70c0415748cf8c4242f241dc83b088d1646310859091930d7c91c48c7812600b2462c35b03e922ee2a7861f23b1217615d818e90af040403d802e909306e44be483f907e441c31290b0907f187431090b2907748f413488319a0201e2417c7430d122f2a415c61d1e7520665d5910089ef131c27b480180163baa3fcc02d083606d45e047018bca45d45f291610fe64694380840a8feb000c6fd46098c121902373c6e71db503168c891a523fd027604e87f5018a014a3fbc35b0c4a467a3fac09d093600ba3f0c2c318391f2616380c08f8f0d7c30f919e8f8b208c47d4789812611143c48cfc8f671e747eb4639914e18e4205412f812604ba3d7c4cf22a51eae1b98200825f320409780308f473744207479f8dc200b23cec0031c891e667e880031c811e5e63188608f1315fc02947858c3e188c8a84783899e2faa3b9c78b0e791db604986f10b4e01ca3a8c0031c9d1d3e7f180031ca1) (ReplayFast.packedGroup 6 0x362a791e7060e006429782f5099221e48c4800d081e11242fa91d5095a02d42028845088a168c31685610ba615f4329864d18160a7c3538677181a1c7c8d64019803213242a791e710f24624207844910fa1fac18384ad088a110c2d185610bae114c6dd88bb21e6006c75b4019860e062c264854f23ce21e48c4800d081e11242fa887d0fd612b422284430b4615842be86530c9a08946888019040612361a7897e801b00342a791e723aa123418385e71cf114be1af8361215d12366f591ac801b0c1c73c800d0a9e479c8ea85e70e8e46b2229c4c9117643cc6629068884317a4392418b9982087c0c5401b86be25fa006c629060e39e42a791e710f246248d287d110fa1fac3de84ad016a02cc06d84c9081a103c422841b089211142d185610ac6174c2eb857d1982194c3268205044a1a54241805b003204b44bf800d008202fc1af800500f604040178e3a80333a7c6628e8a801b003400c801b017e06340968e8a801b12340068795100a21a42298421025a14bc05f4e798a9e479c441882310fa45e43f584c921e20d7c662838b12fe419c15d8eb522d60674898821d0c3e21cc8624e6d9a7640d466090089ccf341c7978cc11ed9395e8498d611982413a6d0cda92262330483347259b7a1c9489f4ae1a26617a48a240e990fa1fac07443079b422b846d08307015202b47ba8f111e92189c8ba91ad0fd647542a64e1f8c4e3262707c62715fd18b62bc862c9b430c1c6d08c991bd737ac8a38625219d37ae3138623219136864228481015a0c1c64c8a99000e301677886271e052a667db86271fc50c1e18385f1180a02a40568a991e21301605683070be217b460284c906a63684311800b2135368618380ad0be217b4602800b212930162648fe31b423f723e6c0a91ee51c96660906e89ff02b47f0430789fe02a47b984ff060e17bc7208c988c5f216475e44ff854e13fc57184ff0a060c1c0548f750a9e17bc6d18f6e8c5b0d8c2794503815202b478844ff8c5e2efc3178845099212b405685191fc6348c68f8de110f24624207840d0892123422285a30ac2158c22a857d0afe37848ea862d0e4a140c27f87cc90ef36ec73b47259bc221f43f591d50a9e22ec8d68453025a25fc3928a8c8c5b31b454391ad025a18b2317c84509920c1c25680ad0a32141c44984b10892475422285a30ac2158c22a857d0afe31b4543862f207a46b431186e78bde40da317c4c9095a02b428c8893096221e48c4840d091a1124222812d193218b6317845310ee241c0ab871f0e4a31bc0a78c04860f0c1c31680a9015a002c788462d860e02a479a4307908a12b405685191c1e1204340847d0c5a0c1c0058fe0860f326410182b7069e02b41838bbf1fc602b43738c37099237842a7887d0fd625fc73b46e7815a00243734307899212b4183850711262f8c22484550ac21112316ce0f108a19cc23e84c9095a02b428c8deb089211142b0909908aa15f43268fab0a0e2374634862d2125383e7078e1f193139068a286232299387e056800b1fc6188c7ee4e0f899202b46f58449088a15248f391d52132383c7d791a11f65383e28388dd1bdb4254311909a9bd71324449840f10c647546f585071f1637847d94deba156378480a4de586e6347225ecb650ea612f26f1c4c9016a10144498a8708920f646eec7530c99374e28386a4987706e455e8c3a9ba31d4c6a54da38c461f9a6d0c62306a5361e16d91b1033a075c113836f1b0b0c5467f4d81a3aa46822e2c66d08ce08c42e2916a9afb0a840514d7b800a37e26bcc75324521ce468683e908690a263b582889adb475c8f34d6585b645aa6a5c1ff04ae34326a2c4cf13fd350e3a98bdc9a0b1b146b48d049a6b133c4724d2f903e2342696c4670ca52ef6112807f0cda119c3998652970b000c72b4811816a0a9c05984c9080a1aac16388d107b20bcc41e8bbd0fae197407d80c323ce047c56343dd87ba46bc1a7820104060814120818d10222e121eec837106a204c8d283dd170934ae1e887869a5318940fb4d278ea62d942d687368bbf141c26385df12d1266e28383050ea634741a78b9f238620dc2a488d913361cda66cc62319b134768e3820297bb1b24362845517b9137e348835309be1e4268ac22508ce1942397c6230e5d2ff6182850717f9343e3128c7c8d4b188c3524cbd98fa0c142838cbc981f483c4bf4b81887a194c326822924452d963a98c0f245121162648443088e11242a48b808fbb130437cc7530d91130e31288da8803189420042cf917e47dc1be40ef8a0e0c1463e8ad9142a17944378c1d09860d443ee865d0df212d41678123108a000c5b280ee9a0b14f438c4b819702479a681c35f1bc247048d7418b87d60fcc0c54cf9a14e188c8524cf78c4638e267ac21f04c52ace660821f07e60fe45594ced99da435431190d099db189c312915699d7052c0944ce98016428a66ec6270c4a4562584cb0910a933668d691930fda336266dc35f21bd3366073812899971e44348438d898e0e32662c2c309920e2a660c21f1ae900461f585d707e60de40084cbf9aee066262dc0011c2d2f7629e84f296d344140568fec95fb442c056900091db1e1c39b46098c12063231ecafd0c790f761ee818c8fcb002c7dc44f789ee1f923edc4c9156d1ee61828bdc8f23331c41191fc8a4f))) (q (ReplayFast.packedGroup 6 0xa9c05980b52002266c81785eb22660af4898502f81b612b415380b3016a424c15e9094a02b131c84b85eb2269400647590989fdb425c8a488e9000e0d3c07c8efe9fd317a47f3c5f121213f4687a80a91edd3ee660884671f6b1d4c32686531f2f0a7c9114adb95b63daa7cad06b0c3a41a27c0ceb9199e3a2c30e8cc11d6d3d6e86685e921893d2e7b7861d1ccd32766c18c9c9c3f00342f685e92266431475a8353177a187489847cd8ea6194a183c7cd21f103a684d85f122990036074800d207903a6183800d204603a470f80e9001a406464c8acd0c3e39b279dcfa11a423302792c0031c8d3c7e0cd819d0392089a78dc0031c913c5674f8f118c3e2802783ce5720f13bbe39290cc9be336848624101a19641b4559913c807f1124161879112ba064406080c3036a081401f81010256015c0198df09ba70c146e94edf860a433276bc20f06f93b560018e1c9d8f002c5c3c5f1201d03a60068b0901d22b8a584cf23014e3e3a352c4c70b730b143c8885481d30034005900f001a17c481d83050a0e1a94373400d801a2e1c7f180a71eea132418390fb01d207ac2dc90711d8e426c58488da9d8f0034074830721f62e1c7f180a71eea13242dc907103d6236c6f58845090237060048f028b730d6c16185b923c619948a08ebf1b0315243364bcf8c4245025c3c00d01d20c1c87d800b21360d6c0f585f1229a0c14662800723261524781874d1bd52c262f78dea95ff187476348e19f06029c7fe48bb8576030a42ac86711062ada0c5c61d215103a600690cf001a0c1c6e080e920e2062c8a088bb213617bc0ef914711c20b3c42a48e1841e17ac0da81cb22722b1472848bb801a0c1c0749071031645046e0800b1fc6029c42acf75099221646dd8ebe81d3003418390fb095a215457f8f75014e3f8c005909b0bde451c07488e10be2453428c83050a0e1b7400386671e06098407c8d3f11762e1a074c82301d12bfe18390fb159b0b0c3c8888310ce1f6a42ac00d060e43ec42a8fe3014e3dd4451c2c31995215600683070016426c8d6919101d3001c78190fb01f217c41a78b9f229900662408844801b0c1c00680e900323d4c65985ef20fd006607485ef003115360018e3485170a2c259452f8bda43321c6c00b1fbd00660748307003214bc006854f071a189c7a485ed014e43346628a98871b0e340538aff1e690e361c68fab237a17b47f0438d8a9e331400585ed213107de0018e3a81d30c1c0fb80190a5e37ac85790f5001a3d4c0538fc10a9e2154074854d242507de00c8deb001a0e340538f491ede2f3c7b981f71b010e3600c83070a5e37ac2a788a3071a2b342f88fe0959b0c1c00c852f1bd6153c4518acd16124332566c019060e14bc6f585f1071915363f7854c871b0e347d58b0920f11c1638286c2871b1f2c0fb8fb6803300341838019071a17bc566907f1a9f3d4c659c0a718c9327674f8dbb20b931960058fc0959b0d7c56680a71eda3cd430f8affa37a17b47b948779a4221dc7d046118c3e1842566c5ed06be153c5668cc51fb63eac434c61f23790e3600c800d0a9e0c1c3a3838d10d23d4c82e90f321ea2bfc87891e50d1222d46a791d921ee13048e882eb040a32ca57fc0a71f821f9c87c8d4f23b2319487b4869871a00643a3800d0a9e0c1c1af886915fe029c6a791d9235a3dc4145c4c105152bfe1af87470a9e12b405988a31dae327457f428ba322020c14582ac993b17c483787251b7a45148e88dbb040a327475e4aff95fe131c76a4ed78a9e0d7c3a38d4f23b246b4260919101060ab41458804959b3f84005909890d300341838869014e2b347b54e418bd243e26c0c5f11e692bfe3a38afe982706d40d9428b85161cb2434c54f06be228c00c88690be223ae2f59136914721c46628fdc90d321a42f491311fb2304c8484019801a0c1c314818b1146006482e8e67014e3e8447585ed0e490066451800d060e00647a980a71b01368e2f690f89b033f04003883b1de500664518019001a153c1af8d81014e17b47b98cb50bde3cd26c0c5ed0bde33640058cc5213133667f08fab196b06e41ee48a3860e062c314800d071a4174733906b06be029c3118bcf1f421f2c39285f11cad0e3618388a3098e0e346f08d8121e9228e006854f060e228c7a990f5014e188c7e087e721f2002c2f8907e91470d7c006854f095a101445180a71ee23dbc31191ad0d22020c3c8872d05761d045ee48a386be0c1c76a8cb50be233646d180f904c234fc0ff8379040a228c1074cd9901646948c88be51c82188c5cf8fdc996b0d7c2a78cd91fba188c8ba84df23c232d266cc35f0016336484a4ed586be450c7ef8623179e1f2c8a485f1212d145e28b866c9da3334c3264e79800e3f02475c8a90e3f0c141d74019860e003400c871f060e003456680a70a9e17a42f588ea9b47153c1af8da31fba2f3c7f04da39816331618291a29817001c7804acd9ea63dbc2f48bcf1ee523ae43490f521f2368c7e048698a9e0d7c4348fe110e23f7245dc3bf06f121a61af854f001642644389094900b2b7484b88eb1fbd1c7e2a790f11ed644cc1af80a710e23f6489b85f10016424200cc00d0bce006233bc0071f4118b60038fde8ac7000470340199ed6029c7ec883b159900362a791e723aa00640068453a35a006e313861f218d) (q (ReplayFast.packedGroup 6 0xecc46e8723026617ac05484b110f21f8c21990c9218a416c25e8003219638d490b81cb16d910ce0738081001a04cc2f884330992131c1838ae515ba17bc2f58fd115b6189400387e70a9214240548ecb088a111c224847f15222d947b645099de61114223844908fe2a445b290f2886704cc2f7800d026617c4073808101de141c42784b1089221e48ea865d076602a42f591ad0e4610cc25e8fd122761d4c32686531f2e211225ec507096247548d688790fa2039c00684ad080a18947a490c71f721d4c74b8bdd057646da219c43324263f448998509228510ce7a490c50a12432a1d9d0f51a1e42ba077d14501de4332099c0e70102002c83f907901523cd426480ef212a001c42284811dd503be312835281cf020400580db01de04cc1d984330bde039a219c00d095a13242638ae715ba234c21980a906e6341c6e1443383be02cc6c18c6a81cf020407781330866141c00583b3095a036c28c800d080a213c25e80a906e647b407c825f036205a415c80e707b21b042df8b8a81cf2c040738be2897b360c64e905d089e33048794433860e36f4392906f099236ec31743b383d641fc84c85b91e0e02a4283844f11263cd2099c081001604cc2f7800d20fe0dcc91e82bd800e3baa099c4ad01b603bc28c8081001a0af425e8507026613242638fd115ba17ac56d83b301520dcc8f680f91a3a095412f8ecb02d23db4351814b0d122c2a1d9c4c101b602cc6c1901521e6187438084071d3e06fc0038e3b1de609842d74133897a141c15e84ad01b603bc28c8081001a213c258844910f621e48ea88d9234a462400385eb11ba04cc1d990f50b763bf21d9c5eb115a0ecc1b980f91a3a3bea1d9cef321e6110c3a9847b1da104ce2e083b3026643d21d9c0a90f560dcc10280f9249a3b2a099cef321e209841d981330dae1bdc17c8e3b0ed2199c2198d490e29170687b8eff0b7709848f644bd857a03bc040800d21f20dcc07c8c0a857b03bc040800b001a41fc05487ab06e63cd410284c9193221548dc8cc71a3a493484b40ef83d6020400585f120fe02a479a84c901de16e482788591e0d03be00685f10016020483f80a91e6a13243d5820523da0dcc2f68d61193221548dc8cc7000e088c9268eeb240e0c3c84b40818b7603bc00585c10bde020426384c1057a03bc2dd800d0d3e141c18287dd100a1d4c25e835b23261c0e31088b0897b431c3918cbc8103002c07785bb0b8217bc15e800b01de16ec2e0800d0d3e141c18288e90962213c1ad88830892416c41185eb18fa0aac86287230576214c2228443218e066c865855d010212f234fd14520de130c86642bd801603bc2dd85c10bde16ec077800d0d3e130426387030a0e0c143ee88050ea60af41ad8875232622c6312913a857b036c25682a7016602d486482bd218d201636486c305761bd415586db98921b6a3eed0cb2392450a381d145219a4524312835b127646b489f91910dbb1d4c458469f81de036c25682a7016602d4006869f0a0e177c18288e909620d3c1ad887b2192432c46c82bd0dba431c3b48dd68d3f03bc2dd9145160643322e0d07921320d6c5cf8cc5000e208c2a48eeb0b861d3484a45bb81de036c25682a7016602d4005800d0bda17c483c909506b6189426191ad0d22413c8c887a7153a467c40282ad0b82424c15d87dd11b916e68278d611b763a3a077c00b01de17bc06d869e81df002c06d84ad054e02cc2dc898103d602d400687030982131c8178fe9000e16ec2f5899b17a603bc7ca91f705d647440cd86c7035a1c6410185dd06e234ca5e9cda11fda44ca2ddd06d1b7216ec0ef8bd301f140be78390952132425c7f6c61d19791c0e0f580db095a0a9c05987031fd223a4003834f040603e412a825f19ce0b3c7724fe99b7a41bc8fb81df18d7370c5e9c371059d1c0e78390950e0642624c0c1eb0bda3fa42f8904f1ac23c1c84a8dbb0c3a3a3c2278353234e131c10291d1212d16e600580db0b7217bc34fc00710763baa2dccfed0bea1a7c2dc85f318d613044c091450a0e0c140038bd31df9260663584c10d3e3fb42fa800d0b7217cc06d84ad054e02cc05a89810a0e0c144cd82bd000e3bec5e9c26101f207fc1a78205173e220441b82bb11b22f4a4c0c4c1001a36f480a913f0d12479430e88b50d22260420350159a3a088c3a983710d920b8c1be8d4b84aa3342635c69f1fda17d42f98c6b228a23a4003834f01f23bf2635c69f1fda17d400685b90be6036c25682a7016602d463588e913360af4003834f01f23bea635c00d0b721a7c7f685f50be6036c25682a701660d4c55e88550c3a20f40038791227e3c0415d8d1d0ea609841a786c90d8a0abc27382f900061c646a48e4e8b731a7c7f6800b095a16e426390972292141c18280070b76098407c81ff069e08145cf8cc5106e20f441a854911b245848d284450db606342248c6a8d3f3fb400585f1212a1a9484b8d4b09821a7c84991b9080e1a248f28691116a26063c884df030e260234fc00d0be2358411187530d861b2436f83450e0e1ce439b83710aba155c1be837f0432116434f86509a9700342f8800b0d4a425c6b08fed0bea0d4c42a91b9000e1e4411187531dd60aec6a586c504321b7c384873920030dc41be4fed80163fa480090150b73002c2dc8feca00300347f480db095a) (ReplayFast.packedGroup 6 0xab417c82bb033a066c10f82151b5e3bec7248d4d06e21dec0b1826507a500fe02484c9001a2af441e8815108a005c0c2803f018221642dc91af069e2f541018dcd0d023e02060c6cd03d620f40c280b5054e395c6f88303235e2df4468834f05760404002819b1a3a076c724403f83d6005c0c28049099200fc42c8e1f1b7a36ec75e403f83d610846f840178866005c01f904f20b601242648abd242616ba01fc433002e416c1ad80490992211455e8009104e3b948b3848120d5005e02482c309922af442a880d107a1f644ae82ad018603041ad8121002e479c43c9189081e103420d803e8b5f17bc83544df907a47fa219c433001a12b402484c9080a2af4566883d209e17c464c84df0bde3e5226fc0b5177a3a2c1d1812d09be1d4c68e91a917b910ce0068049099202d42568405108a2af45668009107a3b94240847b06a63e545de8e8b074604b421985e919a6137c3a9864f0c9a0814224895689bf02d4153906d07b20bcc5134433801a0124256906f060646bc408834f1a3a41b21eec48104d2110c223807503fe155c2528daa82532f948c991a505f2304c0c640cf84d212040ff844300ea0134679409b8e820f72024c081013616fc0678049086604a426f44079106219c1d9c4c7156d04a626185fe8093020404d85bf06b60ecc0c391bd0092188428440498102026c2df835b0766061c533883922f2459c2dd8009107a197406785ff009212cc2a48445088e19b422484810c1a3972024c081013616fc1ad83b3030e299c41c917922ce16ec1818837001220f43f788d9019e17fc002800d0982131c2d785e70ea61b24361880505ce0bac17086f5095e341c7038ecb0f6a1b64094848100921da40a4837d0e720f0403c409b8102033c1d981870baa16ec20380810766061c06785d50b76170401b85df080a0014004862f014e381c7658269090201d4221844701363562317c83b1db1183655e840f107a21844318b7d235e1ef48ea82bb096606740908205008d175604085c10bbe142422785ff054e12b430e83530bca47342639161102616bc2058bd5086617ac0f185d517ce107c05382050a22381a2ffcfa1014e3cba2efc6291cce029c79d44df8bde16ea1eec2050ca5033e04083dd0b76033c203c5ef0865033e04083dd0b76033c2df83b3030e003449d8a670a1220f441a8abd234a130426385af0bce1d4c0f186c9037221721eec081019e16fc1ad800d0c4a170c49d8353233e208c28484c10dba16ba0c3c1871fc1033e1d98081019e16ec2f385ef03c610cc65a8cd9030f029c7b940cf81021a942d783b30cae0f7421985eb03c6033c284861d23ca1a2426f869106a622d43a08791080e061c31f40cf801a06141538081095a10141118753019e029c5ee82bb05da1e441a287a910a9033e3a98d1d0bd602cc6909015019e139c3628bf90e320fdc1a48d0d03f206ca1eec657001a020435285af0766067c2f983dd0a12187445684df0d220d4c00491910eae1e4426082bb0d8e1c3c2ff80a71a0e3dcc2ef8eca8bff34847f08ed90bbf46bc903834f04050f7600680810d4a16bc0c282a7095a10141118d1d0ea60d3c1ee80a71ee62f748d782ed107a1c3c3d48abc87bb003468e834f0ea60a9c04084ad01663f841ee91af036a06dc41e8e11157a130436486c3018e183401945c190ee029c7978d071b7639aa1d9c0810be210cc2f685bb1a5216fc1d985c11e9618740538f3b0a111706040800d0bd2078c2f685bb054e12b48ba83530fe6130426385af0b82142434485d5014e3cbc6838dbb1cd6113c32082051ae234f465f45d581663e8463191d1195639da2e0c6290ea6399c36480a705d63e822dfcfb7014e3d22219cfab014e3cd21d9c0810d4a17b42dd84330766187428443b3810200342f481e3037217b425684050b5e1d4c00485bf031e063415d820517ba029c1d945bf801a20344058abd2322130436486c305761b7c61e82ac886702042f481e3037217b42dd8be50d220d4c00491a50f22131c0c682bb0b5e081465b84330a1116ee7ee80a71edd16be7ef80a71ee114267ed80a71ed910ce263800d0bd217b404084ad080a0ecc0538d430dfd0ece76c8dd11fbd078e7ec80a71ed504ce6ad8d1b0396144410a8ed681df17bc8074081810203bc571813303c621141d9903709022b221d9cae31936189421941e381de020464c8ae2826702040778ae30992003442a8abd193204cc81c8ec703c6002c80785ef206e326c31290351bca40620f1c081204504ce46a8cc70fb21324040800d0e3a49341648b830182030c0f18b0e81df03bc1d98132897b4334310913e89631c8c86343b381020ecc312861d086739b480c40ef810204cc07783b3a06e17bc56540ef81de003404086250c3a406481a8ec7133640ea077c0811d8e03ba099c00d01021a442f291cd1046197446c8ec72076141c2ea40ef810240ec2ef903881cf1a2431e85fe8103036c256808101ce10cc09980ef0992131c5738ae515ba17bc7e885c30c4a1e9c00183b3236206bc09d43b3816623c471d40ef826617bc04080e7001a04cc2f880ef0a0e12c443c9189081a106c42784490cba12b406d851908660ecc00380a90bd6237439184bd2426000c8358fd11dfa44ec72584450aae1e240e5804902823ae46ec812d1bc512f607385070102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c09680f7232a01c423a824104f636bc3a991c481ef35846da85cf030605fc2f083fd07d6339c2418279049603dc49780631469047e0538d071a76369408f82c71b71047e15383f307f20bc42eb85dd09ea047c2658db8823f05f40bf8a43158e047c08e86648023173c0084981841605524abc95717b60384567495781ca037c57949258006348248bcca50002339a489c00b1a41237e31288de91ef17bc24148f186062222474c0231249139627284eb06fd23661a488a98536079a03ec34700f9227e2c084f491270724168819a911b066c0ce81c71a8121ee6cd871890ef0b6c36348638a7e03fa430c19b1a660672133c53f04cd217620c843090b314d4218485385420292427c1930d9120de1d08760816f02dc24748158ea61b12408c29d04690c7e13080a9063d1f7610a87d383a606623e2c7bd0fa516162c284f48b6f0cec2db432986b60ca44624287899634c48db42118996313c92691b701861ae41438391042248640ab4569962a07ca2a8c5510ad1099e06a811684b3099c12c47b5915241ba3d4c5f10a311e261b6825f04051cb618981b28ccf115433343638af20d8c27a47258e4a421484584cb1e651c963928b7b1e6d1c9626784c921411c3e91885608dff158436ec57b08850e060388a0f00e90cbe1c0832e828b162c0a24169815a05a2282c58502850cbe19785048db31504389469f8d921b0c2a083450e311a4e34a868d8ca21934345c3a50b061d82333c5330ad518f62bc85330b420dfa317d2352492111a306c33b067e1b12196c32d08ba057c22345df898e22322eac2eb033517060e98d4c817706c405d42cd8f260b32165c4a7059516e6310889e8a07189c601424d87ee0932065c627019513fe3108cdc84b309641be44c385360e9411d4433872e0dd2217c0f91e0510863a9873687bb3ae430e8eb683df087c8e840ef83b6066a040c35f0a9e2b5200bc7c50e5900360408017001a033e5df9022801b033c2648abd108a003400b9213206e1204770800901dd00360f78185019e005c80c8e6d001a403c64c861d0dcd003600b81ef030a39b4067800d080a326430e903707ba2eda0f7c0cf0992005c80482c310aa2b3466388232032064415681ef1931033e0408017161103062178cd4802f030404080170092132406788f70505033e00680c10102005c024884508ea033c21080ad23da17bc2f582411fba09ec7ec44218182020400b80490992033c1a9861d06ab17bc87a40cf8102005c02484c901820d5414180cf030a216443b80ad1939033e0068017010203041aa82830092211464c861d019e02b48f686811fb9033e0608081002e012464c861d06aa0a0c314907f21ea00240678ef286ab020400b80490992211455e8355015a3eac00492131db212047ee435586aa41fa206c62512250306060840d015a020400b804909922af442292131fba17bc2408b94881b030404080170092132455e884506aa41fc2f78af886ab0024779848115f1030600b8081001a03041418101015a1eac10f8fda820343cc6c18cc08183005c0408283018217c4080435189fe43e2060c081002e0124264800d020203042f480ad0f563eac7d08fd9040a30ea141d0af03e302b47db41018102005c02484c9001a030405683730f563e847ed8d1d040a21543498fde8183020400b8049099202d400684ad080a41748798855177a1f6474f91b705760b246a190f68093140c7e080a71ea500fe3a98d0c802f012400b803f0182132442c8101193204c62f787228203061431a8c990bde3e02060c081018201241ad8131007e003426480b5095a101455e883d055a484c15d85ef0505030601f85f1002e061402484c91dde040486385eb218a2af446a80c106a2432a060c049099200fc2f58abd107a0302080c5eb030a36840ef800d0be23bbc26480b5054e211455e88d51b7e07c40808351858e34d20f8c8d303e236bc6e1836b200107c610f808d8ea6193a01fc00d0092132405a8081095a101455e883d007e02341a881f106b6299c156813121260aec6a1909686a300fc02484c9157a20f44138351002d07c605a84ad20f2431c1818b7d11a20aec6a190ca811b00fc02484c9157a20f44138845002e02340f8835186a2245c83c4351809221140048af5193107c62fa80490992003455e883d002e02d404084ad080a07c41ad84c3055a04c415d8351227e350c8a443518bda0a0e89d8d43228507c602484c9001a2af446a883d108a005c86380c121960b1c5c182ad0e820d3c5c0873c8183003402484c9016a12b420287531f722f7474b82bb055a46dc1a787d1245221e42a491e6811b3d6c1ad8873055a189415d819d15c208142f6848103e242641228f00807f0124264800d157a20f44228017030a101401f85f50c6a023464c80c110b216e47c0800907ba3972060c6cd1cae46bc1a782030d0217ca046c0170c6a061402484c9011a216475e85ed1f023262046c049016a003400b86350746211401f85f51b7e07ac2648abd11aa20f40c282a7095a02cc04084051cae1c9400485ed19323e040968005018210341a7835506a22acc1ec81010402080c6d68db11b5e3bec89d8e4915160b1c35b821b240e1a2c3468283148602340eb834313091036060834f0402080c10f821b1b5e3bec7249207055f0b846b440c1855e) (ReplayFast.packedGroup 6 0x1f343a9864f09461b0c37c83450b9215742108781197e1a741be4cd980163f5a5a1c0231686390c0dc8e288a0314041564cd58c3a362206ac42d12b603bc0ed80d50069178e21584170a7e00ba2f0c5d708ae11742f185e1088d0b4e16982d706f9333e2af843e999b0b14280919a9983117c66680f69673117c67782131671313e30e86231f05310e30e91e50d12474a607c54f181e3782558c0cb06c22ac204dcc4f0136228259cc419082a126c27248a191424932133c85f12b610b493b80ef03b60134129c0350686099a03fc07f04a630da546c37106f929ee025899b083129de13481ff064201d24e5c09307012306190885309521052139c295078e06ac139424b83b610b412543f98ea610543e683f90c990f3603983cd00e919be12488df118219ba4d5c1b7037e3ce24d2c9cb01d626aa447cadd167105be0b780fe8fbf223c3ef4935892a1eda2bac17502f226922b9c17b02ee24d22b6c56d0ae615bc2b88a7a8ae715b453b8577188515b62b685730aea2a3265fc7790efa1c641fb86a6996f0ee40b04cb5854607825a6cb431c4e107c8334b439c4a41840dd904c95e738245798e029663390c0068e5293631e345a145978b2a165c5a6434b8a8a0d2c38c48e9933a23a44b0499d804200744e94945966226c400f89448bbf177c4ce90d2820b02e40824b478b2e2d1a656c7331b8d32ae25582a50cc5329e2e585d90a2932968db86b9193b1f6446b4c9b88ae0dfa389c6d923d61c4a5edc5bd1bbe312c24d8bda9907084c4cd847b19dd236617591d10baa23643634c6b99ee38da631cc5511c9313e26582c91959014e0298cfb00a911b6118846d0f99313624d84a900e531261e18860987b16041bf4531893e14c261dc00d1c59308e0058df49817189c6534c0386ba0ffa0a1c0590286194a5f4c3e90626079a0e8c1d1035a06620e8c3cf11260a4c1be892f044e074401282b90356355a36ec2d1004901be2d38be90ac201bc36e4be98b4e2fa2082c32b01ca04122dbc3950b6d2fce0fc8433856a10ca5f3c5a309320dfa5eec2151b3e0df2489c29507ee0fa4489481f858e207c5be4bdb933610442ae844493b71c4427389da97ab30dc68a8d11182114c6036853097a719b460885a308ce03dc07a84190a7648c41bf4bc7858a081c44046058dee18125cac24718992e2e0cd803304ce105a5c1c34703cd2cd60388b0f00f1239e4739032965f00cc01684a908611b3e367840e8f0b1e145978b3496574194162912a95f3102c570c41f1c891ade62a86b6955b0cf41be46158546185457641618b3e019c3348160954f48ec14983e504ed26be1bc82f5078207fa44ecae115f23c323afc75f074a364a148ce8305223a2228ec4d908310f860028e5082b70e6c1be408f9c2a056c04743df97e60f7c1f081098a3a04221cbc39706fa0dc411d44b9872612e22cdc59b090e22724ccc1770aee308c0ab459d8852105a211c5fb0845122e88c835d216d018e0ba848b00c616740ae4321894a0c8206fc99901be26d407589ae81bf037c0708b2a93332ab44cc80e5154d023e24b808e97032e045bd90c7041a3a5a5c0d0691d16082c82d4b7b8412081c75b41518d9205425b6c39507820df2293ccef247e149c07b4b2789aa0dfa58dc5dd0436077c3c4889306f91c9e39381f48c7b312c31e8440962b11842eb4b0f893e214a581c06f040634fc1bc4af9860a48aa57acf2d03763cc2579c1b91c092b9e1af835b1c712b8618083031e2d2b767e78fd9083e384256acf5f001a3da2565c35b06ba412a564c0091e012b1e2728416957b11c420c4ab7978e0642559c5570889177e2ef90b909963d1a4cec99d217d2ac64138a9d8fde049a4fdcf6313f63de2548c3e90469290e1488ea906b63a22148c36106ba3a12048c0210121023e148808e91c70fc41fb82f08b1716c41e888e2850b1a2414291cc839b07340e7837c8287162c1d38142946b109420a425980123bc2008c01104b1139600884e4911b004444646678022199a317c0110c5d15ae008856a8c7b004431e45b7802216da196c011065921860088860944f00446c34a0f80223c7a167c011059d26b60088cc08897004422543ab80220eaa119c0110465266e0089240844f004411345c1802217024c2c0111b8524be0088dda924b004476e49178022481a489c0111a6d20b60088d768e2f004469945e380223642129c01104a517860088d8e8bbb00446ba45d780223632012c0110049173e008882c8aab00442aa415f8022057a293c0110bc5100e008924887fb0044201437f80220dfa1bec01106f90fe614f8d5c86430134921424b8332066c20a84170c92186c2f4853d0d7e0d1438b4183854606620becc83149900460c1801102fa001c190824b19ce345c0d6807087e7157c223424b84963292008c0111a410fae10f8198864335840088912863b0b14294424b924a0046056801083032c6c4a1801f135905fe5938b4b00ce2ac2008c0111b0504de103918e802302bc008411f8586149a07bc45f0829039e30e80e680230a9c0088da5001a029c08f83f9030605f41f581811a0e34ec6ca813701fe03dc19081af036200b4038891681ef06040be8d3b026e03fc2f083fd063a17b42f480f6826f17742e785e107fa144c2f685e90be203de3538da91b6a060c0be817f026e)) (q (ReplayFast.packedGroup 6 0x704535404f8df20ad402741c1892e04e62ca83b6809f1d4c32680390df20b7402792090d8605845fd80b1054e13f41a2843305321c6428f869f069611241ce8205057618a4355871d0e7a119c8e28203046a481440883e904fa00d421a86570bde04e413f83bf03822d34140812d1be6008c010842285031ab41408423131a26444c784950b2a0edc4cb42818046064451c8df2838307044c5893314e229a45368a7314d628cc52a8179066a1e4c24b85950ade0eb463d41c185021e3c25c81c1054a2482140c9d9017230ba0e0c903120a351c52981c113ae30b400e84cc84ff0d9413f8947167e2cec59e8b370aee0b3213fc27f0a4612543c784b91332241452981c116aa16545a4427f929a252413f894e827300d41c2832b0272251c473828086570efc1c380b908460cac47384c90f4a402a1c3c8e91c363864473880e870b00d41b2838507261d2c1c8838714b50e4e4cb839314e50e1647e8905109a294c1c281c1091e24ca1c2c995070a0e4e4738b4286cb287450d892d143e28845128595090e05ec1ba41398a4604e41c984b911fa24144268a5306ca070405c89b686cb2ccc58f83ad06c9148e5a88b5916962d742b882cc850324b448e894b129e02e414044e18b2a148a152c0b912de25ac4b989610b2a0a921c2cbf7173a0e14538432b8656267401089d913aa275c4e8856f059b16541664423924e2464491892104fe24a2195c42313d227bc4ca89e513c2275c3c7856f02ae1654270832a8847125c34788c3119a21344148423139a26f44c58385875a0e141b244fd8ea6193427e843d0e7913f621987530d861be41a281610e3217241e2867d0f0d10ce3a9864d084210f437c875300721ce427e83e9043210ca291c487076d13f637c87530d860d1401c864d02c22fec39c846706960e741be85b706e20f0c1b780ff046a0bac1f980b288130c1440241618ea61934361870708110416487891109c2351c1c88b5902c226e40828b2c89472d4c5558b1f196e2d12204c45908c60dfc2ae877908410efe57989ab15e90eee36f8738876f14841ba43918ade1d221bac78f0ade0dd21c7c29f0d4d08ce1ce823104660dbc17643758f6e13843a4432b82f6148c49a41058a420412185c5c70af62d9214cc3cf004905f62bd85a106fd00e63a9864f0d86181c01c4177801a3ba2075c8331246246c033891e81cb05f44c380eb01ca260a01cc7cd02ee10842bd80390ea6193c2518884850315bc2698c930e9105865428aa5142628f452883b702c100e63e6817708421be43a98739072a00e4256864f09461b0c1a286290d561c7428f85450a8214dc15a800d0da60dd420b843d0cae1a642f786750b6e0df41d483c301fe02cc05a82eb03c23f3c14c82810b3e071426940918b3e0242174c4ad15a905de3e687530c9e128c36186f902ee15ec2d2837f0e1a1c1c67341778f9a1d4c32784a3068a48a41ca83c506fa1a7434c81770dbe2d920bbc5c9197d00e63a9864f0d86181c01c873d0e721b7c67340398df205dc063803902ee02ac37c83950ea61b0c32786070f9a128c1a286290e3a0ba41f483c507862bb491184210e32119c3cd83bf09fa03fc0c18fd685d31be416e83950ea61b0c32786070f9a0d141be869909460dd20bbc6f9056a05da0c1c51f0a820a620bbc7cd0df21d4c361864f0f020e54303803909fa0d1417681770a8a060c34c837d0b6e0f0c07f855f01650a6614c80eb01ca268c4d0898304fe26a214cc9870532166407089a5138a271c4e4878d054b121c4cc429995a22b3c56b827f8b2a121c3c789988307128c0c186a682ef1f3437c87530d86193c30384a3068a1c6430a819880731f343a9864f09461b0c37c834505d21e042bd803906fe169439c83950c0e1c6430a82b503320bb201cc7cd0ea6193c25186c30df21c3401c83f1072a1a9c338873880731be43a986c30c9e0ba43c087530d861c1c29b85410a8a1c3428f87cd0af6193c25186f9068a18a4355871d19ce1ce42da803906fa488c2db8b6d0d4e0f0c32b829918da31bc5b78ba91856278c5438c5117c62c041c9827f0aee05da14cc59f0aea024454a8a9714da26445148a3714fe2934505839104fe05de243832b061502460bb80b913aa27b44f589df0f1a1d242cd8906807309f41518299054a15cc2cf8091186a2ddc4f58b5912ee2a5419a802300720e3c05c8afa81231e3c3a48903120a242440b87ad09a202444c88a29144228dc0bc8391066a10241dd8a96812302e44ea89bb124e26d401c8495012115ce636857318de2dbc5a78ba913c62a1c3c78391066a0eec5e881568f030d142109229078a0e541be869d0d321b7c38c85c916c90ba63a9864f0d861be41a282e90f02147c445842124520f141be869d0dbe1c62445c7810f9a1d4c32784a30a3e15ec442c55d06fd1e0637c82e90f021be417582dd05d202d43e687530c9e128c36183450c521aac38e8cdd0af60dfc38685450a6e1c1c673873906ea119c32b85ef0d3219d43cd8cb506fa0ea41e182810aea167e2b8856f152915d60e284d085032ea42ba8c6d160231bc5a789e316de0a041c8859f066a26c20e2c8851116242c4838749161a071463f43758d4e0fa4669837499cf1d4c327814f0ce235e266ec6f905d21d4c32786c3068a108491483c506fa1a6436f87868f03) (q (ReplayFast.packedGroup 6 0x12962528ee5001212a2252c04b094a402427084a920ce179c2f4906b20de100482d851f001617fa28fc4170982340c8388e8b082a112407b80b5025a001471384fd107a46bc5be834f003e080c100899b04ae08fc3ab815689fb1f043eb804310ae02fa270c4a909a34174266c0ad092d12e66258ddf0b7a115429d84ab88fe0dfa252c4a50953419c2f5904e894b4194251c0af092d126e62584610976111224bc00b1f41125683385eb001a123c832405580da0152247c0af155e3e82244c4d70a1a12fa243c0071fad12163108690886711846ea4423800e0122206c47d06fd10260968a2c87e70fcc0058c8c87e70fcc76980051be90fce004800719150a1630e8284861b1eac1b982b9061a0c5c560837d0eba226a1efc0031c410c8e1f4832287a31bdc28383050db625a208fc303023d0efe0038fb68773001c7ee43b7801629721d6c35b19d503c616180f112b90ea60538393800e3f3a1c8c0031f9d0e1e056838580163f3a1a5c62106950dd62a4874c86cb0824337434d859210321a5c4cb0592082492681c5101a20243eb9179018604840fa40a38b6a174c051431d860606e418e433584be0df2195c09313960f0c038431f8d620362185c4470f62340407c42e987ee0fbc11f89af04010b762a9837e859f1b14364853d17f10b361e48c328523290c1488e9506be3a6a152ce5f040e3b9a150c2030442245a14bc37f09e611a434b864c851f06fc0c742358c4215a2011c23500450a0610d8bdc84ff132c40f427d878e0c7a13ac0db0f6908d606d87b883db07b40ce416b814e05aa119c53b1afd071626588a083830f9c5f441bb87822fca010c3410041060e24d885883030d9c6aa417f873632b20bdc57d0b6505e62d88d2a82ef077c1674175895200a46be41618b861e9c46f40b780f201cc0b080b717bd05ce134807882d7111c2d3816b1a022fbc132820282c331345f0413984ea0a5c5c8827881d70bcc0754105840e206a081c4990905027e1bf85390142027c150892481d705cc1a640e5803e43dc081905c81c3139c00e40df9c9639243448e46816f129420a40659f564264283908e80733f24181900480473e2c1818f9a803f007c16182c51ee1007e44a8f2e803b1d4c3618039003a0a7c00f86072445007e37c8039003a0a7c3a986c3068a0e741be81610b6e0f0c1b88023003e12ac3038aed0d4e0d2c2f7926301d608cc0199242804700e43a986c3003a0a7c309869f0bda357200fc039003a192420986f9073a1d4c3618345053e0df40b08371012218a4355871d004601dc0ba80e50bda17bc38c834b17f6498c2e8851f01be00d407f80eb01c2223c11985b506ca02dc0c0801f1db231dc0bf806509c2251a00fcb371292007c4d940e58ea61be401c839d0d860d1400e829f06fa0244011817500ee05841e283710752192431486ab0e3a1a9c07285d3090a1b342f8926301c21b9407582330b6a04e406f80ff094604140bb817902f61dbc3b88669168d05ee5ad8b630b2e0eda0bccb1d142e00ec4a141779cb6002473941758ea61b0c303801c82c31d4c39c877b0efe181c072c6a70bb21c62048c3cf07821ce2011c039003a192420986f9073a1d4c3618345053e0df431486ab0e3a008c32b86950efe1ce421083710bda17bc38c834b17f6174428f80ff01d616d42b6816111d205d40c180e5038a024417484d082eb00147d5416180721be41ce87530d860d1400e829f06fa008c3bf873906de1a542f687190ba22fec1b880eb036a0d2c01a85b501fe18a438e8e11036a1b0c1a5803500ee060c0038dff081237e2011c1b50072007432486f9073a1d4c3618345053e0df430386a70bb21c642f8877b0dca1ce41b880eb0272008c07f81b5006a01dc2098ccf168205840dd8c2282c305dc77640eb873a0bac6088234804701dc0da803501fe3f64723802301d6305a011c02312ad039636980e482bb11641bf413980623392033c5ab180d00763a9864d0d86007438687050272042403341578e7a169439c41398bce0c2a084c49917ce100c21040e182ea05ec49c40b987820092033c01d0ea61b0c386864d00c71164231837f009f1574223401d8ea6193437c8039073a1b0c1a286290d561c740b0871906962fec34f85d90b92147c219829909fa013c20b846707e61ac4031801d00ce00d41b2827f0cae2d9469587870e6a01dc1f48d9f079608d407f80df05d602dc4a281810aca09247878e75025a3e3205bce0d1bde04b4700406787fa367c9024021853648b200ec6b1036a00d400e802102f2008c05b8067021203842ca848706ea02e44bc40e19506038462f40b982f216541ba8aa1176615c405c806507bd04265498c7901c313344d3815680cf25c45458c7118d2314c24a878f00cd02de01185fb1661008621184950042263c4f289e713c627743c980678b2a2662010c49502f600844f789e902722782010c021092a17ec05b401d8d62007421189d313b227544eb89d102f60702031c29d01420df41e88078803b05e4358827d003a01d46e4401d803a30b44b08c2b184e30bc5cc8af10f2615dc031401d8ae202e400e8967186230e46148b9d15ee1e3c031c3b901c2018a00ec793003a25444af893d09120ee4033896302f21654070815c803b0a3c19a801d1572125c084427d926629c45348a6d14e6) (ReplayFast.packedGroup 6 0x8cc2258b5f0abe00bc06e8147088a119422380af01561d3433e847d0e7e1cdc1d5839b09ae12fc29c85370d8e0bb41a0892507e7067c1f9444b888e067c32b85f3091212ac196c009071108ce2af802f01ba051c2228465089248d4223866d0bce0cb41d584ab046624da196c0ab09ae1c3425f86c30d8e057c3ab82ed07ee0d04331861a846711fc2d484bf0982077420791890012479477d41dd80123bd206ec0dd0da5051e017855f033e337c2239235013e051c2f9867d0e6e108442c41478912051c2e3875508961bac39b4147821211ca04fd235088e17a42f38d2710b211cc39e87370b8e0f140a3402f8abe067c0ee802f0706111405580af088e1184072867d0b5a0e142f982330a1900be2af8cdf246a00bc91f845d0b12105c19684be805f337c05580e50abe48d422380af03ba067c1c284590be61d3423e82330a3612fc2e885350a72027c01783f28a1b1bac25f44598abe111c66f8773070a08cc25f86eb0a1a1cdc22c88588467112426084550466126429f87a1036a06e40db80331c8d1dce28784fb097d07762af85e90bce07741c1866d088a111c2d686678f0e0f941e2877283bb179c0ee8645801615460578fdc83bb157c0ee8cdf088e48d491f817108ba100c55f41dd8bce17a42af819f128a111405580af118617dc22392350892039423f851b0ba211cc4718551097e057c29b85e70bd224d411186750c9619140ff861b122e07745ec4551888e11fc26086670a7e24d48f8834f06e229e43c385510e6e3f047ef87411999238e4a388e31d563aec2678e6a928f15bc103800b1b3a3f3a28dc4990a3615524a2c5e70abe111c91a80ab0906172427d85a90aa9250e2f3893691c7189410388e303210f6e00483da927b164489349398c42280249bc0091df924d60058fb689b313643db493380123be2496c26903fd0b4e0d8825f05a60ae2494cb872075249e277801c9247081430046e78dce403a490c19f0be51f8618287e0923f25a481c491d81221ce448dc1570f0d1cee2658c628af315e439d461585761852482c9051e4524664778f2a9223106c22480e6921f25f461f86109217266c3614909815a2332483c8fb1e45241680c903511de408a085c42d0215240e16284c70cc90a2e8ea828a91fb02bc466481983722062474c3031911238e5dc91ce8e4f082439389f2919b002c7c748c3816202bc19248a189960b1c697489f8982007244ac2eb23a21ffc8f9831e82b30bac8e884ef02b1223e0b1807080570bac8e887ff00560c7a445c1550e8611245d3488585d613bc63388d88217042c019810f04e50c7e277831f0831220e13282028173072c28880b9036521d616f8d6890d715742ab8417084f10ac213486384922dfa42cc445246a300242bc53f0a7600ba2c4c47309ba13543178abe8933126461e44b7896e1622428c01b219d21360058e128cc30d743304833840e140a3b2c5ad0ec91bc681d914d0a9e44b2330c6270cc114ae1618eca825f002c7c8407d815602bc09788f5190217442e4807d0a7e33f429586f0905320a44198cdb203520ce1ae835b208d20a6858910906c24092410c00d1c7d205e8d388510519203e10f8200874f0e946e38444828b0e9c0a2480589c6312a3dcc3f104f11ede21f840d88f21032253c4a701ed1ed61af82ac810f471491f80870ca11ebe1ce82f707ee08fa255c47b09551eb629d843882ff11140bf8202810f0e9404347a581ee1a8a3cdc5c70b9213d23cbc2dd08891e4e18185028f1f160459345558aaa12fa3c6c7050e320fbc1a28dc48e0b1b1c38286c28f0334042234771815e3f3a3b7c4d505b91d76344824704690e860a68763074206723a5cf751e460d7c7a947498e9242bc55a90188e931d24356836121f51d26811835d20791c161d087628df3238c372c39d04751b6e0968ab08da7137425f406b80d600ba250c19d1ae22d82218c4a10861197e182865e8d5b0d7c1ad90ce8d3b0a7c30d4699a28e44ec3a191428d2f45048a3868922711a5614d886a8d1f46948d946758e7a019c39b4673860a21d2213c42706fd19c611c8d67040503764f8832d01b919be3e09182814b0f340528bdf07d22e6a334c45d193515ae0dc811e88b3118c22c817d0ad51906339864c8c0f11a4303461599522f32309c5070592132c654896c8c0f109c20a45fb88d228d22e0c31f033916f66748fee8817113c20545b58c3e188486a440b8f2e102a16ec55905b90576231815c8b6724dc2d8c5b106c20d7481045b1a15a405a2d5c7c31105167e4fd859f2236132c88f459f89921eba047c82710421f0445a8045011e19022cdc1c703920df22ccc2e706f9165e22f8cc1247e10649188c8309e914ce2998862868f1d5c3624273882e227c20a40d986820d1c06c41e1867a379c14a83c704e617040f045958b8e1d8c2bbc55d0e7d15d61b6837c82cb37543a684810af601e40b2856084cb095c132802516da08022b9c09907010d9e12a836706f915be0058e768adb188c760439580123972158c395056247e20adc3c102b515a60268b208acb0e943258d66818f0d0c063811a807b00f42f6814e8a8b16f423d84b88a2b14d428a452388ce375228fc32100ed13860008e44846b082c11a44a5a46a1114231837e892b125482f8b15094912a6056905c894b129483389530951)))) (q (q (ReplayFast.packedGroup 6 0x3adc73b8eb50c3a029c0dc89651cd50dde1c38523013e002c002803d0cae067c2f98369063a0ddc347871d0dde392238ec61d115a1a448c88cc7236647fc0dc81e28ddf00f4898850903720b0c4ae880d10161f5c8c891b7055a13041a7886b0832080c10085650e790c768798e9f063a43c21b4c3730f5619c430b83a506d2143637682b8870f00bc01e83770a46027c32b85e9070e012c286844908960014005871d0dde1d547278e491c220c0c10680a71132381a3aac42d12b613043aa46ef9d6e39dc45691e5014e46448d286ee8eab13f428481870eaa083405387ff11e23f7a27ec12d09fa137e40684de8eab3db47b9820d0c3a47948de91d90f762ed238ed0f31d3e012410691e50f76460a286c445156610542ae842906fd0e1e8888387115a4794874800b232246947e791ff0a191a3e7559111221e0c760dc868f23c9084625682ab1d55027e1bb831d007a00bc25682ab1d56027c88781b900163f3c05380ad1ebe123410890e8813f00bc256831d013e0aae59c8596813f17a4314852303d60ddc01e802f095a1c747559117070e43a400583031f9e029c7af848d05561e445be854911ae20f441a84450fae469404f421192ba20343eb91b70982132c00e9114813f027c10891148a470ddc18e803d005e1d545c088890bd2206c416800b218a431c29185be9113206c416800b219a16fc18188989093002c7ed482d9036206600582828eab12b43aa480785860ca23aac755014e2ce41c247f7990600723b9c7cd21951d562cb8eab020a42da377d1ff1cd5148e0dc85228a731874500448d8576350c0724377801a00ba18ec657007a00bc0cf800d063a0ddc24685e9171a002c5c980091dea3be429380a703723bec76585238c3a2592246c009072a3bcc77a83891e02029c18185271d9622641068efa86ef0dcc3d591ed01520a4c13c83e507ce3494048867105721d4c17b431d84b2206c1038394863318841bb422b8c4210ea01ec02f091a151401e8111801a0e1a060c0051c6900f601e83190a8a03040888459063a19b42338c110456148c2a49143222643241ad8902863b151418e4459801a43a2088c5e70ea9030618c8545007a0304088831d08ce3044115800d216e1fdc88a431d801a444449d90b6822300f487890af0c4a2064102820921e6119c1fa8b8881830c6401e85e9018204445e9800d216e100488b4111807a0c642f480c10a720442060c00b1f820c743368c110aae12ac0608b88863b14e45c44319807a11644a18b8d126e17b418c8fb900123be4780831d1dfd127649d8efa88b300f432b84590cda119c608855d09061274328820510360962088c005022111665c68319863210ee0048efa863324ec12c41119c6a1004727403d977a1164246811108762eb41f1831909021d3491e8269246600f4342443b801a151488984810ddd04462468bbd08b21dcc0dc8221022210ec00686628f5b00147244111801a151487491110c3a47941468965234a106c7af818d11ea3204102811110591dce0048ef9001a151488744598bce11643aacbad19461c36006911288b317a45de84590a7200342a28663800a38fa29ccca3001a43a488891170c3a0c0c0058c1d0a533f3c161850d814e3d7a22cc459096f0024228448d801a2c540ee4459994601b600681dc805f00bc036814721dd112e1b987ab23da159448e443b9bbe312c02587ac828f02b466c406d805e01b48958b2b028e3acc00580051fae3914225843b224a06e40c780a7088a20347b487d7236e1304267886b221910ee21d84b68897002c7eb8449089644940dc818f014e20344058f690f8246443b69183233647ec861444b80163f5c2f4912d06062434444883d041a1f5c89380a708be3da4589910c828f123489281b9237e14a440591a506064644896919b0bda0d6c89490c323ca2ef4893406d805e051c2ae844b00da3acc22c8a7b221911660a38549089612dc892800b1fae110c22c844f1f6a449a036c02f0896051c2ab8443091a4494115912703722f6c886844300da063440387f100163f5c05380091dee375467e912915c22122115c7530f9a19341159222891b17a42f3912d2252100418190c3177a449c30e8c1d0586002c5e0444b828e15742a4844908963acc25b912500163f5c22c910d08ae266c002886b1c8911660dc8459091912de2f485e7225a44a420083032186002c1558fd7091b029c7b442ab858622641558205107a08043f7848c8897051c224855d17b6119c1d5910d224e112c89281b9096e17b4896893b023e430c7b480091dee029c41d44b7a24a06e45ed8467224e15741d584490aae067c2f991290e0e18743448609040a08248618221001208040ff8ef70e6a1ccc48b86c30c1a276c25b86f2889717a42f3870d225a44a4181861d17d622bc60e4147828e1112119c0091ded051e2258eb30a1a111c224923f224e08340a38233224914362258eb30892443404f91250372002c5e08459858625743d0880d09821f0400e9183041a449a225c4490cda11942239127028e449403682338372063440487f319aa44a4004874d1ded01b6102820921860884004820103fe3bdc48b806d0956276c52b4147a24e17a42f3912d22521004181861d0012430c8c98ef723760d3c23f8dca805f02c42af802f01ba051c22280af08ca) (q (ReplayFast.packedGroup 6 0x389c057898c91f325fc47c872e93473cbc82e907120ca4024246854f06be149c2eb906908c23a2c4bf87ef0a95268683290090a9e3cbc2cb896520b626767458b810db52576311895c931b000c7d0497d8be241ba4afc97d1319126e24d809e81bb258406e446b88d628d2214c49f03c9104e4b0923f0426117c4af855302ba1354214841281bb137406e851d082e07842ac837f0a821c124ccc0f904c207fc69f85eb06f20f9c1f4820f078607a411f80931a3104e61128467186e04e469c4997888a111c91a89959b4e120a044c26101111c86390828a932315144c7c26103fe33cc69f807100ea08fc23f8913059b0b340d9498d8f72359c11f820313170fa41bc498784c203e4679807100ea0f0c58149838b92046a043c087094e120a4bec3e507e209e469f462b8b4618ac2b0490b8e0e242a23dc47b03c925e622f8cde92ef12ac223497389c613a44cd896f8956013a4b5c35f0a9e25fa4b3c46107e925962308c4b09d233f24b1c4cb1829258622f89f08f2f117c30387970831257e04384a719a525768d691d50992378480444cda0ba1334827408983fe080c679808907010576255815d0885255e5dd8dfc92ab081c1ff494f8996253a4a9c917040525461038160929f0b1c631494d89920d7c60748bd917a0ab211ac6890469252e15d8d0492931fa40d38c20928f131c6b54945a2ea1fac4bf48ff8016001470b48fda11a188c844418b99f2187c0c5463f840a0904344828511fe18fa47ac8f5058623f24a1c36122e11ee60ff820107821ee44d74935841a469a482c623120924860058fd2923b0b0c3da490d85860d7c8cb490586ba3182431c35b10c5240e311835f142923f6163905691eb3cb41628f3e9153066c454819c91e70c0c7644885860a325c437479789aa1e5a169c25505a50e9e0a683a68f4b117c346408788be021a2d4c2c91445040e2d48102863f0c7c8e84367805622120f0c457083106ae0d581e084bf097c1b345879aba1e921d0c587074100ae01585d48ca7117c329451d88ba14722bfc0b114dd05062bf814091e30614017409b8996026a471c205234d12a62548fa091af1c243634099813201c2068c1b901a109461288fe0918715448944899801a0e12444c3c5174120b64168841816202b47eb482da1de02bc7e04809a1d202a47af47c5a36e1f148c147f981261fe4640476785863dca3aac4cb13fd1cce44f911485430014703422184422a34150471d858625940d28c1c8ddf1d4c048469b9de602a4765468f8012002c2bec0af1db1128e00e8efe82bf0044531837c818b1ce42be8766805f031401784a2813f157c66f8447013e117425f815f082d13f62d48482818b00bc0629064805f00bc47e802f206203160628b150d1d03961058b94818b039480480e5018a029c46640c581ca13f43478e87095a3c8c34d9023018a40641038597120a40d4404862122f222640d381f2818b039427e868f0d36408c79184ad0b2e40d45e580c5206d1a6e07289088d1f0394333c00d205113f60728bb68973199c55f4387801235ea072c4fd070e03941bb85d9097117d62408a771ba913f6017848d801a417a14fc22306fa245c66840e5895a00bc0058fa109fa03940058387005e1234745835b03d6029c2ff859720d22e04310832912fa007c413829f0a471f0429140e5805e125c017848d01ca416a2ddc45f19de48fc399921f0c99039601783871d16036c27e82a7014e17fc2cb812d20d217d48338bcb20d6152c30e87d70d22208c490868f20da03942dd468f853e112462191a70e82081410081ff1a7a0d3c48b82ad0e1221022fac5f5092912361c384fd054e00bc053905f1e5e1324422885509021f648358e8b025a030c246853920d116ee26580c2853f0a7c22245238892460a27ec02f20ba00bc266444b815a3e821d5c621041614b21c3c02f12a90dde1bb8443088e15741d5437788fe12ac1d58ab286d31a6c241431d8cda119c029429f8aba29ea0e2c55f0e99053e2af80dc823f15743db409f88ae160422f855f0b11023e260895a80db3c145068e5e807b08348c1402f813e00f4036808f038a047c01785ed247a09a4240874d06d6053c0ff823f053e1a12017c02f007a027c04781c500da067c75c91330be644ec10681b906d246cc00590f5101a3f743e087d7014e00347b79113025a0b0c8c188f30185047e49b85ed126606e40048f0100163b6405680a71de6047c76541c5811e027c01e802f0bd2179c75c80051c960034889885f085a256c224844b098243d427e81a3801616ea047c06d013e00f40178b81038a016c18e85e71baa1d342248549000a00341bb808f0372063440691a50cba2f9425984c110d60e1a047c0051d6a43148988621011e33c40d180d0870f39243108e3486ef0ddc755431da19244ec108c62107d9071649b85e704b224cc0dc80091cba3bec31080d080db027c01784ad038a01b400682ab222617b491e82691baa12043a6814f03fe192434241c5805e00f404f81c5095a0c7400682ab04220dde88990b7221e37541038a0d001611244068fcf0f82029c8c18f5e863b00bc036c52700d907162f38eb90bce43241038943063a33bc22f8b39247e2acc7b785490956071421491431906104a18ec5e70e19027e01e809f070e148c32b819f0be60da418e800b06ee) (ReplayFast.packedGroup 6 0x340b684e72222445c10484ed197a14a2273c16d011217c41ea85451702139c27f8529a2ea1a448bc8823118a247c81d44ff970205b4276d17522f2231481a89151611139e2f885eb009645d44b99179082e1064462869f08921d044f9903489a7141c44243d5801a41ac82f805f0c4a02d480485ff06b60aac2f8854520de2e0432f438f958206ca198c2bb16561fdc6a182fd803a139c27682b792de057214ec653071e47120e7d1171ebe073c161873b2229073e00e84c108aa13cc8ec85c90a922d920b6c7231161022604482fd0bde0f540548331015a09843c4820303fe34fc1c082b7040a0a740d9837d036a073c0b6818d186e46943c28be485ff098407c81ff069e0bfa1eac2fd01124194877826103fe0814101834f0bde04a4897862322510bfe102812885fb17bc04490c3011233b4044906505fe44a4818836105fa21c42e186550a921e9c893866d0ced0cc602f907285ff022489742fd8be244b20b4c4710bb504de1ae86548257017c83a40ed8be2451205ed1e10c21022600685ef01da02a40568169017a09843c4820303fe02241c08d3f056e0ad4102829d06fa06cc6a4833f036a05b41908c37088a05fc2a486c5031a20348d2865d17ca12cc495859e817b17bc07680ad001a02f415f90b722263f3c81483610a9e207440340bd8a8a02f415585ef01da02a40b48b810256432475c903705fe3dba095c0a905560bf42f78137054e04ac2a7833105061f9c242433186c221c42f883d4825702a480c8bbf0be20f542e187e70f4e152431b8726824f0d840658331024d02f615585ef01da02a40b480ad1bd6451c86791411eea3f8c10485f1229a170c63e8cc70982064462580bd0472433c8a08209228e1d3c2f58b1722721a5c8d38a2d0892050422240ed8bde00343b680ed04c2080c0ff834f040a04ac26990e92226188c09444d381da04ac15fc00d223104ae15587b081db003407684ff216d03b6076876d001a16c427f85b321d2189c01b800d2052153c2f28e0f0fde197409391690256148409e846715be015c71f8205000614a4194413d8ae2444414488fb19720afc09e84d28cab082432a48078be2445a401cde1249e032a2d8c00d223213fe2a280ed8bde03b4867901921921d242a78871090b17c486641378c460a8a076c76d0bde04dc07685f1001a16c47558627001a211c4128083222e444c27f902881db04dc2f780ed0be243d481190f90e92221a076c2ab047204dc3b685ef0be20d7431382f501da3ae4743887f1d7903b61ae8627040e20cc4238955104a1e9c1618083030e14645b380ed090a14220c3c0db014e2c240c38f6f09ff153c39741378eda17bc00684ff224616cc7588625026d13fe3b685ef055617c487d84ff100640f48a689f51fc5200e05388031cde3a244988ec49007029c06d84ff040e201c27f84851006331c4778f86900f238440390469007479424291a50f4e2314249476d8bde00340b4876d20be2ce43d8c545130d1db60b480b520ba41c42ff90090e92153c662897c82db09841c08b0f10a605b43d846f186ba211a36dc0030b86392a33bc8471d6518562f590f0867f0d2419f81b28b2f17bc8a3414982922cd22b0c99312fd13362f58fd8895313042ad91828133096c04c4495a07a241c81a4493a08e2464813448f840e1b6a1fecf4f123a439a1ead03b0de243348a68f730db63af217ecf6d218e3adc81a9141025a0bf217fc12d040e0bf62a78ab085ef32847ef416982d241aa151c4ff0546436a160d1230c4e42f2151c4ff0c3e438a144d0b722320f548884275a1de44bc8618f6911f6449a121c2c31e2507a67fe830522b906262b085cb08fe2f8202fc65700be02c40c4408d868207a41fe82f7054602320c4c65700be06248328f2f005e413c12180ad06e617c47d091ed092a41bc16981b120da0ae426586148487090c772805f054e001c2544243a0b618948328f2f0486326482f4243831200bc827805f20ca0a9c2f5854520ce02b429384a90be214648348b81047209d402586890d422dca0c4c05f054e13340b4d07120ca05a482f895d1e5d05a6832805f054e06243c480891dca090c2f58527015a419c254816920d22a2480485f1029609d434485191615090e02f824301131514056852701110626838906520b60624772824920120d842a7828912f9090e4df8e268313416c83890650312165c80489a120d20d842a7880320d906261538e27000612a202fc05f0cee123c0c4802f209d06263b6805f20ba123c0c480f904c217c41a7836b06e207fc0e681b305f2464c30e90690abe337c223864b08fe23b20c4cf2f20ba1db40cf805b001e354c6a8905b201206244be416d8b9605b20c4c35b0c4a27d48d6919316fe464417e82ff0486124c15682c103111db64c6805e891b09840ff80f906e2337c0578321070109ee2a2809e80bf017c246906480bf3cbc247802f209e17ac833876d0a4e26448348ee50bae152c22484610f82469c7458205201207fc09682410086017c13d476da0ba416c3b68ee510c6402243ec45f07f11db6804905d20ca123c2a2905b0c4a3a2c1ad8f2f134648fc2a4897f0fd620e443e876d0966227c83649a39d162ebc83446779dca02bc33b448f93464024247905d20e20d7c31191930be241bc18280af1f412696004904e931b))) (q (ReplayFast.packedGroup 6 0x17bc75c42218d560bcc11090290d4a40c2110c6ab07b20b1412182c50d4a0882121cf5f0eaa4432110cd451ed107a60008e10839f000471f41bd800e1fd20c7c5f100f9060e1ad8b1104860ab2078c0ab0661037e02f906a80fb01f404485ef01be03c42af827b19be17ac33684471a4e060c0a290f7215e02ac87a8f53069a3a7a0a2c55f088e02ac057819f028a063c0de90cd1f6e42dc8628f4912d216a441a41bd858a18947b78eb90dce444c26791e2831f0b148cf8c1d17ca0d3c17c91a50e7e063c6cc8c12828b02bc0559143028a432a0c1c44708fe17bc130820303fe0dc432588ec828b18948a48fdf003e164a078c0df0bde03c40a28261040607fc69f820506f2083c0da818d198e43ec348862321e905162f790f91bd645d48bc91e1215e43ec6f590f50e921cbc42385490cda3a7a094c46707e903c604480af0156037c2f784ad026e098410181ff1a7e0d3c1028379041e06d40c6880b232203c417f82ad05863e243118f8481e304a45cf82ff0c4603c42624137815604dc6f590cd15961a444118767055904de0a28deb0d22208c09b41459bd602bc05584ad22ea1a448bc91e1104605141ae8847173e0ab416184c51422360439741458e9204a65cf82ad05863c6206fc5ef01bd01f603e86ab011217bc094855f19be111c91a80af030504a62f780891332039c094905d21e61a44663917522f242bc0558209249a15fc0658f5c8253039c0a281e9015e02ac16280e70d2204a46638823039e281c0de41e99052467a0e7cf510f6a3c720ded19907ae0a4458a85b2828b039c835907120d241bc82d876b06ba1d0c45680830e5501f603e80890bde02bc0a2855f19be111c91a818388fe146c2e884b8828b022405780ab0bde41b44cc90f7227a039c0948f4d0d22208c1618915055a43941af901c80fb0514044855f04f6337c2f785eb0156111c91a80af08fe146c2e884d708e612fc33a81830a6e1d5c03e86c7091a0bb41f38787174905162f780df01122664073814522ea45e481190af21f6032c10490f2828b02bc05580e70d22208c094813707fa407a09bc0af015612b409b9019123a0d7c5cf8a40826f3d443f08fbe82531a44411812906ba04dc15682c31ed904a63488cc709260d6c49d81e92325039e18482a281bf022483580ab00bd02660018fea812b49646b1408d812a0142044c08901be09848f6814520ca02640de80f906e20a7c1308753011a18346a4409981be17bc0a29065011209848f681ff040a03e41b88d3f0bd60264073812921fa440487f90eb153638f2094c14501be17bc832826101f207fc102834f025203ee893861d2251039e4c880de813307340d980990656039c11f4099862203ec04c837c837b43bc13081ff040a03e41a791ab225505fe7bd8f77234e3de20a2c1bd0112037c13091ed01f20dc40bf829f03fe08141a7800d20be43a48d5911505fa00743a980b308aa051427941bd8112037c0bf8d4b01f217ac2f785ba811b098407c8371053e0cfc04682e31029023613080f906e20a7c19f8d3f0bd61d4c30686c5011a06ca0bfc0df0be200340bf8991222d05fe006808901be17ac2f7826123da03e41a781bd03fe08144c7899106ee085c8899111221e43a411091a70c3a112450a919f02fe3f3c0a29114837b4174834906b00be187405a8a150bfd0516188871103660d0436240df8bde037c86180df20ca05140e782a7011217ac2939129224a443431283990be20a0c0de863122550a0e153879d105906f6054801d1a8611542798857056a0b5c4c488111af105162f780df2186037c0e79065054e0e648938209105a05b489480ad015202242f591250d12000c7228b17028a0ddc2a280930ba2443467e84490c121fe40da81130dc105168188eb3047204fc204414195820ae209fc145027e050439e40e784b615ca06fc1cf0112134c00685ef01be17c42f580e7055642da073c00d01ce0aac88b40e7854e039c155800d1012444c88786250c261ccc63e40e7801a02b41558fce81bf073c06f90c9218e121430e800d216e0a9c1418ae50a0e479463e86e90f9e22d426090cb082e10642f5841b0892039c86240df8be2073c26980df011200342f581bd015a0a9c28c913f228a40ec1839117226e0824344834b000645247278b170a8a012c11c897316e62dc443584af16f106f615385f106a1037e0b6800d039e02b4269805b033e1b3428c85eb17ca17943dd91a50cba06f42838bcd096a13042a482a7088a48d422384490d4211fc19780df2226444410491a681bf151420b845d04722e042138b73114e037a197d13115b640cc88782090a8a460c75a41bd97ca46940568bbf1fb63f6468f8d230412195445b8c7510ca0d5c3ca81bd065d134e0e780a90663017c2d741cf839e43bc2f785f1039e41948619129011244b426991270c4a0cc42e185931046163c5d544d3927640c20e7c5ef039e42bc0e7800d21d2134c15590f289a74174044820921ea18942f891e50b86195463a88b50f4e0d3c0da8cf1048206cc2f58ac1195e43c20e7c1cf20b600342f890c9219a42dc1558545218e2e0439191e5234a064416282c3219616fc7a484ef09a50f5600e875302ae266a0e7c3d5001a02242f884e70a4e444c31281cf222a467c2b8c35b2051073e2f582fd039e443a273c5f107aa) (q (ReplayFast.packedGroup 6 0x118420c84ef0ac62f4c230841909de078c13a84c105860e2c24a9018817b073402e8517162a02f4814800d206102f600f835f0bde1d1c2f885e522ea1a443f791e11046460405e80a7090e153c0068ceb1f9d02f605981871ed1007e15f912e802f01740e68243017a007c093866d0a9240643a490390c4e0b141ff8017040a1d0469641278486049c81c40c3993a030a093d019197240d200fc0bd00ba073412186ad046a02ac057801f0f6a20f441c91910fde45e422984670cda152467581271f6d08d605e805d0d5a07341218b15049e466c41e88390fde45e411a84670cda1524093828fa16e0a2600690c2846b093c1628289001a08d486140bd8bd602f200bc0172335093e184912a817b01740e685170ebe090c05e82a30752093c05585ef162e17dc8199039206a007c4179036849f145c02e8b15051e0b1419b875f049e40cc81a8e1d11ce1d0c0df8bc5167e185c1a082ee849f0b1488785ef049d0ea659583bf14f90e7624f805285472c54333428fa26a44f488a82a31c9902f628b824306be02f4147839d0bde1d1c8cf439d815e18b2147d12b0f8e449a05ec24306be145c2a78b150612466c3528839017a4442121d14b048617ac89c4243848640f486786ad0b22466c8a0883d106a2f4c33687ef2232152400685a9075a2f02121cb1522321a941ce41cd8bd601740e6828f0752241412143a98c4e45bc378428f9d7e25442cb41e3800239420e6c28f03c607321b2c0af1f6d0a3e1d481e306ca3acc05585ef1cd63ae416183be849f38fc889824f051d0d961d481e30bde017419783652266188c486903286cb0b0c1dc8d4b077e40dc1af918d040a0d921dfc62319950ee61dc82c30e8e0efc380890d20690efe65d91108773149c0fcc74703f2332a1d4c1e300ba0e768978007073702bc7f14365840234341cd89ae86a334d464e8b1283c701741a881e30bde0d941ccc00d216d0d9638686231146001c00683579ebe029c7e743558a8610e20f1c5ef00ba0d441aa852703c643244518f6f014e0ee20f1c1e31d2e3adc2a588a30fde39ac74380a706be153c6758e7683c7078c5c08865000e0b0c2df41e38bae11240f188a3000e14221aac61f0c4617bc293913a86a33afc89c82bf0a4e45042f7820d0bae18048a3434b8c3a451a151c61f037e107c2f2869117ca458466387cf0c71051630f8afe80bb01740a2905c80bb051477982a3028a11640a2805d1de60d2c8798bd31d3e25441aa434d896613ac2a487b6869708240b08354865717c47804235927a44aa0b6c2490469051602e81451dca05b458a83070abe3b84336849c82db17c47808e5d040e05b477b80ab015e3b2c55d8ed882db17c478084ad060e149c77d89151d96029c76c86731dc1051602e814501e24194006905f162a3a2c29390690c420d445d7414580ba067c0a285ef0bd605b45ed834b0732157c3368447065611d481986e706ca40d21a5c00d222609242b88b7e82db05142f785f100ba05b41a5834d0abe337c22392351a4e26520b6c5ef03d6149c5bd816d000e13b20a2c05d028a17c458a83570bde0e642af83830922111a1ccd1290492001c5bf835b17550d5e0069115222e0d5c2f5910e86af0b1400686f707a23f3c0538f5f2052132c1ad88bc828b01741ab85eb0be20e640f585ef028a0d321ccc00d222a3aac16282070ae246321abc5270be201745bd81eb0bde13fc0b6852886a30d6c804434d9d662544894434b8bd601740f5834d0be20d4400e875306960aec1ab834f1af248a439c839d152210d21abc2ad107245e43fd903686a307ac0b68b7b0d221e9c46f913322263ae4504913a869b07ac1ad85f1065600743a984c106960aec332854908422224914434b8d8a0b3c29e8719069206cc1f383f704ed0cae1ad893b06550cfe303875305390cae0f5816d18c244ea16bd143206e273c75c42218412058202ec05d1de6417411090e9001a0a8e003882c844317bc87a8527162a175c8798e9f089208348d3861480bb017477285ef01be04c605a80070bfd017602e8ef1026242dc00681cda18602bc1df41319de240642f890cd000e16fc2f582c3218a2c54098405d80ba17bc0e684ad0156157c66f8447246a112427e8483097e16b426084fb08420a8c3c882210a550a8e4338691081e0b5a110c79103f30b0c19741cd860e17bc2f882a3067e1a4407d85171a96088c11085eb1a3a1d4c01f837103f207341be860d03650886195800d22563acc003822117810cae88a832b1d56088605a83a304410cfe3c882c306560034197c00717810cae1d48f5e8613003488a42a38bde0c24055855f19be111c91a844909fa120c25f85ad098213ec21082a31dea3bf477d861d17d50a8e1518beb039d0c2617f83079dee003477a42ff839e003427040fb85ae003407d42d7a2261874888405d8bde149c2eb844908c217ac16b852705fe3adc81a80070a12137c09687c10fde010c023805d040a47d409242ff85fe3ae430e8007114639dc0538e6a85ff08340f19037000e3f740538f6f0cde137a0f1c20d0c3a469c348800709e2078a16bce5d1dfa3bec49a8ef88547000414fce4b0c3a3922148c001000e3842098ce970262117c20c84c1236e1f543eb880b11aa064447282050ee504c68638b8102622192141c5ef1df909ee0008e468487) (ReplayFast.packedGroup 6 0x43d20fcc29d1aba0fc43b040cd81ee106c06681b90c0622cc32e8234819b002c7fa406d9982117c20c82a30f6e152426082ab17a647640368009054900f601e8185025e0dea01ec03d0016029c7db403d842207e40d4803d09de312c1ab8262807b0eb40d480a90422029c01e80cd0751098e89880d11d6d033623080cd15bd07e61d6842d0ffe328c0538211015206a401ec3b903f204dc131803d06022f1a1dcc6910f4e20a44238ea5233e3b0a1d6c7ad042308440d443a9a1e63bec330914080db2f9429691a500d902068678fb721863bc4857808120310e26053824b17b1054627791d10ffe17542ed82eb02b205340a8437b814e21221abc62722810b9612f84150832109427241a9806e04bc1559068825f067c314800906ae0bbc1bd8389014e04bc2eb85dd1076112410281a902aa002c7ff91a71fe106a60058ff5234e400a097c19f0c520bbc05383a90352187c005812f05ca0eb47de42e58c3e097600588db1f1d06a61d4861f033e18a417783b9015221d405381a90d221e9c1fa90ae8353187c8e688130e9a375424085ed108611242d38079048209c412e837d05ca355c0ce81b5040a06a40aa8039801600e21d4c0a9014e43ec1d48621219d0ea61d4800b11b63e721dcc0a717b10e360aa8efe8713029c1c4437b96520dec2eb85dd117e097c10a837d0772029c48b847f02ce0efc28f437b833e18a417783b9014e0e342da837b014e02a43f2812f22061a443d38b151d42082c0aa8b9508923754880438d8c522ca405383bf033e0bbc47f838d0c3e1a443d380a701520f5c4fe88cc87af42bc1eb83f5a1ea11dc81143d78866375474f844913010c261ae8a2e85df00ac18482ee87a3029c66c43bf83b610b45c543b981aa11421d6c00b13fa3e321d4c00b1f7d0e760058fe28727236c81e410b83b6042a097c7e511b604ba1bdc00b1fdd0d5e0538496869b156c621433f88fa004434242efa3a21754177829b17050cbe1958415083213ac213432b88ba115c2138ac6863f11242eb430d8336066415d82051115035642f92770ad20352184c4ef0ffe17542ed82eb0c320e8436542ff8b92242a177c2eb063d0936126801685830224828418f831e005a03ec07d002d02260448016857f16042c44037806e3b92151c46f09d6106212fc45708ba13942ce837e84ab11f422341cd88be0732110c35f235d00de4d280178bde00dc06f80a9002d06c62e5847282c30f0412f837a806f005c0588161006e3bda0b0c017006e001c4204037801a00da04ec2c10c4a188c860403d807a189c3108ffc807b3efc30f8fba806f00dc77a85ef0be200f477e8017013a02b476c409d9e023c0c77b86230fce153c770403d9e0200f477880171dee0a9c7708b151cba081c054869b015a149c09f812d1db2146411c8507145100f600b82a30a4e06c201bc5ef013a005c17f8b15002e0a9c29380ad0bae112401b8747000e1a440248bbf1fb639dc3e1803c81f7187c30e9002813b17bc2f5809d01f605843a9829d221d058600b809d01f60a8c862910f17b62dec0b0913281f70274169809d01f6443c00b81b1218a44cc89882490b99027611082550a4e444c4a881cf013a3aaa110c255057e44441109112857f005c58a8b7b02c2001c141c0ad1fb9095600b825505060a8c15f425585de005c151825485df005c17782ff815a0e4a177c0170362095600381f083630dcc0548b1523da1eac3d781b1057103ee12a80fb0c4a44ca07dc0fb05a7149c88740fb802e0b4c15180fa85a727e486b425584aa189438185272225095600b8255054612c415fc753216e0a768e284a705390a8e1b982d323d9095600b8255050702a405685270be23d7c7e7824f221a184c88b4255896203ee00b8789015247b43d580fb04aa2c543d7830c823f047c2134235998208d2121c607048505160a2856d1d8909d613a86270c42448213ad0bb0c3e4302131c2631d32187c74d42638c4e1884762409d8cda119c608855d090602741ce4243848603dc660845f10ba0b7426c424392f2258407b8cc108be0a7442e85830ec21e941f88586846b117c20c84c1069907e6310862722b5078e30380f71982117c14e833f10ba1d6491b41cd8d26106209bc137216a187c85841878b3a19a20a5c6271cb104f61b0854f121d04de3138621221104c6328893f06d10176102834f2319005e00b8331002e04c47724017802e01740578e791de5017602e80b5002e108c779405d802e3d4c02e90ef21f6408c2a785ef21ea188c09e81371d3d04f68778b1508b104de2f790f51ada43a429385eb21e643c42eb820d0c01005e00b80ab026d005e02e80171e0604f4778835d0c4e462c765413d802e017409b80ab0279050e0de8ed8827b3c0c76582c3027a2474770413d9e0620d48c891a50322081413191a11df904de02e80171dc23bdc781854f06be0a0c438832a817b05d40a14017839a017400b84ad017a02bc3a48137065e0b0c01b82ad2322114a09bc5ef0be204da093c4dd189502f625685170bde02bc0fc8037800e3f8a00bc1cd006e017405e8017024e2c5456a813d182219b404e85a311ed04f600f832f001a42dc8888357205208240a580810a9e2ac446485210279049e1618b15003e049c0068c0b2185049e16190b70916189c8cb4017817a005c0e6805d05fe))))) (q (q (q (ReplayFast.packedGroup 6 0x106420b842b0cd1010e02181f90712071417280cd1d2e0dd404f824310a10dd686281f91e92430c1ba83930e8a17b425e8303114200248658ef10e9a012c4b9886a872743140fc8f491982117c07b81e30832047c2f684c109d2433440f90ca86eb40643a490cf181e006c260836588be1062172c24b05c9010e02180cd04a7002c1b24043838a03341c4804304a50b960ed927701de10b44ad86f90dca1afc34e404383f23d2474b9019025a1a443e182590bae112422e804303de01ec2f1866885af092c172425383f20334129428b8a9e0a2a129cf491d2e40648618749219e153c4a241c383b649dc0778d5706ce070c1a186e0838b03340058fb7038a02bc86141c5819a0e6204ec09d001a33b20d3c1db24ee03bc216885f12b615a4129417583861e7a066c1f9019a05d431086250a4e40d47b6913b06b6002416b85ed0fd612f441c8a6682eb07140668389013e07e40ba88db034d0b960ed9277085a355c0e1803085af3adc77d913b06ea25fa0d3c0091d0e3b8415590350bae112422b845d03de0dfc21385e3082e01ec27185b92072069c644423f847e40ea0e2c0cd07120714313862122820024125824305563c0a0e2c949072505d646d8f22819b07e40ba8eab1ebe033431291130bda445c0048ef50e9a40a42a4835b0ac2299a066c0cd02eb05d40058e77015e0034759417585ae002c0ba82e50c4a154400581c5001215f2172c0af04b905d60058175077e0b920bac38905ae05d400583d30c420f4400481f90bda0f5c1198ecb1df23c0477d84c9235e09fc770883d1dfe1f5c00e8753129646da1ebc74d15aa00341e38549225a25fc4c991ae87a7002c172c2e507a30d6c1e3c00d175505d61c4927701de081415d85e7077e0ca40ba43bf8c4a0e6e006912885af0b5c005894907350ea615d8c0a85af0b5c4a4911885af003416b4389800a38ec0028e35000a0e2400283a91c7e37cc0fc8e071c3a12dc15585d71c921124310820b0cde2c621dcc41b0ee90eb630f8c5512c50ea600281f91c0e38d41c48e4509920d4c3128e4b001200646fd438980160dee0578e1086cf06646ab81c300590d5e3a3834b228103ee07d8ff70c463ff21aac3c701fd0cf6495911d0c46448214ac729096907ee10a8199052a07ea177c91706fa058c17742f59a261a9c68485d3106e35ca177c079085201c20f3c1e703310bae46d8c1a84eb171413a42e986ba189c172d1ad0d2246443d3885a85c7189c5fa42d7929244ba165c29b0476130c34a83bb068d07e605581f8854b1dfc062417582ea40da151c227033109f61cb895284cb22fc3ee887506f9098e1b8877b0189097e49787d306f909464978198847f17b481b4235a16e188488841f9807a029c1c2800d19b10316062873e82eb206c102927716ad05462009028819b236c814403d81560334017803c819b02a40668cb281ab368c87a40cd807a03340a880d50c6a26b40fc40d582a200f406a832f0b8e07ba06ac1510556054406a803d014e175c22e845703de0dfc27284170a86170415d81750182084631087ac82eb002c1284151896e033406a803d033e05442f940d9a186188489340cd807a0b942e381ef019903560cf803d02ea2c542f4821101b20352108c527033e00f40ba85e90bda04bc05385d700961124272841708361d148e6917500161fc43f98fd91fba1dd47ed41f98bae117422b85dd03de085419584e5082e0d542e082df04ca0e5c10141ef8b9225ba0d4c10b077d05d60d480d789de00ac46c405981ae05d402c41a989de1ffc2ea82eb176105ae1cb82810aed0546197855d0b92171c015877d0f6e117c55f412f8b8e15743bc8abe81b321d445f87dd0bae26b42ee878b06560e5c0ab40d586ce175c4d685dd0bc2115c35880d5033622a41a4833d01b21bcc3bc84e481ab0b7c06a81991226079a06ac21505020e5c55140b791b62eda01ec0ab033e00f405b80d503de0bba06ac0b7007a26b40538185025e0354002884c81ab054405b803d01aa067c45f88750fba0df405385d70bc220ec6928d9f065617240fc4151816e00f40538185025e2ca44d683bf0f5903560cf80b701aa00f40a880a707e505462eb8457135a17744fb82150bc222fc43a832b05020df42e48d25067e07e206ac0b7019b035425b40b787a200f459c80cd09de1ffc2ed80a9189607846cb8151016e05ac21c85410d96185c1718265040607fc4c5823e82d713bc3ff85db0152312c59c8d9708ba10ac25582e902d601e413286c8816f1174216859d04be12ac22385a7016d054625b85db08ba1ffc2778c4b01522ce40cf895b0856257c2f6878c819b05442a280a717b200f40a880a7107602a459c81a9033e0334174832b0b9211fc22386b302d615242d2807904fa07e4216895b09820324259803310f206d48d291d9028a1d1c00591b31ff907e638d86f30be50546053832c819b1114221847f0e1d020613281fe80db2f348a6403d833e00f4151806d02a2029c1c480a908be330407b841903da1a3417a84a703f210e41bf87b710ea16942d3892f0bda0c9416583d280db00f4054806d08be0aac20c84c1014e0202036c1a9007a0a8c22f82ab01ee10642ed868d0d0e08440fc80a700da189c066841c842300f422f85db01522f4c0d481cd10be0f84108835d22e20b5a108ce9f020a) (q (ReplayFast.packedGroup 6 0x14c16b868e85f7087c8fa82ca85070a0c886912900a617742eb82050892009c75990ef0bda44b418188d1206219bc41e41c5838a17d2141c05305f61304141911305ae0772141c5d70bba027c2938449040a0a0c8a3815522750a0e12a80cd05050d8e8a68155227d09562ac825485f7014c01382eb058e207c17d8eb92226027c29383f50d32329217dc0530bda0b5c56442eba1d2175c2ee809f0a4e112410290fb02aa43ca16bc0af10750b2e28082ad0e8220f437d8d72854b15241a7865a820f132c16391ad19421ba464486b70faa163418182fb0a4a1f2428587df020d0a0e0578bd881cb18d402940d5801602bc7ef405380a607e47a48053004e07e406a80430b8a039458a82a50596177c14190dd217e434c870861d06a50a0e141874506a6430a141c2c7119e0a0c85c42cb854a014c01380d5008617140728b15095a337c22490cb076e133c3a28bea854b014c865802701aa010c072827500a60b1c15290c3080e208c5be852e854b009c06a8043162a014c85b42758abe0e0c122c67d088d039602990cb01aa039402980270086171416384cf07fd0396029802700862c5485f82750b66466206ac26300a7014c2e2802703f2010c7a9802700a6171402182a506ea07e402985c5004e0e24152812f01aa039402190e881cb171416b81e281ab009c02985c500860a942f383750bda195c2e2802703f23a7c87b90f121d2035407b845f19821bdc36c8419085203942c290232462160c122812d087e193433d8a3a854b014c2e280270086025a0c4c02721d1006677d8019224d014e0fc805303120a9424582ca854b009c0c4804300a607e415281f911b62c5479042cb801a0baa152c621162a3d8a0c4c053004e353a029c05303120f4c310800b046a036600680d8846b02bc7ed4189804e014c0218b15205208d4524911480a7025c0298137880a009c1c940e59baa3bca04bc0270311014e01390e9162a014c01390e9004e025c41f917522f23a7c87980e521e9025e0138389025e43cc8778621090e2e32029c027026e43a401381f918962e3426a851d08c212ac220876f012e014a09bc02721d2027c013813722ea45e474f90f30e9228ba141d199194246b41a785490ffa196a131c027215d02f6030823108e202f466b41fb804e2e320c4c0af18c9051e46d8e1c8283009c5c4412f804e0f42090c0271d3d04461e890ae80530b6c2938d42804f009c0068146804f02b41c28527004e00a41b98181040607ec08880c504c6030c6cc8442822333fc8d88d251559030e0c0837308a20314131878b1b3e246a014c02901860b6c0cf81110be603bc20e4111804e030c01480cf016207e405682a517b1033e16d8bdb033a066c20784c305960502014c0270186067c014808b8bce17b416d8bdb033a066c1f981d70115030e0a38111019e030c0cf8b15083a0b5c2f940cf86c6051c08882a7019e002c02440cf804e04bc20e80cd0982030c0a3874503120a9c00580cf0506328440d921322e208143eb812111760672141c0ad1fbd033e00580ce8313002c14140c3828e04440fc818901863d24245c6211ed9030e0c48147004e17b458a85e7033e122c060822d05763a5c25e90cb218a030c80c448b828e06242f68027162a179c0cf8621042208b415d8eb7097a40d4898913d018704b426580c311c90fce0ce819b11520fbc5d14189828e009c2f685e7033e062411682bb07e607e400484871d950fce58a800907e61a4424387d91dc2267c77f43f3890e0fca0c4c1f90542051c0058189096d121e3a68549198621aa228c3730302031433f91ec84c70dcc0c087ab23da031413186dd0a190c560ed8a4503850a9616d8315144e0b448d8819d09861c5c90486c519fe1c1c371857909e508b6168819d033608b4045cba30d2a0f9404582b8845b089c11682a4884706d440b431586de0c5415c42a586de0a921b6c2db06da46c40ce860f02310db61b682db236211440ce436d85b604d43ee82d1033a086c08c837d08460db46c2871888ef06740cd845191520d2408c401180221142013c0270839114e2ec8116804f009c168818108a2245c056832c88a306040ff8203042a15d2226cca70a2a173a0e6c1cd03d9009e0138363854e2062013c027015a051c58a889885ef07e415040278052009c16d8147033a08140568527074e4824260839d10062332014c111028d009e0a3811103f200a47ba802700161132013c1f901621074014802703f22f0a014c029028d07b622f829d08321a2c0f6402985ee02b41ce402785561d3424083630e1e105c2d380730052009c1b342f78c4e002400582f7089b02b45df89431fb90bde0c48eff089a3b820c4c74d015a152417b406f8e9a37540b2857b00de0622214c415246e1062212cd9b0cf10fce73184cb07e5108e2e8853d0ec648220a3c0b1028d07360e6845f0bf60aac20c879b06c62992138c271230d0b461688d68883f02c4861441d815a2f62207c19d0d2a066a1fec3fd1d7d10265f287d10fc646dc35c8ebf0e863ada1ffd0cf0c66431a1fec6331d6d0fd6824863320890fce7308c631cc90fc63138bce811b089c046837c87c30df411387d287af159c35b43d180863a7c02183d100123bcc15590f30e92280a1e8c043072743a41bac00d21dd090e02585d712e611740e2c1ef019b) (ReplayFast.packedGroup 6 0x2c941be85d708ba115c06a891701de080c19083c300ee11fc255899b0b3905c60138b8d004e076400c817101ca2e220b8c171033e17cc01382f703b22e3401390e9003207e40028e3b06ea045e0d482af0fba02bc10d83a7122e0df417d820307860c0408b8079086200cc23f8499109d0c0622184450aa612aa17dc70709ae1b0a17bc17103b2009c2eb85dd0892081487990f1234e43d211fc5d708ae25cc11f82e111ad0bae2558167122e01e215fc5d708ae0e8417f85dd043608542f0811908720b8420b828106fa1afc69286f282e3009c15f82eb1d3e43bc87484c902e10bae0ec8019004e175c2ee845713ee0b5c2fa838685af177410d85d708ae0abc140833f05a7266c06640d58e9a120406a870e857f076401382d71719095e04f80dc84ab113c3ae41d9812e009c0ec8e9f21de43cc85790e9099224e20ecc0190222009c1c482431d3e43cc85783ab1de5044601380970221043615789f109ba027c08683a10ab21b0c369850f10f503f610f81d9101e07fc12b891702b6095407e42a3804e3d4a0ecc2e103b2065a08cc19d023222a2113c2af044e2ffc1f042558c16193a0eacb25044e0a8c0ce81d50b31074e3a98061046211b432781d30d4d03be93b81db01de256c2168b7504a90a1e86290b7012a38d2141c66301ca3bd213fc92f17fe097a08cc709023109f6013804284ab1afc30d423f80a6071610a8913033103963ee82af00a7014c040c21b04f9014e040819c803300640fc81c500a6009c0728c5d1abe0bc45e18093073d0716029801903f208fc0e284ad03f2006456a805301ca06a410281f90032009c0e284ad1ee2175c22481551eea042c5e141c5803207e402981c5047f3db410f81a9054107160fc805300323da47358f710c5207147af844f00ce3dd40aa820503520392033ccdf0abe111c91a88590e7a0afc25f87370cfa1bac03341c58bae177404f8449040a05547ba41a98fba07fc1008d6f16da0672085c5dd042a086c2eb845d0a4e07bc059810b04f905ce70580011d9d00d60ed80ef085a06a41a283430c3632ac01a410d88ae1e3c066410b821a0712072c2f70033039400c4107899214e206ac5a702e50066029801901aa087c93b8b97043e08041a78527004e0a0a06ac02701aa0064083810b1d7609fc89e410b8996042c0b882c70bce08fa0b8d0f321d214e400481711089048612a90e882173a7c75582c7080e208c2f48b7d1d79041e00c80d5095a041c0058fdf000a042c726410780a617742eb82050892006406a84ad0996041c09082c70f8a17a481d903506062ff46448f8f0c3a002408590370bea3b82090c02720461f1415d800501de38ea083c019004e3a7c2f48ebd060632242f383dc8033014c4d68019020e035489a913d024209fe88a84c9108a14e4004914309023bfa090d13d00a6175c2ee8449040a469c8a19039230600243df8eff0fda1d34240854914b1006602989ad01aa132c0838121058e09fc00c823f847e444481a88550fb22c4a11fc4cb047e1e8c8db91130faa22b211fd0290a7240da00cc4ad047e44440048018847f0b1c265823f0f460a1c00485490e9a3bd213fc2c70996014c2eb85dd089208143e2827f054b40dc81a91a7206509fe26582c70bae11242ee82050f8a08fe32b903304fe08fa090c0d50996041c0138121108a43cc29c800902e343d42408ef28243014c01390f121e643a42eb85dd089208140aa91a721f643d40028c65020238ea083cebb00a626b406a84cb004e04844228e9f001605c475a8eb91d6e0f7427c810682e312041ca412181aa132c0298027024205c416382d31d5e3ab4456861d075a1ff48ec9199054a3ac2169c0530242175c2ee8449040a0b2e75a8eb9234e3ada0e2c1d7084e00ca0b8cea31d3a3a9475385d712461772090c0d5024217b475a827f1d7904062ee82150436057c2eb845d021a075c11e80330822071206ac10101aa44aa080c10102e2014c013821f04020d3c93b85270507198c1658b8882e304040138171099e0a0c75990ef058e0eda141c4cf00a6009c2f4823504aa0b1c1fe8283227e45041818c890e8e0b5c00483bc850714e47888a010012451c16b83bc84ab43cc78a90fa82e304040b8910d00162dac0858fd682e3014c01385e9046a0bac0b891192222445c30f88e882e308d42f485d70bba05c42248457040a19a416e836304aa111c181847f11a220f43e082830012460c77042839d6e0f740aa88f3191108d62f4855f013e179c66f923510b20afc33a84be820304048928053004e08d4141821f04020d3c87882cb899e0b1c1654283899e3ad48789131058e1e8c819423585a6014c88791310bae177404f8449040a055489c410180a6009c1418101046a133c75990ef058e14e417d9126846b04041418053221a175c2ee8527089208148d3912682030a0c32b8053046a133c08082c705f610141e8855f06010f4626783fd07261e8c204874722810e4e81e8f11206904060138e9f0202113c30e8782846b0a0c02989ad0cae08d42af809f0603337c91a8859057e12fc39b86eb0ce908d601382eb0cae08d419e8c8906021dc211ac5d70bba112410291a7001608d2141c053004e0a0c26783931d6643bc16382fb076f449c3d190308727133c029802707263ae487a82c7206e1e8c4d6913a8727))) (q (ReplayFast.packedGroup 6 0x266c25581670c7a02cc1aa807880ef013402180330032049c2f3804f00af445c0a89112809f17a4021404d812e0064019804303aa0f9401381f921d243bc5ed8c4b009a43ec26082051006408a026c4611896141402b404380ee023401986350b8a03640278043003200cc31a81f9033e17cc02680af07b501de02780330c6a09640468405009e010c00c80330c6a067c2f98dd500ee1124143408d811a0024019804f0c6a3bc2046c04f006618d485b804f003200cc31a81f912ca0302027c04f00661714115804f016e0232027c04f008600cc2e2801903f2067c2f98481009a025405086211efa21148a740a1811a236c819409580662c54887404f8086067c2f98033011a171400c8b151baa112403b86630422013a03bc077044d013e04a8146809b02bc027804c811b009c5c68043006600640cf8141044e17cc03bc48104e1013e240845a809b02bc2e283e30e9a12046ea855f0ab2154c16e84d70e0a1c4445482e7011a0f341f4804d03cd010e0198635009e010c12c404f808600642f680330c6a01dc58a804f00120c1a03bc043020617b401985c50c6a039c00488db12923b8a021c103003217b40198077004e07e4049804301ca0ddc38389890142043a072c019006618d40fc89650b8a039c072800b235a0a2480b8a5d020e4302072c0330c6a094a021c03300ee024c00c802703f2010c07283770e0e2624087c6c705ce02cc028810f0326231a072c04303f20064019807712ca040c07282470fd2007a072c0190bda00cc2e2863501ce010c0fc807712ca040c1cd80e48087006401981030bda02bc02180330b8a18d4073825c820707ec03b8097026e07e400c803312ca062203bc1f9006618d403b82a0809f157c66f80a1246a111c23281030aaa100c39f804f0e6d01de03b84b681cb236c8154077803201dc0198377014217b407280330b8a2dac3a28c9881cb00cc58a86628143157c2444077803200cc0cf85c502320aec0a080050bda00cc2e280e7235a46441568ae71c39013e3ab86bb192a1bca021c55f09120dda019c04f135a009c0218019009e009c1c480ef03f2067c0728077080a044400e86ef021a157c2ab84f318ca14fc29d85d907d200cc42b81db014217cc240816300f1043621083c5245103be157827e80ef0394013838903f2067c03b826301de17cc17290e881df013c00c812f003a1d4c0fc802707120abc2f38d0505ce097c3bf84210e72155c2ae82b107860a5c2998c6481cb009c02780190bda17a4088887d03120dd406ac01d0ea6157c17d84db0c5e108203bc027009e00644b090e8809f01dc0fc8f6d03f201dc027840515aa013c0fc807701aa009c072840500ce3dd47b9874b10d103960fc80770545035603b81f91eda039402781f900ee17b408b85e901aa06a41028e6b15523daa072c1f900ee17b47b740d580ee009c0fc80431e8a3d5c7348f5504aa3d62027c07703f23d7c08b801901ca06a410280d500ee07e40cf804f0bae08fc2248457034603bc08691a71ed9045e0fc8077054104360fc8f6a81ab01dc0fc80d51ed9041e1af828a81ab01dc0fc80d501ca3d7c00c81a9040a17b42f481f900ee009c2eb81d9021a112408b8c4f024205fc8d38f7f020e3c9a090d1a71ea9045e7ac8f871ef63ca430f8107a35a27cc2a7835f0e4221b2072c1f900ee009c0218f5281ab07e403b8f6d00ee07e400c85ed004e0e242f4819f01aa05c42eb85dd089208140b980e5234e000476640e5a34e382206ac1f91ebe01de03b812101aa019c083800d003208cc0728b6a820f0024141801881ab01dc08380d5022e002c0af8303028a05ac0c391411fb625340579126830f05ac4a0839d015e007a0b5c00b078d057e81d8ebd229a3f844a680af2259051675b8ebf12823a1a08bc07701aa041c888911722320c0c4a0902881ab01dc2f685e901aa05148879133226214e408b84c922490516090807701aa17b40838117028a44448939141129a40d20a2c16b030e057c22785e514021f048b084c92306051457c418787261324818416ba2264464814910d0a960d7c096854f1539057e3a3834a822f048400c85e900ee07e4057832d022e2f620a2c205035103562f68077020e05147558ebf0bca458432e87db1d663a1c1af87cb015e39da03bc1070032067c11a81210bae095c22b804f047e01dc0c3819f003208fc2eb85dd040a112415291830f7e1eec8c880d502be469c89f82212281057e89b8221227103568a386d12275013e2ee82150bae013c2f98b2502d60352027c5dd043608542eb845d08ae057c1708b2306921b1c271899b081a013a03bc1210bae177410284490032095c11a819f047e0b2c03b8394847f179c2ee85d708ae27dc16b821b08ba11dc170887b05020cfc4cd8704846b04842eb85dd033e00640b88205089217a42f6843b126e469c49941d98bba086c10a85d708ae0abc14083970e72165416941718bba086c10a85d708ba115c2f4823f057e0e8415782ff06fa0bac334412184fa041e013817103b2048411a85e71d3e43cc87490ef020e43d2090c1d9004e0c0487490ef09920482180c4ad05ef002c41641d982e2076400c85d70bba2c9410a821b06fa035417b855d23750bde00c81d904ae175c0b884570bce061e0778077096d035622b899b030d01de2ee821b042a) (q (ReplayFast.packedGroup 6 0x41e408b8118823f17bc09585ed0bce424405380a9028241fa02ed23d00ba24b2008c0110bde413a080c5ef168103de29381208187171c2ae8abe811711e423e82d2802317bc0088e2b011641e408b8138811717bc0908b15002204ac2f3865701160aac073408b9d1e07ac84983f3140618842f287d7011641fc1ad86e681170aec05482db1e6a403c4cf9096802317bc0908b151d1e04ac2f6900f0116426c008907f06be030c83c82e3140613041b290928187426c2ee85d7135a08fc10284492126055484b4011962a3a3c05482d11e6a04b4061907903020042061c54f0c4e2ac46508205212e0b6c0ce408b824217bc58a812b0bda42642f3909101ee424c080907f01523cd406190790116188484b81370459030e2eb81d9018504062f7812101ee424c8078b150bda42641538c8720f2040408b85e11f560194192815315a63baa07bc45f01ee330408f85570eb2190421f41418bca197484c8fab00ca0c144378ad9179a307437a88af212d04e60008eea826f0aec39d412b8bde04ac847412f8032417c47891188243048400c802f001204bc77a91190222045c85b412f801a04ae00c802f046644bc08b81112185049e00c905b11e2433a08cc1191dd504865c785ef0205046605380d8822f09a491e807509021d340b2883082232524087c6270089042683f900f2106424484c90971e6a3a3c163835080eb3754240874d04d224b439a868500ea19246554107805e0dcc02a904e81d7080c149844708c2117422f91bb0e7e1cf43418d99113615940b8827881c3318c480860481ab424c49d900e810f000c7154063888a373c221405580aa17c401f907e80af110c22285a314f500fe84a810700ae015403985e9010e420c06a908f0d4a425c031803e81ab17a48488185201e3a3c055855f19be3cd41d1923508920b0c09680d51b6e425c17984cf0d9e291c2fc87a0810f015402b81070bd2088c0c2829d042633bc91f8b39010e1d4c3ac817b0e62078c47a80d1040608041bf8483122e0814385888105f2338c075403f830a01cc1118753003a350c260845509e60aec17685d907ee36dc01f864d040a11240c88d9d101a3a34806866f1e65018e00e80e108aa04240318442821304243e68ddd0432487a083d1b900aa015c2f490932122041c45191cd17ca3cd43f888b5020a425c087919e820f041c841410f869e080c31f8200820b176c27789110ffd015e02b8ded19960b0c79a8b39020a420a02bc18b020e420c4518f3519960aec1628057212d041e66582c31e6a0416055800d211d015e2ed84ef1b2e1b2202ac18500fa41fc0828055030a01f402b81072126332c15d82c5212e176c277844908c23a3c106810e80af061403e8055020e061403e810300ad043e64789f2810f33bc109897912c2104c04341058222061403e8055021e01540c2807d0222041479a908f058602bc2c98faa8223041402bc18500fa015a087c8a31e8104160c2807d020a0154083c8a31e6904160c2807d1672040e006908281cf2d047754055830a01f483f818500fa01548dc8073986e119c6088d390272024c298405580aa061403e8073031602dc033c49b00cd01ce02a818500fa015c0398185074601f484c8f35211e3a3c80782c3015e157c0968fab064a111c1828d270bfa28fa072ceeb015e03660038faa816f427c30e909c80af02ac8474055830a01f402b91b9177a089461b8467182201543dc4057830a01f48dc818500fa02dc2568057042633bc91f845f0a9201cc2ab80d109061fdc06c409b9c0a026c71940d99e6a026c84b40d188be176425381e11bba13d2039c18500fa37b202bc18500fa02dc25680730446015c00e87531a86130422a84f305760bb42e483e716ca1e1c2a491b50e7101ce47e8acd00e502de8dc8b391bda02dc17e90830d4a425a05bcb3921061a9484b801d01c217cc260845506b204246938ddd0aba0da2050c82b1e79025e844861d210d02567d6861d1f5d0236809861d202101ee749861d1d2101de717861d1c6101ce79e86231e85015e0c288f50e4a015c26f84f10fae215474691b72019015e79f86a51e65013e00c9063007a04aa022c045001a0bda026c48100f1011602281dd008a002400c8037009e3bf40268efb17a6117c72e80d11df2217c25b404d803200dc0268c75020a06dc72e8ca31bf5013e00c8037009e3bec5e98e5d01a2179c77c404f80320fb401b404d803200dc18c8ef8808b009c02290e90a4e43cc104803d1ea623c487d881b21ea10cc3a68e9f0a92123c8114045804e0c040568385015a149c4848045009a0d8400591711fb90136478839c808b23c4219874d090237545bd870f0b4e1124039807900f609040f988270f8201142b7404380324192019c15d0aa61292013c4d100330064019804d0c6a096200cc04d008600640198635004e07e403b808d051200cc31a90b7009b00cc2e28043009a179c381404d80ae013c02681f900123bdc64c8eca80af1a3c027c077009e013402185e7012a0e6c02b80db001a0f1c200912c80af00cc2e28043003207e4592863500ad025603b8137009901de00c803300862c9431a85c503f202bc02bc31517b1013602681dd0066010c65184b6809b013c03b804d003200cc021802703f202342f38056811b2c940ea8c4b100a11ac2748ca3193e) (ReplayFast.packedGroup 6 0x162c061405f83be02040f782611a320724166403b83960404099819b04c20cec6a44021803e006c01d802100be01dc03a837106e6019c05b809b162a177413287dd021604240eb8d69068608f2033c63500cd01d600f8dcd00ce02dc04d801f1b9a019c05b8075014201ec10082050bae03ac22485490aba033404684c1230616ac2594075803e373403380b70402003404b85d701d61574195405f803e00ec00d80210c6a019c0084021803e00ec00d8021006e414c30e905500ea48f2010c01b003e034400d8095088e0484010801f00760474101868300bd02560908021003e00ec00d8735040604e404e826900bf0254056805e82730484053812b803e3eaa090c01b025602ac00f80a902420152095c01b003e00ec08e8203013a09a48dc411d8042007c00d83730e6a091402f409d803600846cf820104060a4c13c809f0eee09bc08e4021803e006c04e87ab0042017c49682bd0255017e02a805e826f424c1068e8e8257007c00880af1f55008600d87ab003e008204ec01f00360274068c0a90043034401080ab0021048608b82bc8043008482a40d1803602a400f803b0cae187402a9052813b007c01d801b013a157c66f80670162111c91a873f08ca085c1c180d108fa0dfc08484d70e221b1c25f834306822494715409d803e00ec00d809d023a0dcc58a8739074a19c208ec01b003e0044068409d803e02740688117006e423c841801f1e6a2b3483f40d18042017a04ec01f013e02dc04dc00d012d00ee00d8bbd023e026c293809d06e602a404f80b123da1eac09f805f01a200ec089d09f001a4222068c7ab040a47b414980b1013e02a41b9852704462ef46cf837d04f2034439e81570aae10d40ae85e9061e1bac37686df0bb2044c39283d90572334c2a382bb0c9a106c2248ab71d1a40343e28f3281a3192c398844480772ef439c873f0ea6192c323855d0e4a0f642218bf11b66034432c8a8b160a3104604803b12e103466228a8f12ea2c1c606803b80760474740405f80be415204ec09d0156034402a80de81a3157c2238cdf0d0219f40ff864b0e6d0276293809d006e004402a409d822e0154826800d0581026e00d811f1c460274714897908be2ce491f8e2d15661524068812107aa026a04ec09d016230ea090c373013b01542fa809c823f26b400d4111930a04261b58a8c820304cc31a824c818317bc849409f8162004204ec1011bed008647880548037008400d801f803200ba00dc01b004202bc0058a988037006c20281211bd5006e00d80111bd5006e00f8021013a030485b879700350276867801f803e008431380af0739007e1f880210c4e007c6e082ab025d021689182ab1e11007e3138405003d00ce2b4879e805b072c8d88d5b03360acc15a81b303a20312010c09f0bde1d1404f810f013e17bc04f8021005a38d43128e4a805b17140e585eb1ab614440cd802d0f2e117c155829d083208f43608084805b072c28885c5005a03bc46985d5013a0424034826b03660f2403c847f0066135c00e8dea8213072c0778511022206cc3778dea813b072c2ea80ef0a2202cc08881b30dde0272034c79f047a114c21b402d8bd6072c288822903360aec2f88d5b0b8a37ac084802d10ea097c05c811f079601a208fc2bb0be206cc14c80698e7e152408f862500d2433208fc39b222501a686290cb216e251c861402d8bd6072c178824d06860cec6a48c57005a2cbc0348535022b03fc05941098abe02ac178833b1a9206ec42584448043027c0108109022a17ac8d881ed0162027208ac5ef013d0426010809f039617bc63586250295008604f85f1112617ac05485ef021204ac0e380ad022a04dc906802105b602c42938d0d0e2a1ea41ec83370eb2151c15b811e826f071c497859b0eb63432095c0ad013e04242f7889304a2027c396826b023f38d43128956821302a444985c50396144408480ad0e5a02443cf864b1b66110a088c237063624ba084c893125e144205cc5b70171027e0888119022241e431086270212004404f8e2b0f2e420a04fd087214e053c84390a704ea027a084c405022241e431086272126426c84785e70bda337c05880ab0abe118c2338109088e103426b801c823312b40084111a0f2189484a410f811202c40c740f7837a3f5a07ac8d305b646c42f580f5241a166c430834719fe0c5c43d40f585b6067461291b10bd60a9c46985f110f6311c43b86c501b2138c0a681c1082a33fc0d68439189203d403c81bd10590366469892f011706640ce82e70b3500460908011007a022c00c8f2f11e23dd40888f49022e2f0a045c121002200642f6802f162a022c01b906f004e41c408b82ab0606416c5c08502811704840088019162a17b401785e7011644dc89c8eb501b2431408b893281b3081c3c9810e811700440908b150bda006401780090016149c0458117065a3c04056856b1de5022e0dc8019170206348d28be5097a2a6400d856b015a43ea008c5e70bde03dc00890912126022c71581bf000231d4775811720f1022e09085ef02323cd400880f721262c54747820d025617b406c85e510ca197416182c920fe425c056808b00ca229422340d9824217bc08c8f35002203dc8498b151d1e08343109079022e175c7758449201e460c3e080d909be02b483f41198bde03dc849811f0c42)))) (q (q (ReplayFast.packedGroup 6 0x3b2c26585f100d1005600780291dfe005472e8b15017a3bd200ac017002a3bec501834f00c3066c02cc1af057100a600b82db015a30940a14021801e3bdc15380170d3602b4770854f0286072c8d88ca11dfd005602c801501023bca00ac0290bde0054781802103d602e2014c0291dfe005c0588060804300a477f80171de2234c010809481830c4c67f40b9802e0ba47784085801e2f5a040c0ad028501660148eff0bde005c0e58c250a2246c41f585f105760814061805880c7003c5774059801e3bcc7788c031e0500a60148ecb0d36003c00b85f11e02029c0a18ed9184a0aec2c940298bd617c42f78f01016a1aac00b80631de602c477b8029099601a415d8c25039a0162031c00f235a1ff477c86f7058e34d435a8ef50e820a7202ccef71d963bd426480808063003c8e64029802200562f88ef7002e030477a8059002a181c0e58c250a22021412684370452130405c8031083211bc3258157084d005600b8ef701823bd402c8f011bf617ac01482bb026a06740cd801b1de2081446081b50392483443d8ef3102a003c77c8eff0dee2b64302918f1db20054154831b12b100a60078ef71e02005c2f58ef900c63bcc0548ecb00521cec77f4063801e030477a85eb183a003c77c80171e020be41828ed9018a06d40e480e110f63bfc0ac80d9003a0fe4031810d193e138c234817d078603fa062c00f05f2005c1f581990366232c77840c1880a030404285eb0101021600b85eb184a030c15d80848187005c2f5875303a603bc0e58c25049a0fa437780b9071d030626084c7094502f62638352816f043407740a3801e2f92050c65d22c20eca04ec00f0bc9026e00791d6811b003c38e40859dfe01a600783d680c302bc0a180191dd6234c05780ab0a22072c03485f100c202147818f011de63b647708c911df5016605e916b00c2335c238823100b22af2042c01f010a005c7754085803e3bac05785eb0abe126c2f78143039614440428445246a111c6648de90905021612680ab00d102060078dfb1dea18ec77c407f833212840d681fc80a30f3c1e080c48043077c084807e8037066c0ce822f0b35003e01080510036000c0078fb70c4a17bc7ee407f83be2a7c6aa833480a30144010810f043e01bc007809d0035008603f8021001e3eaa03fc003003501d6093907880df09840ff400f80ea01fc040800f1baa0212007c08d010201d4028801b001e119c057806e811b01fc03a808580360004602408180fe01d46f5407f80fe01d404080211bd902060288095021d01fe2f7808080eb01d4046801f010a01fa046c075003e02b4042805100aa023410f904e811b01d40288085040226b4083408580ea01444d6810e80f709ac4474075815e014429380750bde0a3c31283bf222501d60288527003e01d43128011022501d683d800d20ed01ce0e3819880c70fe423483d480a302340398085021e01ec03b81c907ce019c00d800f00a2026c18885f10bde01d44cb855d0aae02842ec847300c50286289816f018e066a028c08d00e60214087807b00ee07241f781df0036003c10e8dcd0d5e065416f80a300a1027600180011db1026e042808d003617bc0008bc90c3a000c76d408d80e60214087807b00ee07241f3801b001e098431a81b306220c2c23d838080ff01fc00d4085804246e403980818036008403fc00f0bea039a03dc02106ae17bc04e407380e61c0c039862107e2007c06040738e8a214400f85ef20f10086002801b803601ec010804d8c6a043a010c021011a027403d801b00fe01cc026808480f7006c04d89ad00f60204008409b81360234010809da136187c849409b8102006c0108089012a025c2f7829e812f072c099819b049a0cec13081b2812b077c67a821f03fe08042f5809502b607240cb82e105e9025610f8d0b1ae5020604085ef003602544d6804d011a039204ac08d010217bc8498021010217bc046861f21350206058808d00360084040809503160a7c0e58d5b0266093407c820f06f10256046811f0101023600c807b009a0cb40578010810b2f546088467044a11f4098407b809a020449b80810c4601ea040c10f004237b203dc04d00423702026c07b00360084040923d04d2120469f804d06f2058c3c04081811a0204835807b0036191402a4081811a41ac046809d1ede006c087808d013644a456684df012a025c3f7805b00420204293808512d63aba04ec08d00f6006c08780a7013a015482a409d816a00f4490800d0016131204dc08d00f643d2046c62300f6006c0878021011a015482c408d8c4601ec046802121f50236010801b0c4641c40468527073a44640538f75159a02bc897408d8c3a188c8a040818e8e451a03dc09f015a02c4087802101020234006807b001603ec1558fd2812f0084824902b0c3e149c82240958042006c0398b150679023604080b1015a027c08782a709ed020605880ad013e043c01086230b7a188c010800d00f6002c7ea852701f501ee0c582ab11f90086010810f004217bc010801b00ee07241f5807b0042006c6af807680f7008400d807703920f9c03d826103660c4419d830b070235a423d407b80360084080829e80ef077c088405f83be17742eb845708ba00ec0f2805f00ea0e5c4c240758bc22c6c03383e70392234c8fb819b06760d0c05980ff02de) (q (ReplayFast.packedGroup 6 0x2b41538059005a00547f98031033a066c10281b500a2006c7fd881700222bf2028c091006302c402280890be200b40568015054e32c402c802505760b6c80284cb02161f548db8b151cf9005605880450112224c028801505660b540364015802a090403580b1008a02240ce820500c500560288031005a016403580b1008a02240568061056630940ce819b141e08144608381002a030c3d380cb18b501860588089112601b416a8167057101460188051005a0114056831300c2029439682b90576026c7ef40a5805a02b40588045011217ac0188051014a0c4c1f480250be2224c02c887b00d60a9c120826d0d46042c0a291d506c2401c7fe900318e63fd44b686890dee0a1436a8bec814b149c02c409180c2482c0224061808a01ac0588089069e0ad40c0405180b2011405880890be2224c05680a105b646c401083e5018230940ce8d6502c20f0c460807105220052018c0b1008a0224018805101820282028c0ad005a3f7c02c80b1008a022444980a900c20aec15982d500da026c0cc81b300a205ac048409b805a016402285eb015a06d40708fd880db166c1be8199052606ca030c045006202c40308088806302c40448893056a0dbc430402d806201b401287f1005a141c0588011004a01640548b1501360164012810d013a028c3e088b50a4e0164260841708361064224806b0162011404485eb004a02a415380a51ed63f443ba8f6c814b132c8c1820b2279026e75d809b1cd500b6036805900d6011405880890be20094054802d229a0d842a791491ee6132c0938c0f0e863af490d913e805b016402280b1011217c40018527005a393a036c045016202242f885eb1126016443d806b004a028416d8877062648340ce84c10242081440188270cba01b202cc04501620224012800d015a016416d8c250722208202cc025001a02b47e780450be200940069117004a141c02280b1001a17ac0548109021604348bc91d501a645a425a854900b20ad405284cb049d02967b38f651ec20fec36b405980d602c40228089033a066c10280e7069e0162035c06b07320092010c2db004101ae0f88045016202242f885eb112621ec01280a9219a3d24283809b021a432c2608876808b011483c8045201e03d4012804501523cd4035909b0a9e149c58a80f7212501ae07a8527008a02a479a80ad1f5603d40589093014a152458a8447088a3a3c09f844908ba04b4105918300d2000c3df87c112ee11fc71587d5104e1134066842b145e130429f806b024602fc0718a0a814b011484980b1002202a479a80ad1f5603d4012811f212e057c747813f025a082c0038eeb0096033c4b98239083228ac435843d0aba02920afcb1501e903de747812d04162ac207ac0450206009204cc12d02be011a012c0450162423c05882a70112224c2f8809916d203d40cc819b056606cc012826b000e005207ac08903962e1204cc0b1083e02b404c808905b630943d940a1816202248d881c705b606742f888930bd6283c00d837d0e2e130c1678ce0813317ac050817701ea06d404c80b10bd602b48928ae10f3103d60588089112602b40cc819b056606cc012826b01ed0266058809901e905de0588089184a14440e58186823708140bd40f582362cc2050c0b1011217ac07a80a1031606d40e58176831702c404481990336061e10282b302f705ec0d941778132394c08dc1471ca9026605680b10132051c0018fe4814302c40448893015a106c20b81a118ae02b405887b2808b0a9c0228818812b02540338635012e03240c3811b013a000472680a11c89046e04a88d300ed02560c580950bde18d4064805b0311032606481158a4e18d402f40c98bd618d458d80970bba062c2f7804b0bc2016c0c885c9087203243ff88d3130a077c10d837d0786046c69281148193012c2f08635012e016c0c585ef0322172421c841704e647dc0bb89851a4a0f0c06480ff037a07a20c8c70f0906111a0c5c635012e016c0de800106f506264cb862b08861bfc2bd81b0830f18d404b81ce830306740bfc20502b105f6840800d20f905ee084824122f203920b9d115221e3d7c886815b222d05c6182813282df132c05e416b8eb2192c214416787ca0fbc16a8860829f2f6483f40dd829e0372019c0170a22072c469803282cb3cd4161907e82bf1ef4084415d808a41fa007c00f19950116007804482b7003c4a74141801e0502070c00f01c10566007918e82af003c2c94155801e307a0a9c00f108d05460078a14829b003c631414b801e102a0a3c00f0c090516007917a8287003c436413b801e0ca209cc00f163104d600788da8267003c6444131801e2b62093c00f23bd0486007813a823f003c650411d801e3072089c00f23b1043e007886e821b003c46e410b801e46b2084c00f22e9041e00788728203003c8cc40fd801e190a07dc00f0e5503be007866a81cf003c0fa40e5801e07ca06cc00f2325019e4d6806681a3003c45140c7801e3162062c00f2339030e00786908137026c4b64035849600d2029c0fd038a2c9402940bd801e31f205cc419082e11241dc408186860d044634069800e2002014c24d002e072c61285110bde2a9c37285f1064606ca010c5eb112621ec62386c5241a223200ac01711263bdc0108f0300ee3bc40148eff002e17ac00a82bb05b2) (ReplayFast.packedGroup 6 0xa3413d401b801e00e402a801b015e02244d685ef002a01348a091270a1244ec879854f06be18d475b88f90be244fa026c00f0072015402780af011200ec02a8e51000201342174055815e0454044401b8bd600545d58b092066408c02a903902b6006a02ac00f015e022402a803911a601dc027903c80ab003c0578089135a40d2028c3f707de08ec6b8404f815e022406485dd0bae0814224804d130a03e4469838c809b02bc044804b0bba086c01d8b150bae077c6c585e10bde029c00a837907860f9c692807b01fe260c0c84045833a066c14d81c9022100f60578089039614446ad8367247603cc0d94039802a00e4874800f002a02bc1ba803980720f1c01c800d001e02bc044803d007604d4861403d8072003400780af0112008c86189ad224e003400780af011217ac8928ae10bde02544618ef7009a01bc3448eb3040a052a01cc039001e02bc0449029026a42da01cc00f009a02bc044803b135a17bc2f580a7007217c44698172807302240ef80770312098469f82ee8047008c007402f8f4e208c0834023815e04d40444017805a017a008c01501ba249c059400f802e149c7ed80230bde00bc00b8023001e0064008400f802a3f0401780170046003c008d09701ba0042007c017002a00f400780dd0165003e00b803d005e18a40078fa2805f18a402b802f00723eac00c8303018e3e8201cc045002e3ec400c803d1f4a003e0078030805f17bc011c051095a20b402a8045002e014406e8527095a02ac03080390186208c0178405004601647d9800f009d008e785802311a101661af89410202227201cc02f002e149c02a8051095a03740228061002a425c54090070072250452f402f802e149c02a8051095a03740228061002a17ac0848891005e2a047ff9007200a297c7f8876b06be1a240a183b101dd00be02a8051095a00540178fc72006131402c8338805f01140288055002e0374293801500fa17ac08587fd0e2612b4030851d0dfa00bc7e68fcb1f860c343a186f70d121aa4642402f80aa3f8c022805100aa005c06e8527002a01f408580830ffa030c41184ad0156018418687430392018c017805a80c70d7c51880fb0ed63c5a030c0151ffa3f145258a4f00b23fe2028c0170a4e3f6c028805700aa13347ee8089008a005c34480c302121e9c4488fe11fc62c543b58e7701de0c2423a8fb70616025476c405f9ab614440e5817480a33eac028801680af00547e0405580c2005c00f85270936015402b85d708922c54095805f1fb63f747ec8fb715d239da014cb1500be175c22e8015184a144401480630df207bc19740638bae00ac121803280c3007c2f58faa80b728640808a5e80b30d7c0804045808a17c47d5405781123e7a02ac01500aa06140448fa91f4e3eb449d891514c1011600c8fa1002e149c00b8045001e014600a803d0165003e00f801701ba030c66384ad007a2c540078f0b1ce2297c5038a4a801f030c41187a703063f7c162800f0f6a3ff2007c7c7058a003c7df4045802a3192018c0150165005e7e78017078d00be1a7835d130a3e3200bc015002e3f3c0068fc11f5600640178bc11f4200847f140178062016c00b809500b6005c00a8fc1052200947db40319f9e00540068fc11fae3b645e080ab0bde230c2f88fe100fa17ac09a8fb70c6a0c2c03383a31cee025c3b28fe3025a0cdc56e876b14e900b661281cb01022912012c1cb06b60212010c0c5123900560568025005a00341c28025015a23340128031004223c400a80ad013a1974002802d1fc638440478de0806300540568fd90a4e00c426084170836008401281b9013e00540568b151fb6028c14691a5236639ea018c021004a06e401688f1002a02b458a80311fb6028c08991a50a9e46cc73f403192120092016c015108100860108019004b005401280ad1f5500862258015804a002c00a80b1211d0056018802d001600840068025210600541b991ed0f560094056852717b6015c338856507ca0fbc67087390dda0c9a018c031001600340128527210500c60058025001a420c01280210016005401880571b2e403c2a78021002a002c0128113000e130477586c924060ad444140318016009484d402d8042009400a89ad06da46c400a809f23da0dcc67f81ab0bd202ea010c00b004a008408140278bd24262010c021004e002c00a802501523cd408584cb023e47546f08549213611143d5837301d5009e5618025802a02c458d8088804340e40548021207605bc791402181523c8c0618cc70a4e1b341538b1512523a1c0138a07206900560588045011217ac00a8031184a014460c802d004a014428380b1008a0224018819b036a309400a800d0152008402c80610982105c20d814707bd0186012802d017a014202cc97b0219008600a8025001a40a402280a10162022444983e5006248340608161078601440cd819d184a17c40108d65118201c40de4051802a2efa018c02d002a02c402280890bd6009405480ad05760b6c0188f0b1f2601447cc4031808a00542f590330162011404482db057600b400a8025001a02a402c8031205a25ec0a64059a03a3c74028c4cb029900c602280b101120acc018811b033100c602280b101120b6c15d802d002a06d40e580e107bd00b600a8045003717c481d4015808a02c404485f10bd6))) (q (ReplayFast.packedGroup 6 0x400a810d0a0e3902007c00f002a43c2009c00f002a1852007c005095a000400a8013002e003c04485ef0be226b487a90f921e6479428387cf116a043426080b8802f0014006801521d1004e00a800508b200548578009002a41fc00284ad0112000406d80150a4e2c548798e9f00a2082c0098f5315c6006487b813d21f600a40fb4013802a0014256808900a2000406d80b500be07da007c009003d0016000800b0026006c00240078002036c00b4005802a001483f905d003a42bc0038749001e38ec0bf8510800f005400081f7002a17c487c85ef21ea14441028c250576072c0558f53003a42bc2f590f10002036c24d90e90b86042c00387a702b21ff477980e5069e34d4016824121ee06cc4698ac10ea6017a00ec015000200ec0fb4005815600040028f351e463cbc00e8f49135a17c47b68f731922055c01c8f74803b02ac09a8f22800b001400e904f201e26b483c835b000200bc2e190950bda054484c401d800a03c42f78023006e17c400e835b004900760008021003a12ec00180b71c3900de01180f1135a000400a87490be2054401b4025810a072c0124037826a40ea012c001005e1b6a011c0f1135a406400085f1219a0c1409990cb01b20d3c356801d097648a2010d03b02e240e2002c0ab00420cc40108005004604d476a80008047000461285f1057600940ab903a804300148278135201d001600280210046420c06e9097201e04041af849b2135008e05580010bde037c01d85f1006e40a488891171922008c88c80398576011201bc5f10002037401b913f02e244f201bc5f101ba17ac2f7803b0156005403f820500460aec163819b2286108c89a4021800a000483c90b701ba432c2f88edf02650016000802105760b1c002907920b630942a640058156000401b85ef01be00ec2f885eb033a066c0228c5d040a06d4002913f228240d4481913a800b00e400290371c3a2b1481940399be63ad45628eb8806f413c8079093212e067462e82051d1e04b4575844f008e13043e086c911721d0407e40218002008401b904f212600e42f690950bd2424431a8e8f0006113c71588e3035100e60008157213100de05585ef01be00ec2f880238002047418287508043000483c85f102ae433200dc015030a063c00d801f802a41fa00dd00f0036004c0558001002a001c775816520f2017401f401b80260d6c0558001002a01a40018e2b02ca27041da8e8f2126024c18e401380260024847401980562252009c5f1011200548778001225a055c15d8c250f39003e00180008013002c0004005889e0262000c005001e02bc00480430002003c0578005211d00260028001001e02bc8478009011a00145e04009905a00160098001002a0574006801b06b6003c0538005003204e48418f350f821fbc293909300123a3c105897f0666460a004c00d00322c5484140058026000400a815d001a006c1ad800f014e0014827908302ca149c1da9092800b0034009801b000200540ae800f014e02bc0028ad51e5e149c49d8508800b0034057800520be0b0c49d8009138604ec8888663060e3aac1028128800b007c0f580a70a4e001401b80df20e210cc2a7899c800b0b0c49d89c3027610ec0028eb7040a259c724401b800200540ae9029201e2c2400c8527003e402481a88fb2079004e00080150026403c80c8b0920460064068900880270034000800f014e02bc00a801321d22b548418019025e008482f40138002003c05380af002a149c009801920fe41e479a90930bba175c102821d08923a3c8c187bf0f761fb48c8896b2136006c08b91e52129006e2eb845d0096177410a821b00323bac2b48b410bc60dfc2ae91bb01d60df41a782af1462425a009c00f015e149c00080a7002a006c009907f20f23cd458a85d709be04dc2918e8e8027003c05780a700360024009401b806e037c08b905a8027005400f85270026012477990fb21e615142a78e9f0146083408987bb0951004e0078001014e006c2a780128037007c03a80d11ee9004e0078527014e0d7c0098ecb0a12151473580a3041a03648d281a50319004e1af82c3123a0e2c41e84c10fde312c4bf80d11d2d000601c801b0002004c29390c6802700e400080130a4e40d2009c00100720054011852721e50006000801b001e02bc5d5882d0046430a000c01b001e02bc0448015000217bc81b90f5026a4322000c6290036003c0578089002a0004026803d00260f941f4823b0332015413581631669004e00786290036013401e8001015e02242f580a7002a013c02a801321e240cc8628f6b1d6a04e41ad812d0fde04940a480848027006c026803900264064743820b063e469a009c00f0be202bc04480390036013400a80c30c5200f402090af0b7e38d474b90cd025a056c8658013040a022a009c54b0f82004a020c54b0f82003c00d8629007a00e40578089002a00bc71d80491d3e04b410580138082004c40b40559cba3b847788a051de5013e00780af011218a400d804d0cae013c13b8aa700e5013e00780af011218a400d804d00a2096c1be81ad1aad0006000804d962a00e2000c629003600e400785eb007a013c0da804d0836105422480011c6a391c0b68df2809f18a401e80af011200540cc819b040a0aec0008e1d1c7604ec71a404d801e18a400d803d0bd6) (q (ReplayFast.packedGroup 5 0x23ac2838305075e40ca003c005095a003c004800321220224006910f001600040039135002223ac2838305112e3dac8fb903300ee43141ad8b9f10722c5429391791d6a28bc89840118006003c0048fe6800f003c001800101b60014006910f095a00248488089002200a479240038012001400584ad0002036c00a86cd000602240a040038016001400080150262006c00980030a4e44f2001c013002e000400a801b0012036c008909311a601dc00c801d098210640018e49000e00ca00ec00921260004005800517fa0aec6128f1a8027002c0028001002a04c418285070036004c087810d023a1bd426082bb003e1b1c8a14017802e000406d801b000a12b4004909b0112002c00a81312296234c00c8030802b005c00480e90026002400a80ed2129005600e801b00260024002800b095a0054044904f007e41e429380d4803b006c00e8021000a0024256800101b6005405985f11672424a010c527227d0076005810b23220424448801b003e0aec156834f003a18a400d802115461ce43a086c10699008634480130ed205e414280ef048211d41018079219a0924780401d8016042c8c8801b003e0aec156834f023a0be4004800f0be200740108769050a09041019079190e403a010c005095a000406d873f0de61684226401d884a1af41dd401b801200140069083100e001400584ad0002141c0988157021e02f4455824e802f004c002800d0036444c00b800b0002374c403401b800a005c009800b000217c404e865d003a4514283830502aa0a5400d401d802e001400584ad011200742f8803b0002374c3a8401d803a004c00b8005001600048648dd30909007600980170a4e007400284ad0112002c1ae801b01da002c1d4801e803b008400e90c6804300142568089000200ec78d401d800a12b4044800b00020d7400180850396392200bc009000a0034841801d212e005c2939092803b00240078005001a420c256800101b6005400e904f01ae02ca00fc19d03360814211401d8026002484a8005001a420c0058015007e028c08490790f9e22d48bc835d1816054c0b281051d1e05a4849401b8016054400040178012001400589fd201d004e08c8004801f000400485eb010e004c007895b098210b400485eb00160014000904f002e425c1628bfd004d005e00780090bd6002c00080150bd21ffc84c816502ad004e009800f000a12b400080db006a069c133824b0056014c0e14013801217ac0058005095a000406d909b0bd2403c032871f2131003e2f5800902060012005c005095a000400a8013001e002c0be400f8002036c00a8013029e0014007895b0982) (ReplayFast.packedGroup 0 0x9001e002c00280010006424400391390022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42246 : (runProg 6 (evenMask 217) (s42246,get4 s42246 0) p42246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h69 h77 h99 h101 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have good : Claims4 f s42246 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3465,Z7393,(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5062,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1657 96),Z5728,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6748,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3704,Z7581,Z359⟩,⟨(R u32 Z1206 32),Z5167,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2019 101),Z5865,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u115 Z2832 115),(R Z6933 u77 77),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z565,Z3875,Z7714,Z565⟩,⟨Z1374,Z5292,Z1374,Z1374⟩,⟨Z2193,Z6186,Z2193,Z2193⟩,⟨Z3077,(R (R Z7143 u35 35) u99 99),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4903,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1520 32),Z5507,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),Z6492,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3253,Z7284,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R Z7434 u77 77),Z160⟩,⟨Z1129,Z5082,Z1129,Z1129⟩,⟨(R Z1843 u35 35),Z5752,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u49 Z2688 49),(R Z6790 u77 77),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z403,Z3764,Z7615,Z403⟩,⟨(R u96 Z1244 96),Z5188,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5980,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2887,Z6985,Z2887,Z2887⟩⟩,⟨⟨Z628,Z4741,Z7762,Z628⟩,⟨Z1408,Z5334,Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R (R Z6258 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R Z7192 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z941,Z4927,Z941,Z941⟩,⟨(R u96 Z1558 96),Z5558,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),Z6566,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R (R Z7311 u35 35) u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3564,(R Z7470 u77 77),(R (R Z268 u2 2) u5 5)⟩,⟨Z1148,Z5116,Z1148,Z1148⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5798,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R Z2757 u50 50),Z6841,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3825,Z7651,(R (R Z483 u2 2) u9 9)⟩,⟨Z1313,Z5234,Z1313,Z1313⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2991,Z7027,Z2991,Z2991⟩⟩,⟨⟨(R Z719 u77 77),Z4779,(R (R Z7790 u35 35) u99 99),(R Z719 u77 77)⟩,⟨(R u96 Z1450 96),Z5381,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z6328 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,Z7225,Z3158,Z3158⟩⟩,⟨⟨Z1008,Z4979,Z1008,Z1008⟩,⟨(R u96 Z1600 96),Z5597,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2468 48),(R (R Z6598 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3378,(R (R Z7344 u35 35) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z308,Z3635,Z7525,Z308⟩,⟨Z1186,Z5144,Z1186,Z1186⟩,⟨(R u101 Z1957 101),Z5834,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2796,Z6895,Z2796,Z2796⟩⟩,⟨⟨Z519,Z3857,Z7682,Z519⟩,⟨Z1348,Z5261,Z1348,Z1348⟩,⟨Z2172,Z6116,Z2172,Z2172⟩,⟨Z3031,(R (R (R Z7073 u35 35) u77 77) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z749,Z4861,Z749,Z749⟩,⟨Z1486,Z5416,Z1486,Z1486⟩,⟨(R Z2344 u77 77),(R (R Z6414 u35 35) u99 99),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3206,Z7251,Z3206,Z3206⟩⟩,⟨⟨Z1037,Z5032,Z1037,Z1037⟩,⟨(R u32 Z1640 32),Z5681,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2485 112),Z6696,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R (R Z7368 u35 35) u99 99),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3491,(R (R (R Z7402 u35 35) u77 77) u99 99),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1102,Z5066,Z1102,Z1102⟩,⟨(R (R Z1733 u33 33) u50 50),Z5734,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u115 Z2660 115),Z6758,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z374,Z3710,Z7593,Z374⟩,⟨(R u32 Z1215 32),Z5173,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5871,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,(R Z6945 u77 77),Z2841,Z2841⟩⟩,⟨⟨Z591,Z3879,Z7726,Z591⟩,⟨Z1381,Z5298,Z1381,Z1381⟩,⟨Z2208,(R (R Z6200 u35 35) u99 99),Z2208,Z2208⟩,⟨Z3082,Z7169,Z3082,Z3082⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4910,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1530 32),Z5529,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),Z6512,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,Z7292,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z186,Z3525,(R (R (R Z7444 u35 35) u77 77) u99 99),Z186⟩,⟨Z1134,Z5096,Z1134,Z1134⟩,⟨Z1858,Z5764,Z1858,Z1858⟩,⟨Z2734,Z6808,Z2734,Z2734⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z3771,Z7629,(R u73 (R u65 Z440 65) 73)⟩,⟨Z1255,Z5197,Z1255,Z1255⟩,⟨(R u112 Z2074 112),Z6004,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2892,Z6991,Z2892,Z2892⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4749,(R (R Z7778 u35 35) u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨Z1412,Z5352,Z1412,Z1412⟩,⟨(R u48 Z2254 48),Z6272,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7198 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4935,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1572,Z5566,Z1572,Z1572⟩,⟨(R u112 Z2432 112),(R (R Z6578 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,Z7321,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z287,Z3577,(R Z7485 u77 77),Z287⟩,⟨Z1164,Z5126,Z1164,Z1164⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨Z2776,(R (R Z6851 u35 35) u99 99),Z2776,Z2776⟩⟩,⟨⟨(R u73 Z489 73),Z3829,(R (R Z7656 u35 35) u99 99),(R u73 Z489 73)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2145,Z6060,Z2145,Z2145⟩,⟨(R (R Z2997 u114 114) u121 121),Z7036,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z4791,(R (R Z7794 u35 35) u99 99),Z724⟩,⟨(R u96 Z1457 96),Z5393,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z6348 u77 77),Z2295,Z2295⟩,⟨Z3179,(R (R Z7229 u35 35) u99 99),Z3179,Z3179⟩⟩,⟨⟨Z1017,Z5000,Z1017,Z1017⟩,⟨(R u96 Z1604 96),Z5642,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),Z6644,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,Z7350,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z334,Z3652,(R (R Z7534 u35 35) u99 99),Z334⟩,⟨Z1190,Z5149,Z1190,Z1190⟩,⟨Z1962,Z5839,Z1962,Z1962⟩,⟨Z2807,Z6906,Z2807,Z2807⟩⟩,⟨⟨(R u3 Z530 3),Z3861,(R (R Z7688 u35 35) u99 99),(R u3 Z530 3)⟩,⟨Z1352,Z5265,Z1352,Z1352⟩,⟨Z2179,(R (R Z6136 u35 35) u99 99),Z2179,Z2179⟩,⟨Z3035,Z7097,Z3035,Z3035⟩⟩,⟨⟨(R Z771 u77 77),Z4875,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1499,Z5459,Z1499,Z1499⟩,⟨(R u48 Z2351 48),Z6432,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,(R (R Z7258 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z1041,Z5043,Z1041,Z1041⟩,⟨(R u96 Z1645 96),Z5695,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6708,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3439,Z7379,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3498,(R Z7418 u77 77),(R u3 Z146 3)⟩,⟨Z1119,Z5070,Z1119,Z1119⟩,⟨Z1749,Z5740,Z1749,Z1749⟩,⟨(R u115 Z2664 115),(R (R Z6770 u35 35) u99 99),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z379,Z3733,(R (R Z7599 u35 35) u99 99),Z379⟩,⟨(R u32 Z1221 32),Z5178,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5887,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,Z6966,Z2865,Z2865⟩⟩,⟨⟨Z605,Z3883,(R (R Z7736 u35 35) u99 99),Z605⟩,⟨Z1394,Z5304,Z1394,Z1394⟩,⟨Z2231,Z6224,Z2231,Z2231⟩,⟨Z3094,(R (R Z7179 u35 35) u99 99),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4915,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1534 32),Z5539,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),Z6528,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7300 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3536,(R (R (R Z7454 u35 35) u77 77) u99 99),(R (R Z190 u66 66) u67 67)⟩,⟨Z1140,Z5104,Z1140,Z1140⟩,⟨(R Z1865 u99 99),Z5775,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2743,Z6814,Z2743,Z2743⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z3794,Z7638,(R u73 (R u65 Z452 65) 73)⟩,⟨Z1281,Z5206,Z1281,Z1281⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6014,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z7000,Z2962,Z2962⟩⟩,⟨⟨Z678,Z4757,(R (R Z7782 u35 35) u99 99),Z678⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6284,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,Z7209,Z3134,Z3134⟩⟩,⟨⟨(R u115 Z980 115),Z4941,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u32 Z1576 32),Z5581,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R (R Z6583 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3614,Z7494,(R (R Z294 u66 66) u69 69)⟩,⟨Z1172,Z5136,Z1172,Z1172⟩,⟨(R Z1946 u37 37),Z5817,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6855 u35 35) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z497,Z3842,Z7669,Z497⟩,⟨Z1335,Z5250,Z1335,Z1335⟩,⟨Z2159,Z6076,Z2159,Z2159⟩,⟨Z3006,(R Z7053 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z738,Z4816,Z7823,Z738⟩,⟨Z1472,Z5401,Z1472,Z1472⟩,⟨(R Z2319 u37 37),(R (R Z6365 u35 35) u99 99),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3184,Z7237,Z3184,Z3184⟩⟩,⟨⟨Z1025,Z5013,Z1025,Z1025⟩,⟨(R u96 Z1608 96),Z5652,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),Z6664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3412,Z7355,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3660,(R (R Z7538 u35 35) u99 99),(R (R Z347 u67 67) u69 69)⟩,⟨Z1194,Z5153,Z1194,Z1194⟩,⟨Z1969,Z5848,Z1969,Z1969⟩,⟨(R u115 Z2818 115),(R Z6917 u77 77),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R u73 Z539 73),Z3866,(R (R Z7699 u35 35) u99 99),(R u73 Z539 73)⟩,⟨Z1356,Z5270,Z1356,Z1356⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨(R u115 Z3045 115),(R (R Z7109 u35 35) u99 99),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z775,Z4885,Z775,Z775⟩,⟨Z1507,Z5490,Z1507,Z1507⟩,⟨(R u48 Z2361 48),Z6452,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R (R Z7262 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5053,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1649 96),Z5706,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6719,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3451,Z7385,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3510,(R (R (R Z7425 u35 35) u77 77) u99 99),(R u3 Z150 3)⟩,⟨Z1125,Z5077,Z1125,Z1125⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5745,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2674,(R Z6779 u77 77),Z2674,Z2674⟩⟩,⟨⟨Z385,Z3760,(R (R Z7603 u35 35) u99 99),Z385⟩,⟨(R u96 Z1236 96),Z5183,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5951,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2870,Z6977,Z2870,Z2870⟩⟩,⟨⟨Z616,Z4733,(R (R Z7740 u35 35) u99 99),Z616⟩,⟨Z1402,Z5312,Z1402,Z1402⟩,⟨(R Z2239 u99 99),Z6240,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3103,Z7187,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4921,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1548 96),Z5544,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),Z6548,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7304 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3557,(R (R (R Z7458 u35 35) u77 77) u99 99),Z261⟩,⟨Z1144,Z5110,Z1144,Z1144⟩,⟨(R Z1869 u99 99),Z5784,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2750,Z6828,Z2750,Z2750⟩⟩,⟨⟨Z472,Z3816,Z7645,Z472⟩,⟨(R (R Z1302 u81 81) u121 121),Z5225,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u73 Z2113 73),Z6026,(R u73 Z2113 73),(R u73 Z2113 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7005 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4768,(R (R Z7786 u35 35) u99 99),Z694⟩,⟨(R u32 Z1432 32),Z5375,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z6308 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7221,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z993,Z4950,Z993,Z993⟩,⟨(R u32 Z1580 32),Z5585,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R (R Z6590 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3343,Z7336,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3618,Z7500,(R Z299 u66 66)⟩,⟨Z1178,Z5140,Z1178,Z1178⟩,⟨(R u101 Z1953 101),Z5826,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2789,Z6880,Z2789,Z2789⟩⟩,⟨⟨(R Z511 u66 66),Z3852,Z7674,(R Z511 u66 66)⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨Z2167,Z6090,Z2167,Z2167⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7059 u35 35) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z4846,Z7845,Z742⟩,⟨Z1482,Z5406,Z1482,Z1482⟩,⟨(R u101 Z2332 101),Z6384,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3192,Z7244,Z3192,Z3192⟩⟩,⟨⟨Z1030,Z5019,Z1030,Z1030⟩,⟨(R u32 Z1632 32),Z5660,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2481 112),Z6680,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3420,(R (R Z7364 u35 35) u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3697,(R (R Z7569 u35 35) u99 99),(R (R Z352 u67 67) u69 69)⟩,⟨Z1199,Z5160,Z1199,Z1199⟩,⟨(R u101 Z2006 101),Z5858,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2822,Z6925,Z2822,Z2822⟩⟩,⟨⟨Z548,Z3871,(R (R Z7703 u35 35) u99 99),Z548⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨Z3061,(R (R Z7139 u35 35) u99 99),Z3061,Z3061⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4899,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1515 u77 77),Z5499,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2375 112),Z6472,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,Z7273,Z3249,Z3249⟩⟩,⟨⟨Z1070,Z5058,Z1070,Z1070⟩,⟨(R u96 Z1653 96),Z5716,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,Z6737,Z2646,Z2646⟩,⟨Z3456,Z7389,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3467,Z7394,(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5063,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1658 96),Z5731,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6750,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z360,Z3706,(R (R Z7588 u35 35) u99 99),Z360⟩,⟨(R u32 Z1209 32),Z5168,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u99 99),Z5868,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2833,(R Z6934 u77 77),Z2833,Z2833⟩⟩,⟨⟨Z567,Z3876,Z7715,Z567⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨Z2201,Z6188,Z2201,Z2201⟩,⟨Z3078,(R (R Z7144 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1521 32),Z5508,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),(R (R Z6498 u35 35) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3258,Z7286,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3521,(R (R (R Z7435 u35 35) u77 77) u99 99),Z161⟩,⟨Z1130,Z5083,Z1130,Z1130⟩,⟨Z1844,Z5757,Z1844,Z1844⟩,⟨(R u49 Z2692 49),Z6793,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z404,Z3765,Z7617,Z404⟩,⟨(R u96 Z1245 96),Z5189,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5992,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2888,Z6986,Z2888,Z2888⟩⟩,⟨⟨Z634,Z4743,Z7765,Z634⟩,⟨Z1409,Z5336,Z1409,Z1409⟩,⟨(R u48 Z2247 48),(R (R Z6259 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R (R (R Z7193 u35 35) u77 77) u99 99),Z3109,Z3109⟩⟩,⟨⟨(R u3 Z942 3),Z4929,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1559 96),Z5560,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),Z6568,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,Z7317,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3566,(R Z7471 u77 77),(R (R Z269 u2 2) u5 5)⟩,⟨Z1152,Z5120,Z1152,Z1152⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5800,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2759 u50 50),Z6842,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3826,(R (R Z7653 u35 35) u99 99),(R (R Z484 u2 2) u9 9)⟩,⟨Z1315,Z5235,Z1315,Z1315⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨(R (R Z2993 u114 114) u121 121),Z7028,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z720 u77 77),Z4785,(R (R Z7791 u35 35) u99 99),(R Z720 u77 77)⟩,⟨(R u96 Z1451 96),Z5389,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),(R Z6332 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,Z7226,Z3163,Z3163⟩⟩,⟨⟨Z1014,Z4985,Z1014,Z1014⟩,⟨(R u96 Z1601 96),Z5603,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2469 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z309,Z3637,Z7530,Z309⟩,⟨Z1187,Z5145,Z1187,Z1187⟩,⟨(R u101 Z1958 101),Z5835,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2797,Z6898,Z2797,Z2797⟩⟩,⟨⟨(R u3 Z521 3),Z3858,Z7684,(R u3 Z521 3)⟩,⟨Z1349,Z5262,Z1349,Z1349⟩,⟨Z2176,Z6120,Z2176,Z2176⟩,⟨Z3032,(R Z7081 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z767,Z4862,Z767,Z767⟩,⟨Z1488,Z5417,Z1488,Z1488⟩,⟨Z2348,(R (R Z6416 u35 35) u99 99),Z2348,Z2348⟩,⟨Z3207,Z7252,Z3207,Z3207⟩⟩,⟨⟨Z1038,Z5036,Z1038,Z1038⟩,⟨(R u32 Z1642 32),Z5687,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),Z6698,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,(R (R Z7369 u35 35) u99 99),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3493,(R Z7404 u77 77),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1105,Z5067,Z1105,Z1105⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5736,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u115 Z2661 115),Z6760,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z375,Z3713,Z7594,Z375⟩,⟨(R u32 Z1216 32),Z5174,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5872,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2846,(R (R Z6950 u35 35) u99 99),Z2846,Z2846⟩⟩,⟨⟨Z593,Z3880,Z7728,Z593⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨(R Z2214 u35 35),Z6208,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3088,(R Z7173 u77 77),Z3088,Z3088⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4911,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1531 32),Z5534,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2390 112),Z6516,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,(R Z7294 u77 77),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3528,(R Z7449 u77 77),Z187⟩,⟨Z1137,Z5097,Z1137,Z1137⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨Z2736,(R (R Z6809 u35 35) u99 99),Z2736,Z2736⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z3773,Z7632,(R u73 (R u65 Z441 65) 73)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5201,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6005,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R (R Z6992 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4751,(R (R Z7779 u35 35) u99 99),Z671⟩,⟨(R u32 Z1419 32),Z5357,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z6274,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3127 u57 57),(R Z7201 u77 77),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z967,Z4936,Z967,Z967⟩,⟨(R u32 Z1573 32),Z5573,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z6580 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R (R Z7323 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z288,Z3579,(R Z7488 u77 77),Z288⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨Z1936,Z5814,Z1936,Z1936⟩,⟨Z2780,(R (R Z6852 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u73 Z491 73),Z3830,(R (R Z7657 u35 35) u99 99),(R u73 Z491 73)⟩,⟨Z1329,Z5242,Z1329,Z1329⟩,⟨Z2146,Z6062,Z2146,Z2146⟩,⟨(R Z2998 u114 114),(R (R Z7044 u35 35) u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z735,Z4792,(R (R Z7795 u35 35) u99 99),Z735⟩,⟨(R u96 Z1458 96),Z5395,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2302,Z6352,Z2302,Z2302⟩,⟨Z3180,Z7231,Z3180,Z3180⟩⟩,⟨⟨Z1018,Z5001,Z1018,Z1018⟩,⟨(R u96 Z1605 96),Z5648,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z6648,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,Z7351,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z335,Z3654,(R (R Z7535 u35 35) u99 99),Z335⟩,⟨Z1191,Z5150,Z1191,Z1191⟩,⟨Z1963,Z5840,Z1963,Z1963⟩,⟨(R Z2808 u51 51),(R (R Z6908 u35 35) u99 99),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z531,Z3862,Z7690,Z531⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2180,Z6142,Z2180,Z2180⟩,⟨(R u115 Z3042 115),(R (R Z7098 u35 35) u99 99),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z772 u77 77),Z4876,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1501,Z5480,Z1501,Z1501⟩,⟨(R u48 Z2352 48),Z6440,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,(R (R Z7259 u35 35) u99 99),Z3222,Z3222⟩⟩,⟨⟨Z1042,Z5045,Z1042,Z1042⟩,⟨(R u96 Z1646 96),Z5697,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6710,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3445,Z7380,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3500,(R Z7419 u77 77),(R u3 Z147 3)⟩,⟨Z1121,Z5071,Z1121,Z1121⟩,⟨(R (R Z1759 u97 97) u114 114),Z5742,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2671,Z6774,Z2671,Z2671⟩⟩,⟨⟨Z380,Z3756,(R (R Z7600 u35 35) u99 99),Z380⟩,⟨(R u96 Z1229 96),Z5179,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5930,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,Z6967,Z2866,Z2866⟩⟩,⟨⟨Z611,Z3884,(R (R Z7737 u35 35) u99 99),Z611⟩,⟨Z1397,Z5305,Z1397,Z1397⟩,⟨(R Z2236 u99 99),Z6228,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3099,Z7183,Z3099,Z3099⟩⟩,⟨⟨Z920,Z4916,Z920,Z920⟩,⟨(R u32 Z1535 32),Z5540,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z6532,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7301 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3540,(R (R (R Z7455 u35 35) u77 77) u99 99),(R (R Z191 u66 66) u67 67)⟩,⟨Z1141,Z5105,Z1141,Z1141⟩,⟨(R Z1866 u99 99),Z5776,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2744,Z6815,Z2744,Z2744⟩⟩,⟨⟨(R (R u73 Z455 73) u77 77),Z3799,Z7639,(R (R u73 Z455 73) u77 77)⟩,⟨(R u73 Z1283 73),Z5211,(R u73 Z1283 73),(R u73 Z1283 73)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6018,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,(R (R Z7002 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨Z679,Z4758,(R (R Z7783 u35 35) u99 99),Z679⟩,⟨(R u32 Z1426 32),Z5366,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z6288,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,Z7217,Z3141,Z3141⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4944,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1577 32),Z5582,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R (R Z6584 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3340,Z7331,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3615,Z7496,(R (R Z295 u66 66) u69 69)⟩,⟨Z1173,Z5137,Z1173,Z1173⟩,⟨(R Z1948 u37 37),Z5819,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6863,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z498,Z3847,Z7670,Z498⟩,⟨Z1337,Z5252,Z1337,Z1337⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨Z3009,Z7055,Z3009,Z3009⟩⟩,⟨⟨Z739,Z4820,Z7824,Z739⟩,⟨Z1476,Z5402,Z1476,Z1476⟩,⟨(R u101 Z2326 101),(R (R Z6367 u35 35) u99 99),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3189,(R (R Z7239 u35 35) u99 99),Z3189,Z3189⟩⟩,⟨⟨Z1027,Z5014,Z1027,Z1027⟩,⟨Z1624,Z5653,Z1624,Z1624⟩,⟨(R u112 Z2478 112),Z6670,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3415,Z7358,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3672,Z7548,(R (R Z348 u67 67) u69 69)⟩,⟨Z1196,Z5155,Z1196,Z1196⟩,⟨Z1976,Z5849,Z1976,Z1976⟩,⟨(R u115 Z2819 115),Z6919,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R u73 Z541 73),Z3868,(R (R Z7700 u35 35) u99 99),(R u73 Z541 73)⟩,⟨Z1357,Z5271,Z1357,Z1357⟩,⟨Z2184,Z6156,Z2184,Z2184⟩,⟨(R Z3048 u121 121),(R (R Z7119 u35 35) u99 99),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z777,Z4887,Z777,Z777⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨(R u48 Z2362 48),Z6456,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R (R Z7263 u35 35) u99 99),Z3235,Z3235⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5055,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1650 96),Z5707,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R (R Z6722 u35 35) u99 99),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,⟨Z3452,Z7386,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z3512,(R Z7429 u77 77),(R u3 Z151 3)⟩,⟨Z1126,Z5078,Z1126,Z1126⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R Z2680 u114 114),(R Z6783 u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z386,Z3761,(R (R Z7604 u35 35) u99 99),Z386⟩,⟨(R u96 Z1238 96),Z5184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5956,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,Z6981,Z2878,Z2878⟩⟩,⟨⟨Z617,Z4734,Z7749,Z617⟩,⟨Z1403,Z5330,Z1403,Z1403⟩,⟨(R Z2240 u99 99),Z6244,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3104,(R Z7189 u77 77),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4923,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1549 96),Z5545,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),Z6552,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7305 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3559,(R (R (R Z7459 u35 35) u77 77) u99 99),Z262⟩,⟨Z1145,Z5112,Z1145,Z1145⟩,⟨Z1870,Z5785,Z1870,Z1870⟩,⟨Z2754,(R (R Z6830 u35 35) u99 99),Z2754,Z2754⟩⟩,⟨⟨Z475,Z3820,Z7647,Z475⟩,⟨Z1307,Z5229,Z1307,Z1307⟩,⟨(R u73 Z2116 73),Z6028,(R u73 Z2116 73),(R u73 Z2116 73)⟩,⟨Z2984,(R (R Z7006 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨Z695,Z4773,(R (R Z7787 u35 35) u99 99),Z695⟩,⟨(R u96 Z1440 96),Z5376,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6314 u35 35) u77 77) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3155 u117 117),Z7222,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z999,Z4960,Z999,Z999⟩,⟨(R u32 Z1581 32),Z5586,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R (R Z6592 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3372,Z7338,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z300,Z3619,(R (R Z7503 u35 35) u99 99),Z300⟩,⟨Z1180,Z5141,Z1180,Z1180⟩,⟨(R u101 Z1954 101),Z5827,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2790,Z6885,Z2790,Z2790⟩⟩,⟨⟨Z512,Z3854,Z7678,Z512⟩,⟨Z1342,Z5258,Z1342,Z1342⟩,⟨Z2168,Z6092,Z2168,Z2168⟩,⟨(R (R Z3023 u51 51) u57 57),Z7063,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z4848,Z7847,Z743⟩,⟨Z1483,Z5407,Z1483,Z1483⟩,⟨Z2333,Z6388,Z2333,Z2333⟩,⟨Z3193,Z7246,Z3193,Z3193⟩⟩,⟨⟨Z1031,Z5028,Z1031,Z1031⟩,⟨(R u32 Z1633 32),Z5666,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),Z6684,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,(R (R Z7365 u35 35) u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z353,Z3699,Z7571,Z353⟩,⟨Z1200,Z5163,Z1200,Z1200⟩,⟨(R u101 Z2007 101),Z5859,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2823,Z6928,Z2823,Z2823⟩⟩,⟨⟨(R u73 Z550 73),Z3872,(R (R Z7704 u35 35) u99 99),(R u73 Z550 73)⟩,⟨Z1362,Z5284,Z1362,Z1362⟩,⟨Z2188,Z6172,Z2188,Z2188⟩,⟨Z3073,(R (R Z7140 u35 35) u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4900,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1516 u77 77),Z5501,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2376 112),Z6476,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,Z7274,Z3250,Z3250⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5059,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u96 Z1654 96),Z5720,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,(R (R Z6739 u35 35) u99 99),Z2647,Z2647⟩,⟨Z3458,Z7390,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3488,Z7395,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R (R Z2652 u50 50) u51 51),Z6751,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z365,Z3707,Z7590,Z365⟩,⟨(R u32 Z1210 32),Z5170,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,Z5869,Z2030,Z2030⟩,⟨(R Z2837 u117 117),(R Z6935 u77 77),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z588,Z3877,Z7716,Z588⟩,⟨Z1376,Z5294,Z1376,Z1376⟩,⟨Z2202,Z6196,Z2202,Z2202⟩,⟨Z3080,Z7152,Z3080,Z3080⟩⟩,⟨⟨Z883,Z4905,Z883,Z883⟩,⟨(R u32 Z1522 32),Z5521,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R Z6500 u35 35) u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7288,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z184,Z3522,(R Z7439 u77 77),Z184⟩,⟨Z1131,Z5086,Z1131,Z1131⟩,⟨Z1856,Z5760,Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6796,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z405,Z3767,Z7623,Z405⟩,⟨(R u96 Z1247 96),Z5192,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R (R Z5994 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2890,Z6987,Z2890,Z2890⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4744,(R (R Z7776 u35 35) u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨Z1410,Z5337,Z1410,Z1410⟩,⟨(R u48 Z2248 48),(R (R Z6260 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,(R Z7195 u77 77),Z3114,Z3114⟩⟩,⟨⟨(R u3 Z944 3),Z4930,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1560 96),Z5562,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R (R Z6574 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3569,(R Z7479 u77 77),(R (R Z270 u2 2) u5 5)⟩,⟨Z1160,Z5122,Z1160,Z1160⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5801,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2774,(R (R Z6849 u35 35) u99 99),Z2774,Z2774⟩⟩,⟨⟨(R u73 Z486 73),Z3827,(R (R Z7654 u35 35) u99 99),(R u73 Z486 73)⟩,⟨Z1316,Z5236,Z1316,Z1316⟩,⟨Z2141,(R Z6044 u77 77),Z2141,Z2141⟩,⟨(R (R Z2994 u114 114) u121 121),Z7030,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4788,(R (R Z7792 u35 35) u99 99),(R Z721 u77 77)⟩,⟨(R u96 Z1452 96),Z5390,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z6340 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,Z7227,Z3175,Z3175⟩⟩,⟨⟨Z1015,Z4992,Z1015,Z1015⟩,⟨(R u96 Z1602 96),Z5615,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),Z6632,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,Z7348,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z310,Z3639,(R (R Z7532 u35 35) u99 99),Z310⟩,⟨Z1188,Z5146,Z1188,Z1188⟩,⟨(R u101 Z1959 101),Z5836,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2801,Z6899,Z2801,Z2801⟩⟩,⟨⟨Z522,Z3859,Z7686,Z522⟩,⟨Z1350,Z5263,Z1350,Z1350⟩,⟨Z2177,Z6128,Z2177,Z2177⟩,⟨(R u115 Z3033 115),(R (R Z7086 u35 35) u99 99),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z768,Z4863,Z768,Z768⟩,⟨Z1489,Z5453,Z1489,Z1489⟩,⟨(R u48 Z2349 48),Z6424,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,Z7254,Z3208,Z3208⟩⟩,⟨⟨Z1039,Z5038,Z1039,Z1039⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6700,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3436,Z7377,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z3495,(R Z7413 u77 77),(R (R u3 Z113 3) u35 35)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5737,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u115 Z2662 115),(R Z6764 u77 77),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z377,Z3715,Z7596,Z377⟩,⟨(R u32 Z1218 32),Z5176,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5879,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2847,Z6961,Z2847,Z2847⟩⟩,⟨⟨Z599,Z3881,(R (R Z7734 u35 35) u99 99),Z599⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2218,Z6212,Z2218,Z2218⟩,⟨Z3092,Z7175,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4913,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1532 32),Z5537,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z6520,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7295 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3531,(R Z7450 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨Z1138,Z5098,Z1138,Z1138⟩,⟨Z1860,Z5770,Z1860,Z1860⟩,⟨Z2737,Z6811,Z2737,Z2737⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z3774,Z7633,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5202,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨Z2958,Z6996,Z2958,Z2958⟩⟩,⟨⟨Z676,Z4752,(R (R Z7780 u35 35) u99 99),Z676⟩,⟨(R u32 Z1420 32),Z5361,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z6278,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3130 u57 57),Z7202,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u115 Z969 115),Z4938,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R (R Z6581 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,Z7327,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z289,Z3589,Z7491,Z289⟩,⟨Z1168,Z5132,Z1168,Z1168⟩,⟨Z1937,Z5815,Z1937,Z1937⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6853 u35 35) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u73 Z492 73),Z3831,(R (R Z7658 u35 35) u99 99),(R u73 Z492 73)⟩,⟨Z1330,Z5247,Z1330,Z1330⟩,⟨Z2155,Z6064,Z2155,Z2155⟩,⟨Z2999,Z7047,Z2999,Z2999⟩⟩,⟨⟨Z736,Z4793,(R (R Z7796 u35 35) u99 99),Z736⟩,⟨Z1463,Z5396,Z1463,Z1463⟩,⟨Z2308,Z6356,Z2308,Z2308⟩,⟨Z3181,Z7235,Z3181,Z3181⟩⟩,⟨⟨Z1021,Z5002,Z1021,Z1021⟩,⟨(R u96 Z1606 96),Z5649,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z6656,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,Z7352,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z336,Z3656,(R (R Z7536 u35 35) u99 99),Z336⟩,⟨Z1192,Z5151,Z1192,Z1192⟩,⟨Z1966,Z5841,Z1966,Z1966⟩,⟨(R Z2809 u51 51),Z6910,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u3 Z532 3),Z3863,Z7696,(R u3 Z532 3)⟩,⟨Z1354,Z5267,Z1354,Z1354⟩,⟨Z2181,Z6146,Z2181,Z2181⟩,⟨(R u115 Z3043 115),Z7100,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z773 u77 77),Z4877,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1503,Z5482,Z1503,Z1503⟩,⟨(R u48 Z2359 48),Z6444,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3228,(R (R Z7260 u35 35) u99 99),Z3228,Z3228⟩⟩,⟨⟨Z1044,Z5046,Z1044,Z1044⟩,⟨(R u96 Z1647 96),Z5702,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6712,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3446,Z7381,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3505,(R Z7421 u77 77),(R u3 Z148 3)⟩,⟨Z1122,Z5072,Z1122,Z1122⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5743,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2672,Z6775,Z2672,Z2672⟩⟩,⟨⟨Z382,Z3758,(R (R Z7601 u35 35) u99 99),Z382⟩,⟨(R u96 Z1232 96),Z5181,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5942,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2867,Z6971,Z2867,Z2867⟩⟩,⟨⟨Z612,Z3885,(R (R Z7738 u35 35) u99 99),Z612⟩,⟨Z1399,Z5306,Z1399,Z1399⟩,⟨(R Z2237 u99 99),Z6230,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3100,Z7184,Z3100,Z3100⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4917,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1546 96),Z5541,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),(R (R Z6534 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7302 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3553,(R (R (R Z7456 u35 35) u77 77) u99 99),(R Z192 u67 67)⟩,⟨Z1142,Z5107,Z1142,Z1142⟩,⟨(R Z1867 u99 99),Z5777,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2748,(R (R Z6820 u35 35) u99 99),Z2748,Z2748⟩⟩,⟨⟨Z459,Z3810,Z7642,Z459⟩,⟨(R u73 Z1286 73),Z5217,(R u73 Z1286 73),(R u73 Z1286 73)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6020,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7003 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4761,(R (R Z7784 u35 35) u99 99),Z680⟩,⟨(R u32 Z1430 32),Z5368,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),Z6290,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3147,(R (R Z7218 u35 35) u99 99),Z3147,Z3147⟩⟩,⟨⟨Z989,Z4946,Z989,Z989⟩,⟨(R u32 Z1578 32),Z5583,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R (R Z6586 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3341,Z7333,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3616,Z7497,(R (R Z296 u66 66) u69 69)⟩,⟨Z1175,Z5138,Z1175,Z1175⟩,⟨Z1950,Z5824,Z1950,Z1950⟩,⟨(R Z2786 u114 114),Z6866,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z501,Z3848,Z7672,Z501⟩,⟨Z1338,Z5253,Z1338,Z1338⟩,⟨Z2164,Z6084,Z2164,Z2164⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨Z740,Z4822,Z7826,Z740⟩,⟨Z1478,Z5404,Z1478,Z1478⟩,⟨Z2327,(R (R Z6368 u35 35) u99 99),Z2327,Z2327⟩,⟨Z3190,Z7242,Z3190,Z3190⟩⟩,⟨⟨Z1028,Z5015,Z1028,Z1028⟩,⟨(R u32 Z1628 32),Z5658,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),Z6672,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3417,Z7361,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3675,Z7563,(R (R Z349 u67 67) u69 69)⟩,⟨Z1197,Z5156,Z1197,Z1197⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R u115 Z2820 115),Z6920,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R u73 Z542 73),Z3869,(R (R Z7701 u35 35) u99 99),(R u73 Z542 73)⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨Z3052,(R (R Z7128 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4888,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1513 u77 77),Z5496,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u48 Z2363 48),(R (R Z6460 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R (R Z7264 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5056,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1651 96),Z5712,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,Z6732,Z2628,Z2628⟩,⟨Z3454,Z7387,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3514,(R Z7431 u77 77),Z158⟩,⟨Z1127,Z5080,Z1127,Z1127⟩,⟨Z1830,Z5749,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R (R Z6784 u35 35) u77 77) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3762,Z7613,Z392⟩,⟨(R u96 Z1241 96),Z5185,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5964,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2879,Z6982,Z2879,Z2879⟩⟩,⟨⟨Z621,Z4735,Z7759,Z621⟩,⟨Z1406,Z5331,Z1406,Z1406⟩,⟨(R Z2241 u99 99),Z6252,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3105,(R Z7190 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4924,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1556 96),Z5547,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),Z6556,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,(R Z7306 u77 77),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z263,Z3560,(R (R (R Z7460 u35 35) u77 77) u99 99),Z263⟩,⟨Z1146,Z5113,Z1146,Z1146⟩,⟨(R u101 Z1899 101),Z5787,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2755 u50 50),Z6832,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z478,Z3821,Z7648,Z478⟩,⟨Z1309,Z5230,Z1309,Z1309⟩,⟨(R u73 Z2122 73),Z6030,(R u73 Z2122 73),(R u73 Z2122 73)⟩,⟨Z2985,(R (R Z7007 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z697,Z4774,(R (R Z7788 u35 35) u99 99),Z697⟩,⟨(R u96 Z1444 96),Z5378,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6316 u35 35) u77 77) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7223,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1002,Z4969,Z1002,Z1002⟩,⟨(R u32 Z1582 32),Z5591,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2465 48),(R (R Z6594 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3620,(R (R Z7513 u35 35) u99 99),(R u3 Z305 3)⟩,⟨Z1184,Z5142,Z1184,Z1184⟩,⟨(R u101 Z1955 101),Z5832,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2791,(R (R Z6892 u35 35) u99 99),Z2791,Z2791⟩⟩,⟨⟨(R u3 Z517 3),Z3855,Z7679,(R u3 Z517 3)⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨Z2170,Z6098,Z2170,Z2170⟩,⟨(R (R Z3025 u51 51) u57 57),Z7064,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4854,Z7848,Z746⟩,⟨Z1484,Z5413,Z1484,Z1484⟩,⟨(R u101 Z2335 101),Z6408,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3194,Z7247,Z3194,Z3194⟩⟩,⟨⟨Z1035,Z5029,Z1035,Z1035⟩,⟨(R u32 Z1636 32),Z5671,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),Z6686,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3428,(R (R Z7366 u35 35) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z354,Z3701,Z7578,Z354⟩,⟨Z1201,Z5164,Z1201,Z1201⟩,⟨(R u101 Z2017 101),Z5861,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u115 Z2830 115),Z6930,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u73 Z551 73),Z3873,Z7712,(R u73 Z551 73)⟩,⟨Z1364,Z5286,Z1364,Z1364⟩,⟨Z2189,(R Z6176 u77 77),Z2189,Z2189⟩,⟨Z3074,(R (R Z7141 u35 35) u99 99),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4901,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1517 u77 77),Z5505,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u112 Z2377 112),Z6480,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3251,Z7278,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5060,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1655 96),Z5724,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,Z6744,Z2648,Z2648⟩,⟨Z3460,Z7391,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3489,Z7396,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1101,Z5065,Z1101,Z1101⟩,⟨Z1723,Z5733,Z1723,Z1723⟩,⟨(R u115 Z2659 115),(R (R Z6755 u35 35) u99 99),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z366,Z3708,Z7592,Z366⟩,⟨(R u32 Z1212 32),Z5172,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z5870,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R (R (R Z6937 u35 35) u77 77) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z590,Z3878,Z7723,Z590⟩,⟨Z1380,Z5297,Z1380,Z1380⟩,⟨Z2205,(R (R Z6198 u35 35) u99 99),Z2205,Z2205⟩,⟨Z3081,Z7157,Z3081,Z3081⟩⟩,⟨⟨Z894,Z4909,Z894,Z894⟩,⟨(R u32 Z1523 32),Z5526,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),Z6510,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,Z7289,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z185,Z3524,(R Z7443 u77 77),Z185⟩,⟨Z1133,Z5091,Z1133,Z1133⟩,⟨Z1857,Z5761,Z1857,Z1857⟩,⟨(R u49 Z2699 49),(R (R Z6797 u35 35) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z3769,Z7626,(R u73 (R u65 Z434 65) 73)⟩,⟨Z1254,Z5196,Z1254,Z1254⟩,⟨(R u112 Z2073 112),(R (R Z5996 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2891,Z6988,Z2891,Z2891⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4745,(R (R Z7777 u35 35) u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨Z1411,Z5338,Z1411,Z1411⟩,⟨(R u48 Z2249 48),Z6270,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7196 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R u3 Z953 3),Z4932,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1561 96),Z5563,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3572,(R Z7482 u77 77),(R (R Z272 u2 2) u5 5)⟩,⟨Z1161,Z5123,Z1161,Z1161⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5806,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2775,(R (R Z6850 u35 35) u99 99),Z2775,Z2775⟩⟩,⟨⟨(R u73 Z488 73),Z3828,(R (R Z7655 u35 35) u99 99),(R u73 Z488 73)⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨Z2144,Z6056,Z2144,Z2144⟩,⟨(R (R Z2996 u114 114) u121 121),Z7033,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z723,Z4789,(R (R Z7793 u35 35) u99 99),Z723⟩,⟨(R u96 Z1456 96),Z5391,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2292,(R Z6344 u77 77),Z2292,Z2292⟩,⟨Z3176,Z7228,Z3176,Z3176⟩⟩,⟨⟨Z1016,Z4994,Z1016,Z1016⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),Z6640,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7349,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z320,Z3641,(R (R Z7533 u35 35) u99 99),Z320⟩,⟨Z1189,Z5147,Z1189,Z1189⟩,⟨(R u101 Z1960 101),Z5837,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2802,Z6901,Z2802,Z2802⟩⟩,⟨⟨(R u3 Z529 3),Z3860,Z7687,(R u3 Z529 3)⟩,⟨Z1351,Z5264,Z1351,Z1351⟩,⟨Z2178,(R (R Z6134 u35 35) u99 99),Z2178,Z2178⟩,⟨(R u115 Z3034 115),Z7088,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z770,Z4864,Z770,Z770⟩,⟨Z1497,Z5458,Z1497,Z1497⟩,⟨(R u48 Z2350 48),Z6425,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3210,Z7256,Z3210,Z3210⟩⟩,⟨⟨Z1040,Z5040,Z1040,Z1040⟩,⟨(R u96 Z1644 96),Z5694,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6704,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3437,Z7378,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3496,(R (R (R Z7414 u35 35) u77 77) u99 99),Z141⟩,⟨Z1116,Z5069,Z1116,Z1116⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5738,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u115 Z2663 115),Z6766,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z378,Z3716,(R (R Z7598 u35 35) u99 99),Z378⟩,⟨(R u32 Z1219 32),Z5177,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5883,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2864,(R (R Z6962 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨Z600,Z3882,(R (R Z7735 u35 35) u99 99),Z600⟩,⟨Z1390,Z5303,Z1390,Z1390⟩,⟨Z2227,Z6216,Z2227,Z2227⟩,⟨Z3093,Z7176,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4914,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1533 32),Z5538,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),Z6524,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7298 u35 35) u77 77) u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3533,(R Z7452 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨Z1139,Z5100,Z1139,Z1139⟩,⟨Z1864,Z5772,Z1864,Z1864⟩,⟨Z2742,Z6813,Z2742,Z2742⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z3793,(R (R Z7634 u35 35) u99 99),(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5203,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6012,Z2084,Z2084⟩,⟨Z2959,Z6997,Z2959,Z2959⟩⟩,⟨⟨Z677,Z4754,(R (R Z7781 u35 35) u99 99),Z677⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),Z6282,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3131 u57 57),(R (R Z7206 u35 35) u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u115 Z971 115),Z4940,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u32 Z1575 32),Z5576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R (R Z6582 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z293,Z3613,(R (R Z7492 u35 35) u99 99),Z293⟩,⟨Z1169,Z5133,Z1169,Z1169⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6854 u35 35) u99 99),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u73 Z495 73),Z3832,(R (R Z7659 u35 35) u99 99),(R u73 Z495 73)⟩,⟨Z1333,Z5248,Z1333,Z1333⟩,⟨Z2156,(R (R Z6066 u35 35) u99 99),Z2156,Z2156⟩,⟨Z3005,Z7049,Z3005,Z3005⟩⟩,⟨⟨Z737,Z4797,Z7818,Z737⟩,⟨Z1466,Z5397,Z1466,Z1466⟩,⟨Z2314,Z6364,Z2314,Z2314⟩,⟨Z3182,Z7236,Z3182,Z3182⟩⟩,⟨⟨Z1023,Z5007,Z1023,Z1023⟩,⟨(R u96 Z1607 96),Z5651,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),Z6660,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R (R Z7353 u35 35) u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z346,Z3658,(R (R Z7537 u35 35) u99 99),Z346⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z1967,Z5842,Z1967,Z1967⟩,⟨(R Z2810 u51 51),Z6916,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z535 u9 9),Z3864,(R (R Z7698 u35 35) u99 99),(R Z535 u9 9)⟩,⟨Z1355,Z5269,Z1355,Z1355⟩,⟨Z2182,Z6148,Z2182,Z2182⟩,⟨Z3044,Z7101,Z3044,Z3044⟩⟩,⟨⟨(R Z774 u77 77),Z4883,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1505,Z5488,Z1505,Z1505⟩,⟨(R u48 Z2360 48),Z6448,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R (R Z7261 u35 35) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z1051,Z5052,Z1051,Z1051⟩,⟨(R u96 Z1648 96),Z5704,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6715,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3447,Z7382,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z3509,(R Z7424 u77 77),(R u3 Z149 3)⟩,⟨Z1124,Z5074,Z1124,Z1124⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5744,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2673,Z6778,Z2673,Z2673⟩⟩,⟨⟨Z383,Z3759,(R (R Z7602 u35 35) u99 99),Z383⟩,⟨(R u96 Z1235 96),Z5182,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5943,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2869,(R (R Z6973 u35 35) u99 99),Z2869,Z2869⟩⟩,⟨⟨Z614,Z3886,(R (R Z7739 u35 35) u99 99),Z614⟩,⟨Z1401,Z5309,Z1401,Z1401⟩,⟨Z2238,(R Z6236 u77 77),Z2238,Z2238⟩,⟨Z3101,Z7186,Z3101,Z3101⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4919,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1547 96),Z5543,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R Z6536 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7303 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3555,(R (R (R Z7457 u35 35) u77 77) u99 99),Z247⟩,⟨Z1143,Z5109,Z1143,Z1143⟩,⟨(R Z1868 u99 99),Z5783,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2749,Z6825,Z2749,Z2749⟩⟩,⟨⟨Z471,Z3813,(R (R Z7643 u35 35) u99 99),Z471⟩,⟨(R u73 Z1292 73),Z5224,(R u73 Z1292 73),(R u73 Z1292 73)⟩,⟨Z2110,Z6022,Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7004 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z690,Z4763,(R (R Z7785 u35 35) u99 99),Z690⟩,⟨(R u32 Z1431 32),Z5374,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z6304 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7220,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z992,Z4948,Z992,Z992⟩,⟨(R u32 Z1579 32),Z5584,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R (R Z6588 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3342,(R (R Z7334 u35 35) u99 99),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3617,Z7498,(R (R Z298 u66 66) u69 69)⟩,⟨Z1177,Z5139,Z1177,Z1177⟩,⟨(R u101 Z1951 101),Z5825,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2787,Z6867,Z2787,Z2787⟩⟩,⟨⟨Z504,Z3849,Z7673,Z504⟩,⟨Z1340,Z5256,Z1340,Z1340⟩,⟨Z2165,Z6088,Z2165,Z2165⟩,⟨(R (R Z3020 u51 51) u57 57),Z7057,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z4825,Z7829,Z741⟩,⟨Z1480,Z5405,Z1480,Z1480⟩,⟨(R u101 Z2329 101),Z6380,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3191,Z7243,Z3191,Z3191⟩⟩,⟨⟨Z1029,Z5017,Z1029,Z1029⟩,⟨(R u32 Z1629 32),Z5659,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2480 112),Z6676,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3418,(R (R Z7363 u35 35) u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3677,Z7568,(R Z351 u67 67)⟩,⟨Z1198,Z5158,Z1198,Z1198⟩,⟨Z1997,Z5857,Z1997,Z1997⟩,⟨Z2821,(R (R Z6923 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨Z544,Z3870,(R (R Z7702 u35 35) u99 99),Z544⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨Z2186,Z6164,Z2186,Z2186⟩,⟨Z3054,(R (R Z7138 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4892,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1514,Z5497,Z1514,Z1514⟩,⟨(R u48 Z2364 48),Z6468,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z7272,Z3248,Z3248⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5057,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1652 96),Z5713,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3455,Z7388,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3515,(R Z7432 u77 77),Z159⟩,⟨Z1128,Z5081,Z1128,Z1128⟩,⟨Z1834,Z5751,Z1834,Z1834⟩,⟨(R u49 Z2686 49),(R Z6787 u77 77),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z401,Z3763,Z7614,Z401⟩,⟨(R u96 Z1242 96),Z5186,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5977,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2882,(R (R Z6983 u35 35) u99 99),Z2882,Z2882⟩⟩,⟨⟨Z622,Z4737,Z7760,Z622⟩,⟨Z1407,Z5333,Z1407,Z1407⟩,⟨Z2242,(R (R Z6257 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3107,(R Z7191 u77 77),Z3107,Z3107⟩⟩,⟨⟨Z936,Z4926,Z936,Z936⟩,⟨(R u96 Z1557 96),Z5548,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),Z6560,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z267,Z3561,(R Z7469 u77 77),Z267⟩,⟨Z1147,Z5115,Z1147,Z1147⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5788,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R Z2756 u50 50),(R (R Z6839 u35 35) u99 99),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3823,Z7649,(R (R Z481 u2 2) u9 9)⟩,⟨Z1312,Z5231,Z1312,Z1312⟩,⟨(R (R Z2130 u97 97) u121 121),Z6032,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2988,(R (R Z7008 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R Z718 u77 77),Z4778,(R (R Z7789 u35 35) u99 99),(R Z718 u77 77)⟩,⟨(R u96 Z1446 96),Z5380,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z6324 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7224,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1005,Z4971,Z1005,Z1005⟩,⟨(R u96 Z1599 96),Z5592,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R (R Z6596 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3632,(R (R Z7522 u35 35) u99 99),(R u3 Z307 3)⟩,⟨Z1185,Z5143,Z1185,Z1185⟩,⟨(R u101 Z1956 101),Z5833,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2795,Z6894,Z2795,Z2795⟩⟩,⟨⟨Z518,Z3856,Z7681,Z518⟩,⟨Z1347,Z5260,Z1347,Z1347⟩,⟨Z2171,Z6104,Z2171,Z2171⟩,⟨(R u115 Z3030 115),Z7067,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z747,Z4860,Z747,Z747⟩,⟨Z1485,Z5414,Z1485,Z1485⟩,⟨(R u101 Z2338 101),Z6412,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3205,(R (R Z7248 u35 35) u99 99),Z3205,Z3205⟩⟩,⟨⟨Z1036,Z5030,Z1036,Z1036⟩,⟨(R u32 Z1638 32),Z5679,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2484 112),Z6692,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3432,(R (R Z7367 u35 35) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z357,Z3703,(R (R Z7579 u35 35) u99 99),Z357⟩,⟨(R u32 Z1203 32),Z5166,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2018 101),Z5862,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u115 Z2831 115),Z6931,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z563 u67 67),Z3874,Z7713,(R Z563 u67 67)⟩,⟨Z1373,Z5287,Z1373,Z1373⟩,⟨Z2192,Z6184,Z2192,Z2192⟩,⟨Z3075,(R (R Z7142 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4902,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1518 u77 77),Z5506,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u112 Z2378 112),Z6484,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,Z7282,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5061,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1656 96),Z5727,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6746,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3462,Z7392,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42246 ok42246)

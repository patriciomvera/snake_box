import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s32704 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371927859933582409756) (lf 909834883848290372) (lf 1138821)) (node (lf 3892740147) (lf 17247944724) (lf 3892740147) (lf 3892740147)) (node (lf 5436465169) (lf 945853783786012680) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 9002776802378071228438) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10035389090458612408332) (lf 8855355984270085161004) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 141298250989604) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 76968364294156) (lf 14967038163) (lf 14967038163)) (node (lf 3408153) (lf 1062942977795899418) (lf 3408153) (lf 3408153))) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 141300801011786) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 82471291109396) (lf 16980353243) (lf 16980353243)) (node (lf 3441021) (lf 882795694300626980) (lf 3441021) (lf 3441021))) (node (node (lf 1417261) (lf 2214756360) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 134148203380744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 138554573168844) (lf 945866977925742612) (lf 138554573168844) (lf 138554573168844)) (node (lf 9150539907251877609496) (lf 129749754937382) (lf 9150539907251877609496) (lf 9150539907251877609496)))) (node (node (node (lf 4899151881) (lf 7527109338470707314718) (lf 1098986069003452484) (lf 4899151881)) (node (lf 64324987412517) (lf 90170758299674) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 111057654333448) (lf 16174948497) (lf 16174948497)) (node (lf 2072701) (lf 7748542320551616135190) (lf 2072701) (lf 2072701))) (node (node (lf 46182978224149) (lf 9298077843139431333934) (lf 46182978224149) (lf 46182978224149)) (node (lf 34638576050203) (lf 115457378631718) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 738667312621846540) (lf 14564384969) (lf 14564384969)) (node (lf 3391789) (lf 107759522054170) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 9150566955237920948296) (lf 1319057) (lf 1319057)) (node (lf 401441) (lf 1157562557281550418) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 765702099425329172) (lf 14967070927) (lf 14967070927)) (node (lf 6862900443329807499280) (lf 1062939679395774500) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 130304007577771) (lf 115457378631688) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 90162369609736) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 1099008059235991572) (lf 62129856946225) (lf 62129856946225)) (node (lf 9371657643955939688476) (lf 9002893906963499352106) (lf 9371657643955939688476) (lf 9371657643955939688476)))) (node (node (node (lf 42334217805837) (lf 8855211866882985787432) (lf 115456640614482) (lf 42334217805837)) (node (lf 1098981675520925874) (lf 111059332055066) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972369429) (lf 129749754937352) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827243729007) (lf 9003074039953478221846) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1253401) (lf 8043618184630142189620) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 1157536166317735978) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 67626341195859) (lf 7453286323483111211020) (lf 67626341195859) (lf 67626341195859)) (node (lf 3457353) (lf 7919697946) (lf 3457353) (lf 3457353))) (node (node (lf 3154452519) (lf 9372026966613175435342) (lf 3154452519) (lf 3154452519)) (node (lf 2105505) (lf 141303619698804) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 6979633172) (lf 1826977) (lf 1826977)) (node (lf 8043699229632225706000) (lf 945853783786012710) (lf 8043699229632225706000) (lf 8043699229632225706000))) (node (node (lf 8707709974640019669132) (lf 1157522970164740108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 882795691481792520) (lf 114912724082885) (lf 114912724082885)) (node (lf 65978550091828) (lf 82470754271254) (lf 65978550091828) (lf 65978550091828)) (node (lf 9150368772665060474908) (lf 1098971775352242218) (lf 9150368772665060474908) (lf 9150368772665060474908)))) (node (node (node (lf 7527046286980775231620) (lf 9298140890235679752232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 17247944730) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 909804095509004300) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105593) (lf 93461307244570) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 9371846809433940754486) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 97863917256737) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051474) (lf 1098955282677825548) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3514795) (lf 90167872634916) (lf 3514795) (lf 3514795))) (node (node (lf 12349415588) (lf 9150666044325327929434) (lf 12349415588) (lf 12349415588)) (node (lf 116561924366468) (lf 76973196017672) (lf 116561924366468) (lf 116561924366468)) (node (lf 65978214719528) (lf 882803388063301652) (lf 65978214719528) (lf 65978214719528)) (node (lf 7895909108658213191704) (lf 111057654333478) (lf 7895909108658213191704) (lf 7895909108658213191704))) (node (node (lf 7583703081) (lf 8657354772) (lf 7583703081) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 7382286344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69277286588470) (lf 765694402843951126) (lf 69277286588470) (lf 69277286588470)) (node (lf 9297996768450533867548) (lf 8707773027779420438578) (lf 9297996768450533867548) (lf 9297996768450533867548))))) (node (node (node (node (lf 11074117765) (lf 9372080982320913285148) (lf 909834884787814468) (lf 11074117765)) (node (lf 102816485367955) (lf 82472029437974) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583965257) (lf 1098976173398310920) (lf 7583965257) (lf 7583965257)) (node (lf 69277555056730) (lf 7748434234160559046678) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 14026940557) (lf 9298122878036193493036) (lf 14026940557) (lf 14026940557)) (node (lf 12416622761) (lf 141298653020198) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 945832893064888332) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522841) (lf 909824986230177818) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613844549654) (lf 9298122885732774887482) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325111) (lf 111058593857569) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 93461307146260) (lf 14832803997) (lf 14832803997)) (node (lf 3359103) (lf 909817291662245924) (lf 3359103) (lf 3359103))) (node (node (lf 24741897609229) (lf 88520752545800) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 738672804676943880) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 111058593857556) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 9372080980121890029592) (lf 7919747110) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 40134926016521) (lf 9150422816960100646942) (lf 9002956974950468698186) (lf 40134926016521)) (node (lf 64324987297813) (lf 8657354778) (lf 64324987297813) (lf 64324987297813)) (node (lf 6040502355) (lf 111058593857544) (lf 6040502355) (lf 6040502355)) (node (lf 114852675792889672658419804) (lf 9002920917566147346454) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30238650343447) (lf 9371927869829187059758) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949019) (lf 17247830054) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 909804095509151756) (lf 16711885013) (lf 16711885013)) (node (lf 3359035) (lf 111057654333466) (lf 3359035) (lf 3359035))) (node (node (lf 2953117733) (lf 8043708269816829296716) (lf 2953117733) (lf 2953117733)) (node (lf 1564849) (lf 17247944808) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 945846087204503572) (lf 17114587351) (lf 17114587351)) (node (lf 9371702673355143708688) (lf 801734195516096550) (lf 9371702673355143708688) (lf 9371702673355143708688))) (node (node (lf 130303739125901) (lf 141303619682312) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 107756703137800) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279994892218925104) (lf 134148338384916) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 7895963154052764991516) (lf 909820590197129258) (lf 7895963154052764991516) (lf 7895963154052764991516)))) (node (node (node (lf 41784394874893) (lf 8855256902879259574312) (lf 9224471030620763357266) (lf 41784394874893)) (node (lf 1499191) (lf 141301337702426) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 134148204118024) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186097745982) (lf 90162503909402) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 84628054252200188107194376) (lf 9371927873127721943092) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126003273486450858) (lf 1157554858015686698) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 67626072694811) (lf 882782500161093644) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359055) (lf 7919747098) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 9371909876321398472788) (lf 1384489) (lf 1384489)) (node (lf 46184589230149) (lf 76967156219912) (lf 46184589230149) (lf 46184589230149)) (node (lf 1810593) (lf 7919157268) (lf 1810593) (lf 1810593)) (node (lf 9371900831738748370960) (lf 1098976173398310950) (lf 9371900831738748370960) (lf 9371900831738748370960))) (node (node (lf 61026049810471) (lf 1157540562351046668) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1062939679260966920) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 738672804811276310) (lf 139104664330421) (lf 139104664330421)) (node (lf 9371756723147742019612) (lf 1098971775486558250) (lf 9371756723147742019612) (lf 9371756723147742019612)))) (node (node (node (lf 11745353873) (lf 9372062974519473537064) (lf 11745353873) (lf 11745353873)) (node (lf 855785096552530070) (lf 90170758316068) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269854716114) (lf 1098955282677137420) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3482023) (lf 115454224154650) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069837) (lf 8043744286519220420662) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058221) (lf 141299190513714) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 82465117093908) (lf 6241869909) (lf 6241869909)) (node (lf 3457393) (lf 7748398213060121411620) (lf 3457393) (lf 3457393))) (node (node (lf 32438747504683) (lf 9372063002007264231514) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761487) (lf 82464848642056) (lf 1761487) (lf 1761487)) (node (lf 68727060930637) (lf 1062947375842476052) (lf 68727060930637) (lf 68727060930637)) (node (lf 8043492068447412797464) (lf 111058593857574) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 11879702673) (lf 141299189956628) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330891) (lf 801734195516096520) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528440393833) (lf 945838390623125526) (lf 66528440393833) (lf 66528440393833)) (node (lf 9298077833243826683932) (lf 9224281861844227407922) (lf 9298077833243826683932) (lf 9298077833243826683932))))) (node (node (node (node (lf 188425) (lf 6862963501421172195358) (lf 945863681269973060) (lf 188425)) (node (lf 100067639189650) (lf 945844442500841494) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027448521) (lf 945863679390810120) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140443) (lf 7453367393773962166294) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14161436819) (lf 9298276000423524368428) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 107760797122598) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1125976880844062732) (lf 8120901719) (lf 8120901719)) (node (lf 3473693) (lf 97863917256730) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 9298140900131284402234) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 1126010966175072330) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 115454224056340) (lf 6376087639) (lf 6376087639)) (node (lf 7895891089861657165840) (lf 9224281854147646013476) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 59926403964941) (lf 2550407176) (lf 59926403964941) (lf 59926403964941)) (node (lf 6040436811) (lf 882787994900283400) (lf 6040436811) (lf 6040436811)) (node (lf 69826438094895) (lf 115456103563284) (lf 69826438094895) (lf 69826438094895)) (node (lf 7379409283991684235292) (lf 7231925411090868355114) (lf 7379409283991684235292) (lf 7379409283991684235292)))) (node (node (node (lf 13624254603) (lf 8043735266125826129950) (lf 1126010965705162826) (lf 13624254603)) (node (lf 134702591025331) (lf 97859890585626) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953375891) (lf 115456103563272) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067245805) (lf 8707809041183276679190) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100615985488019) (lf 9298276001523035996206) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558541550600218) (lf 17247879206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 76973196230668) (lf 16711884953) (lf 16711884953)) (node (lf 3375425) (lf 115455700910106) (lf 3375425) (lf 3375425))) (node (node (lf 99517145063557) (lf 9298140910026889052236) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 1157559260491448428) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 1098968476816801812) (lf 17114587295) (lf 17114587295)) (node (lf 6862999522521609830416) (lf 93465468026918) (lf 6862999522521609830416) (lf 6862999522521609830416))) (node (node (lf 103915460010125) (lf 141296639623180) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 129749620047880) (lf 59928820162629) (lf 59928820162629)) (node (lf 1153054011597390000) (lf 82465922433046) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 6420241642551826022428) (lf 909820591136653354) (lf 6420241642551826022428) (lf 6420241642551826022428)))) (node (node (node (lf 95118293082253) (lf 9371783751342576058408) (lf 137447141720174) (lf 95118293082253)) (node (lf 65424767508503) (lf 141303082745882) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 137447141720072) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754602934462) (lf 909817289648668698) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 32437673631771) (lf 7527109351664846848054) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 1157562554597195818) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 9224281840953506480140) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359063) (lf 801730896981180452) (lf 3359063) (lf 3359063))) (node (node (lf 57727649128485) (lf 9298239993616737894484) (lf 57727649128485) (lf 57727649128485)) (node (lf 5637767237) (lf 76968364179464) (lf 5637767237) (lf 5637767237)) (node (lf 2105553) (lf 909820588183601172) (lf 2105553) (lf 2105553)) (node (lf 9372026932528314974224) (lf 945863679390810150) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 104465417232554) (lf 1157559254048997388) (lf 104465417232554) (lf 104465417232554)) (node (lf 130305886871693) (lf 1125990074983677960) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355885252788) (lf 7453223278585886048278) (lf 136355885252788) (lf 136355885252788)) (node (lf 8855256896282189807644) (lf 7748515314347014651954) (lf 8855256896282189807644) (lf 8855256896282189807644)))) (node (node (node (lf 13892968587) (lf 9371765739143089799212) (lf 13892968587) (lf 13892968587)) (node (lf 3825655861) (lf 882795691481792545) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 6567716507153875517452) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 134148203528218) (lf 3383707) (lf 3383707))) (node (node (lf 103364831715468) (lf 9150666024534118629430) (lf 103364831715468) (lf 103364831715468)) (node (lf 16980091053) (lf 945863682545041476) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 801723200399654932) (lf 6241820749) (lf 6241820749)) (node (lf 3424633) (lf 7453286336677250744356) (lf 3424633) (lf 3424633))) (node (node (lf 3892690987) (lf 9372081028500401651824) (lf 3892690987) (lf 3892690987)) (node (lf 44535120437257) (lf 93461307097096) (lf 44535120437257) (lf 44535120437257)) (node (lf 68177238007884) (lf 1125997771565187092) (lf 68177238007884) (lf 68177238007884)) (node (lf 9371729699350954491928) (lf 115456103563302) (lf 9371729699350954491928) (lf 9371729699350954491928))) (node (node (lf 16174686381) (lf 115454224113684) (lf 16174686381) (lf 16174686381)) (node (lf 1712335) (lf 93465468026888) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445950812216) (lf 1098960780235423766) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9371873816738053865500) (lf 9002956961756329164850) (lf 9371873816738053865500) (lf 9371873816738053865500))))) (node (node (node (node (lf 1677860873) (lf 8855220868584682405918) (lf 107759522349124) (lf 1677860873)) (node (lf 31339638579221) (lf 141297311399958) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 1098986069003108360) (lf 16174948557) (lf 16174948557)) (node (lf 139654890217658) (lf 882787997719232534) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 46732801155093) (lf 8855274920576303972398) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 111059332055078) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 7453223273088327909388) (lf 5973385241) (lf 5973385241)) (node (lf 3522847) (lf 909834881834975258) (lf 3522847) (lf 3522847))) (node (node (lf 270353) (lf 9372080998813587701818) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 141301337931858) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 134148203429908) (lf 6376054863) (lf 6376054863)) (node (lf 6862891436130552741904) (lf 9002956954059747770404) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 90671650296583557193433100) (lf 97867339808776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 981897982156300426) (lf 1062931982679457800) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 567515133149560878) (lf 7382827028) (lf 567515133149560878) (lf 567515133149560878)) (node (lf 8043492070646436053020) (lf 7748515309948968140842) (lf 8043492070646436053020) (lf 8043492070646436053020)))) (node (node (node (lf 1155085) (lf 9371927861033094037534) (lf 1126010965705277514) (lf 1155085)) (node (lf 134702591025317) (lf 107762944606234) (lf 134702591025317) (lf 134702591025317)) (node (lf 119860996235410) (lf 129749620686856) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445872513900345000124) (lf 9224317875248083648534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963857191877664914) (lf 8043600170231632674868) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015911276715) (lf 141304022384678) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398278171) (lf 7231889365801174908940) (lf 51133398278171) (lf 51133398278171)) (node (lf 3506497) (lf 115456640434202) (lf 3506497) (lf 3506497))) (node (node (lf 94569275629700) (lf 9372062994310682837068) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515681) (lf 141303619682414) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 97859890626580) (lf 1827037) (lf 1827037)) (node (lf 7822257235954015617040) (lf 93466407551014) (lf 7822257235954015617040) (lf 7822257235954015617040))) (node (node (lf 6936768500368374268044) (lf 76974471299084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 137447140966408) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 909809593067192342) (lf 66528305913909) (lf 66528305913909)) (node (lf 9371720694350722990108) (lf 945849387618811946) (lf 9371720694350722990108) (lf 9371720694350722990108)))) (node (node (node (lf 6346382602072256233604) (lf 7896161319033439420456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 141303619682330) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 76968364245004) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056889) (lf 90167335747610) (lf 1056889) (lf 1056889))) (node (node (lf 31887850700827) (lf 9371783759039157452854) (lf 31887850700827) (lf 31887850700827)) (node (lf 8389107765) (lf 945853789087875122) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 9002956940865608237068) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408225) (lf 90166933110820) (lf 3408225) (lf 3408225))) (node (node (lf 89464347826477860678565896) (lf 9150566962934502342742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 117111747289221) (lf 909804095508938760) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 93465870680084) (lf 66528037642281) (lf 66528037642281)) (node (lf 5829873772398985314328) (lf 1098986069003108390) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 3288703017) (lf 10804740116) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 111055640772616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69827109511223) (lf 738672809643114518) (lf 69827109511223) (lf 69827109511223)) (node (lf 7822257242551085383708) (lf 9002893911361545863218) (lf 7822257242551085383708) (lf 7822257242551085383708)))) (node (node (node (lf 113261375897744) (lf 9297996777246626889772) (lf 113261375897744) (lf 113261375897744)) (node (lf 8120639541) (lf 1157554857613033508) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 8707538819708075819020) (lf 65427317907479) (lf 65427317907479)) (node (lf 3457297) (lf 882798990016725018) (lf 3457297) (lf 3457297))) (node (node (lf 990895282853224588) (lf 8043699252721969889338) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 1157559257807093828) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 82470351585300) (lf 6241755165) (lf 6241755165)) (node (lf 3539321) (lf 7453367401470543560740) (lf 3539321) (lf 3539321))) (node (node (lf 102266259734699) (lf 76968028635144) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729796874249) (lf 115454224007176) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091597) (lf 1062957271447273492) (lf 139104396091597) (lf 139104396091597)) (node (lf 7896107267041817853976) (lf 129749620686886) (lf 7896107267041817853976) (lf 7896107267041817853976))) (node (node (lf 1466419) (lf 17247879188) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 93466407550984) (lf 1827023) (lf 1827023)) (node (lf 140754200461496) (lf 7453250300183650320406) (lf 140754200461496) (lf 140754200461496)) (node (lf 9371909845535072895004) (lf 1062947375977168946) (lf 9371909845535072895004) (lf 9371909845535072895004)))))) (node (node (node (node (node (lf 1204357) (lf 9372026939125384740892) (lf 8707773037675025088580) (lf 1204357)) (node (lf 3892756531) (lf 141297310711830) (lf 3892756531) (lf 3892756531)) (node (lf 5436448841) (lf 97863514603528) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 765694407944257558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10035389090458612408328) (lf 9371864818334892130348) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 1125990077601628196) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 765688905285713932) (lf 122609976631447) (lf 122609976631447)) (node (lf 3424537) (lf 1098971775351734298) (lf 3424537) (lf 3424537))) (node (node (lf 52231030431767) (lf 9371873833230728282170) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228243487) (lf 1157554860163170378) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1125982378402168852) (lf 14832853149) (lf 14832853149)) (node (lf 3473789) (lf 9002893903664964468772) (lf 3473789) (lf 3473789))) (node (node (lf 26941055131685) (lf 10804690952) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 7919009800) (lf 14027399365) (lf 14027399365)) (node (lf 138554573168812) (lf 111057654333460) (lf 138554573168812) (lf 138554573168812)) (node (lf 9298122867041077215256) (lf 1099008059235991590) (lf 9298122867041077215256) (lf 9298122867041077215256)))) (node (node (node (lf 4899282953) (lf 7600896314765679738910) (lf 9224471022924181962820) (lf 4899282953)) (node (lf 64324987412501) (lf 141298250317850) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 1062960569982205960) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 909809595080851478) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46182978256917) (lf 7896161322331974303790) (lf 46182978256917) (lf 46182978256917)) (node (lf 67624193450027) (lf 141301337702438) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885015) (lf 765688905285812236) (lf 16711885015) (lf 16711885015)) (node (lf 3457325) (lf 1098986069003108378) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 9372026963314640552008) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 141303082745960) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 801730896981164052) (lf 17114587355) (lf 17114587355)) (node (lf 8043492064049366286352) (lf 1062939679932645412) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 103915460059301) (lf 141301337702408) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 2550349832) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 129750291808276) (lf 62129722695761) (lf 62129722695761)) (node (lf 6346436651858344083484) (lf 882798993372381226) (lf 6346436651858344083484) (lf 6346436651858344083484)))) (node (node (node (lf 24191134990349) (lf 9371729708147047514152) (lf 9003074072938827055186) (lf 24191134990349)) (node (lf 1098979476296319140) (lf 141300800765978) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51132995625029) (lf 1099008059235991560) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227999) (lf 9224434968838395494422) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 13745439023113) (lf 9371864822732938641460) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 945849391041364010) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 7748434228663000907788) (lf 52232909905947) (lf 52232909905947)) (node (lf 3539273) (lf 129749754937370) (lf 3539273) (lf 3539273))) (node (node (lf 3691323431) (lf 9298276019115222040654) (lf 3691323431) (lf 3691323431)) (node (lf 9445588753034933305504) (lf 1157562559563251828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 129749620146196) (lf 1810649) (lf 1810649)) (node (lf 9298077826646756917264) (lf 97863514603558) (lf 9298077826646756917264) (lf 9298077826646756917264))) (node (node (lf 8707709976289488437388) (lf 1157532865769537548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 909817289648668680) (lf 130306155323595) (lf 130306155323595)) (node (lf 68177573347380) (lf 1098960780235325462) (lf 68177573347380) (lf 68177573347380)) (node (lf 9371729701549977747484) (lf 93466408058922) (lf 9371729701549977747484) (lf 9371729701549977747484)))) (node (node (node (lf 7527046286980976582788) (lf 9371927866530652176424) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015642841239) (lf 137449758998554) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206597) (lf 945832893064839180) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105585) (lf 97859890626586) (lf 2105585) (lf 2105585))) (node (node (lf 15944730714125) (lf 9371864823832450269238) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 97865192816690) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967399051466) (lf 76973733642252) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3539297) (lf 1125990074983694372) (lf 3539297) (lf 3539297))) (node (node (lf 12349472937) (lf 9298239996915272777818) (lf 12349472937) (lf 12349472937)) (node (lf 14430101705) (lf 1098955282677071880) (lf 14430101705) (lf 14430101705)) (node (lf 61579698176040) (lf 909824986230177812) (lf 61579698176040) (lf 61579698176040)) (node (lf 8043483061248158040088) (lf 1062960569982205990) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 7583703057) (lf 17247289364) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 134148203528200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 65978684325942) (lf 801723200399786006) (lf 65978684325942) (lf 65978684325942)) (node (lf 9371783744745506291740) (lf 909824988646293554) (lf 9371783744745506291740) (lf 9371783744745506291740))))) (node (node (node (node (lf 13221601413) (lf 6346436652957855711262) (lf 9224281871739832057924) (lf 13221601413)) (node (lf 102816619585683) (lf 141297310810134) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 97864454127624) (lf 5436416017) (lf 5436416017)) (node (lf 69277555056698) (lf 801723204023762966) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 936845490254913676) (lf 9298140892434703007788) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416622745) (lf 141299189956646) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 76972793479180) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 945853783786012698) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 9371909862027747311674) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 111059332415562) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 97859890528276) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8707773020082839044132) (lf 3383707) (lf 3383707))) (node (node (lf 59926403964965) (lf 141297310679048) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 82465922400264) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 1126010965704917012) (lf 69826572574799) (lf 69826572574799)) (node (lf 6346391615862070296604) (lf 134148338384934) (lf 6346391615862070296604) (lf 6346391615862070296604)))) (node (node (node (lf 40134926082057) (lf 9297996769550045495326) (lf 9224317903835385970762) (lf 40134926082057)) (node (lf 93091568025198314593337380) (lf 17247289370) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953392339) (lf 1126010965704917000) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 909809596020375574) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 9150666020136072118318) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924883483) (lf 129749620146209) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 945832893064986636) (lf 14564368537) (lf 14564368537)) (node (lf 3391803) (lf 111058056986650) (lf 3391803) (lf 3391803))) (node (node (lf 3489988645) (lf 8855365009061525962828) (lf 3489988645) (lf 3489988645)) (node (lf 1564833) (lf 137449758998632) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 90166933094420) (lf 14967038111) (lf 14967038111)) (node (lf 7822194185559232315408) (lf 882798990016725030) (lf 7822194185559232315408) (lf 7822194185559232315408))) (node (node (lf 97318390243469) (lf 17247944712) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 111055640674312) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663525072) (lf 1126034055449444372) (lf 140753663525072) (lf 140753663525072)) (node (lf 8043537106642709839900) (lf 8707773023381373927466) (lf 8043537106642709839900) (lf 8043537106642709839900)))) (node (node (node (lf 112711552835723) (lf 9150404808059149271080) (lf 129749754937448) (lf 112711552835723)) (node (lf 31339772796967) (lf 10805379098) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 137447141654536) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754603163870) (lf 765702099425329178) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 972878685320454294) (lf 9372026952319524274228) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004372998078634) (lf 141298653577258) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 67626072629275) (lf 9002893890470824935436) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457359) (lf 137447141654554) (lf 3457359) (lf 3457359))) (node (node (lf 22542605918217) (lf 8855419056655101018196) (lf 22542605918217) (lf 22542605918217)) (node (lf 46184589230149) (lf 675616911396012040) (lf 46184589230149) (lf 46184589230149)) (node (lf 1777873) (lf 137447141064724) (lf 1777873) (lf 1777873)) (node (lf 9298122862643030704144) (lf 97864454127654) (lf 9298122862643030704144) (lf 9298122862643030704144))) (node (node (lf 61027123585067) (lf 141296640262156) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713566560397) (lf 90167335747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 138555110105300) (lf 6272631657866327261206) (lf 138555110105300) (lf 138555110105300)) (node (lf 6863008536317934354460) (lf 9224471008630530801706) (lf 6863008536317934354460) (lf 6863008536317934354460)))) (node (node (node (lf 13892968593) (lf 9372080988917983051816) (lf 13892968593) (lf 13892968593)) (node (lf 101167352135830) (lf 90168610832420) (lf 101167352135830) (lf 101167352135830)) (node (lf 1098997070630109380) (lf 1125976880844013580) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3514795) (lf 6979633178) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280084) (lf 8855419040162426601526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 1157562555134066738) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 738672804676943892) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8707628904894762926116) (lf 3482023) (lf 3482023))) (node (node (lf 31888924573739) (lf 9372081016405773746266) (lf 31888924573739) (lf 31888924573739)) (node (lf 14362984648) (lf 1744994312) (lf 14362984648) (lf 14362984648)) (node (lf 68727060930605) (lf 97863917256724) (lf 68727060930605) (lf 68727060930605)) (node (lf 7895963151853741735960) (lf 1126010965704917030) (lf 7895963151853741735960) (lf 7895963151853741735960))) (node (node (lf 16174686383) (lf 141300398063636) (lf 16174686383) (lf 16174686383)) (node (lf 1504253957957607498) (lf 882798990016725000) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 66528440393785) (lf 82470351716374) (lf 66528440393785) (lf 66528440393785)) (node (lf 9371864809538799108124) (lf 945853785262669874) (lf 9371864809538799108124) (lf 9371864809538799108124))))) (node (node (node (node (lf 319497) (lf 7527046288075924013086) (lf 9002956971651933814852) (lf 319497)) (node (lf 102266662445202) (lf 141297311350806) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948559) (lf 107759119400968) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 7748515298953851863062) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 115460667523219) (lf 9372080991117006307372) (lf 115460667523219) (lf 115460667523219)) (node (lf 16711622809) (lf 141300398063654) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 738667307253137420) (lf 5973401625) (lf 5973401625)) (node (lf 3490077) (lf 1098976173398310938) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 9371927876426256826426) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 1157562556744679498) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 6979534868) (lf 6376087631) (lf 6376087631)) (node (lf 8043465042451602014224) (lf 945846088681275428) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 59926672416781) (lf 10804838408) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410416455883) (lf 909809593067159560) (lf 120410416455883) (lf 120410416455883)) (node (lf 69276749652046) (lf 115456640434196) (lf 69276749652046) (lf 69276749652046)) (node (lf 7526983236581629083676) (lf 7453286339975785627690) (lf 7526983236581629083676) (lf 7526983236581629083676)))) (node (node (node (lf 1400971) (lf 8855419026968287068190) (lf 1062960570653573194) (lf 1400971)) (node (lf 103915996995749) (lf 97867339808794) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 1098993765584617480) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180253) (lf 945838392502534166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 118208171532435) (lf 9372062977818008420398) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178115550791936065562) (lf 141303619682342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1098955282677284876) (lf 1794139) (lf 1794139)) (node (lf 3408193) (lf 1062964968028782618) (lf 3408193) (lf 3408193))) (node (node (lf 99517413499013) (lf 9371927886321861476428) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548449) (lf 141303082827884) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 90167872618516) (lf 778333) (lf 778333)) (node (lf 8043591143241168617488) (lf 1062942977795899430) (lf 8043591143241168617488) (lf 8043591143241168617488))) (node (node (lf 130304812884133) (lf 738667307118895116) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 7382188040) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 765694402843852822) (lf 2007157) (lf 2007157)) (node (lf 6862963500321660567580) (lf 9224281857446180896810) (lf 6862963500321660567580) (lf 6862963500321660567580)))) (node (node (node (lf 112711552868493) (lf 9371846801737359360040) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 10805428250) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 675616911396077580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105473) (lf 945846087204503578) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 7822257256844736544822) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 1157532868319674418) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 945832894541742092) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424599) (lf 882795691481808932) (lf 3424599) (lf 3424599))) (node (node (lf 57727112224777) (lf 9372026969911710318676) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 765688905285599240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 945849385739436052) (lf 1712289) (lf 1712289)) (node (lf 9298275985030361579536) (lf 107759119400998) (lf 9298275985030361579536) (lf 9298275985030361579536))) (node (node (lf 1450033) (lf 141296640376844) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 93461307244552) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554908508340) (lf 7748371183765775745046) (lf 138554908508340) (lf 138554908508340)) (node (lf 9371765730346996776988) (lf 882803390479368242) (lf 9371765730346996776988) (lf 9371765730346996776988)))) (node (node (node (lf 95668115996810) (lf 7527109346167288709164) (lf 95668115996810) (lf 95668115996810)) (node (lf 8120639543) (lf 882795695575695396) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 7453160222693544607756) (lf 65426915254355) (lf 65426915254355)) (node (lf 3424519) (lf 7919157274) (lf 3424519) (lf 3424519))) (node (node (lf 120957017759884) (lf 9372026953419035902006) (lf 120957017759884) (lf 120957017759884)) (node (lf 16980091037) (lf 141300398358596) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 882787994900283412) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 7748434241857140441124) (lf 3449251) (lf 3449251))) (node (node (lf 102816082665643) (lf 9372081032898448162936) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 97859890479112) (lf 57730333745221) (lf 57730333745221)) (node (lf 68177238007852) (lf 909834881834975252) (lf 68177238007852) (lf 68177238007852)) (node (lf 9371765728147973521432) (lf 1098993765584617510) (lf 9371765728147973521432) (lf 9371765728147973521432))) (node (node (lf 11879653521) (lf 141301337702420) (lf 11879653521) (lf 11879653521)) (node (lf 14966972619) (lf 1062942977795899400) (lf 14966972619) (lf 14966972619)) (node (lf 113643749955258445145505848) (lf 82471291240470) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 7896161312436369653788) (lf 945853786202193970) (lf 7896161312436369653788) (lf 7896161312436369653788))))) (node (node (node (node (lf 2751602697) (lf 8043591150937750011934) (lf 1098986069003403332) (lf 2751602697)) (node (lf 33538661834773) (lf 88520753332246) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432081) (lf 107760058925064) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663316666) (lf 9002893895968383074326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 46732801187861) (lf 9297996778346138517550) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232299) (lf 141300800765990) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 738667311682322444) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 945863679390810138) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 9371864833728054919240) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 1157559258746617938) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 7919058964) (lf 6375989279) (lf 6375989279)) (node (lf 7822122127965194256400) (lf 945846089620799524) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 90673421238059478307651596) (lf 111059332055048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113263389532298) (lf 82470754238472) (lf 113263389532298) (lf 113263389532298)) (node (lf 69276682272814) (lf 134148204068884) (lf 69276682272814) (lf 69276682272814)) (node (lf 8855148809891132719132) (lf 882798992432857130) (lf 8855148809891132719132) (lf 8855148809891132719132)))) (node (node (node (lf 24740957921293) (lf 9372026940224896368670) (lf 1062964968028962898) (lf 24740957921293)) (node (lf 134702859460773) (lf 141300398063642) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130453138) (lf 7382827016) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445872513899808129212) (lf 82470754910230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386017198226) (lf 8855256909476329340980) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001528610995) (lf 1157522972178006058) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978123) (lf 7748398199865981878284) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522881) (lf 129749620686874) (lf 3522881) (lf 3522881))) (node (node (lf 98967322140804) (lf 9372081008709192351820) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 17247944814) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 107756703236116) (lf 1827033) (lf 1827033)) (node (lf 8043618164838932889616) (lf 1125993373518610470) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 8707709976289488486564) (lf 141296639721484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 90162503909384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 945838390623027222) (lf 68727329169461) (lf 68727329169461)) (node (lf 6641611578635998052380) (lf 9002956957358282653738) (lf 6641611578635998052380) (lf 6641611578635998052380)))) (node (node (node (lf 7526974222789667537028) (lf 9298122875837170237480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 7919116314) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330785989) (lf 765688905285664780) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056881) (lf 1098968476816801818) (lf 1056881) (lf 1056881))) (node (node (lf 49480036745243) (lf 8043681236124437119030) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094009373) (lf 1157540564901183538) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 9224317869750525509644) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440993) (lf 1062939679260983332) (lf 3440993) (lf 3440993))) (node (node (lf 101166882300068) (lf 9298140915524447191126) (lf 101166882300068) (lf 101166882300068)) (node (lf 116561924391109) (lf 945832893064773640) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 1098971775351734292) (lf 62129453998121) (lf 62129453998121)) (node (lf 6198808653873847435288) (lf 107760058925094) (lf 6198808653873847435288) (lf 6198808653873847435288))) (node (node (lf 3288702993) (lf 17247191060) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 115454224154632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528440148023) (lf 9002749780780306956310) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043618171436002656284) (lf 9224254840246463135794) (lf 8043618171436002656284) (lf 8043618171436002656284)))) (node (node (node (lf 113261375897738) (lf 9371783753541599313964) (lf 113261375897738) (lf 113261375897738)) (node (lf 3825541145) (lf 90168611422244) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822102) (lf 9002686724887965515788) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3490065) (lf 909820588183601178) (lf 3490065) (lf 3490065))) (node (node (lf 1302559) (lf 8855355991966666555450) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 141300398473284) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1062931982679457812) (lf 8389369885) (lf 8389369885)) (node (lf 3375485) (lf 7748515306650433257508) (lf 3375485) (lf 3375485))) (node (node (lf 95669055742090) (lf 88520081375240) (lf 95669055742090) (lf 95669055742090)) (node (lf 57730333745161) (lf 6979485704) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091565) (lf 107759522054164) (lf 139104396091565) (lf 139104396091565)) (node (lf 9150503878454858579992) (lf 134148204068902) (lf 9150503878454858579992) (lf 9150503878454858579992))) (node (node (lf 32439284441139) (lf 141303619682324) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 1125993373518610440) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180837560) (lf 7748398205363540017174) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 8855419025868775440412) (lf 1098976173398802482) (lf 8855419025868775440412) (lf 8855419025868775440412)))))) (node (node (node (node (node (lf 1204363) (lf 9298275991627431346204) (lf 909834884250943556) (lf 1204363)) (node (lf 102816619602099) (lf 82465922490390) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 1062947375842476040) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 7231925400095752077334) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849055752) (lf 7896161321232462676012) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 1157562554194542628) (lf 12416639129) (lf 12416639129)) (node (lf 14430134423) (lf 801717702841548812) (lf 14430134423) (lf 14430134423)) (node (lf 3473689) (lf 93466407551002) (lf 3473689) (lf 3473689))) (node (node (lf 86441664369572614550798358) (lf 8043735281518988918842) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 141300801060938) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 90162369609748) (lf 14832804045) (lf 14832804045)) (node (lf 3506557) (lf 882795694837497892) (lf 3506557) (lf 3506557))) (node (node (lf 59926672416811) (lf 8657207304) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270277) (lf 137447140917256) (lf 14564270277) (lf 14564270277)) (node (lf 131957301805228) (lf 1062960569982205972) (lf 131957301805228) (lf 131957301805228)) (node (lf 8855419023669752184856) (lf 1126029657402867750) (lf 8855419023669752184856) (lf 8855419023669752184856)))) (node (node (node (lf 22541666230281) (lf 8043618172535514284062) (lf 8707809069770579001418) (lf 22541666230281)) (node (lf 31339638464533) (lf 2550407194) (lf 31339638464533) (lf 31339638464533)) (node (lf 5772050515) (lf 111058056986632) (lf 5772050515) (lf 5772050515)) (node (lf 68727329366109) (lf 8707773012386257649686) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 8855401021365870575662) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 6979633185) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 801717702841647116) (lf 14564384921) (lf 14564384921)) (node (lf 3506477) (lf 1126007667169984538) (lf 3506477) (lf 3506477))) (node (node (lf 29140078370853) (lf 9372062992111659581512) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 17247879272) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 882795691481792532) (lf 14967070879) (lf 14967070879)) (node (lf 6346436645261274316816) (lf 1098968476817408036) (lf 6346436645261274316816) (lf 6346436645261274316816))) (node (node (lf 95119232770189) (lf 17247830024) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 93461307146248) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722695729) (lf 1126029657402867732) (lf 62129722695729) (lf 62129722695729)) (node (lf 7600815248872875294748) (lf 9224254835848416624682) (lf 7600815248872875294748) (lf 7600815248872875294748)))) (node (node (node (lf 41783321034765) (lf 7379517376979811090472) (lf 1062964968700084306) (lf 41783321034765)) (node (lf 1098981675319574692) (lf 115454224113690) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51132995624981) (lf 129750291808264) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975227967) (lf 1098960780236013590) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 84628054252200188107210772) (lf 8855419039062914973748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261234) (lf 1157540564364312618) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694859) (lf 8707664920497642422284) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391821) (lf 129750291808282) (lf 3391821) (lf 3391821))) (node (node (lf 3691372583) (lf 9372081009808703979598) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 137447141720097) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 7382286356) (lf 1810641) (lf 1810641)) (node (lf 9371864802941729341456) (lf 1062947375842476070) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 1433647) (lf 909815644810723340) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 945846087204503560) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028021) (lf 82471291142166) (lf 139104933028021) (lf 139104933028021)) (node (lf 6862999529118679597084) (lf 9003074050948594499626) (lf 6862999529118679597084) (lf 6862999529118679597084)))) (node (node (node (lf 11745239179) (lf 9298239969427482083368) (lf 11745239179) (lf 11745239179)) (node (lf 855785096552530070) (lf 141304022384666) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9003002018649834406084) (lf 76972793430028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 107756703236122) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 8043708257722201391158) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 141299190448178) (lf 12685107357) (lf 12685107357)) (node (lf 1126020867820241098) (lf 1098955282677874700) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408241) (lf 7231889378995314442276) (lf 3408241) (lf 3408241))) (node (node (lf 101166882300068) (lf 9372026973210245202010) (lf 101166882300068) (lf 101166882300068)) (node (lf 1695945) (lf 76973732888584) (lf 1695945) (lf 1695945)) (node (lf 65977744687144) (lf 945853783786012692) (lf 65977744687144) (lf 65977744687144)) (node (lf 9371648634557661675544) (lf 111058056986662) (lf 9371648634557661675544) (lf 9371648634557661675544))) (node (node (lf 11879702701) (lf 141298653020180) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 7919157256) (lf 1695823) (lf 1695823)) (node (lf 69277219209270) (lf 882787994900414486) (lf 69277219209270) (lf 69277219209270)) (node (lf 8043699236229295472668) (lf 9002920932959310135346) (lf 8043699236229295472668) (lf 8043699236229295472668))))) (node (node (node (node (lf 13221798021) (lf 8043537107742221467678) (lf 945863680867319876) (lf 13221798021)) (node (lf 837769598330101906) (lf 1157522970835828758) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965201) (lf 1125997771565187080) (lf 7583965201) (lf 7583965201)) (node (lf 68177976049722) (lf 801723204426416150) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 12013723795) (lf 9371927868729675431980) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 107756703236129) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 1062926485121351692) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 97863514603546) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 8855419042361449857082) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 141300801126474) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 107756703137812) (lf 14832738461) (lf 14832738461)) (node (lf 3539327) (lf 9002920925262728740900) (lf 3539327) (lf 3539327))) (node (node (lf 33538124898317) (lf 10804740104) (lf 33538124898317) (lf 33538124898317)) (node (lf 5235114059) (lf 765694402843820040) (lf 5235114059) (lf 5235114059)) (node (lf 69826572574767) (lf 115455700910100) (lf 69826572574767) (lf 69826572574767)) (node (lf 6715326497336932417564) (lf 1126034055449444390) (lf 6715326497336932417564) (lf 6715326497336932417564)))) (node (node (node (lf 1155211) (lf 9371783745845017919518) (lf 111058057232458) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 93469293232154) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211795902611) (lf 115455700910088) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672121417788) (lf 9224281846451064619030) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447000599) (lf 9298239972726016966702) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 129751030005798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 76972793577484) (lf 16711885001) (lf 16711885001)) (node (lf 3506491) (lf 1098989367538040858) (lf 3506491) (lf 3506491))) (node (node (lf 3490021413) (lf 9298086866831360507980) (lf 3490021413) (lf 3490021413)) (node (lf 2105535) (lf 141304022384744) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 1062939679260966932) (lf 17114587343) (lf 17114587343)) (node (lf 9371720687753653223440) (lf 909820588183601190) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 130304007577765) (lf 141296639574028) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625469003) (lf 115454224056328) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663525040) (lf 137447141720084) (lf 140753663525040) (lf 140753663525040)) (node (lf 9150341751067296202780) (lf 909820590599782442) (lf 9150341751067296202780) (lf 9150341751067296202780)))) (node (node (node (lf 95117487743109) (lf 9371765736944066543656) (lf 134148204118120) (lf 95117487743109)) (node (lf 65424767508531) (lf 17247830042) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972254741) (lf 134148338384904) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754603163838) (lf 801730896981164058) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 972878685320454294) (lf 9372080995515052818484) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 1157559256062263338) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 7748542315054057996300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391829) (lf 137447141720090) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241189) (lf 9150566961834990714964) (lf 57727112241189) (lf 57727112241189)) (node (lf 5100863557) (lf 76967558873096) (lf 5100863557) (lf 5100863557)) (node (lf 2105561) (lf 801734195516096532) (lf 2105561) (lf 2105561)) (node (lf 9298140877041540218896) (lf 1125997771565187110) (lf 9298140877041540218896) (lf 9298140877041540218896))) (node (node (lf 11879702699) (lf 1157554856002420748) (lf 11879702699) (lf 11879702699)) (node (lf 130306960629963) (lf 1098968476816801800) (lf 130306960629963) (lf 130306960629963)) (node (lf 138555110105268) (lf 6567779563046216957974) (lf 138555110105268) (lf 138555110105268)) (node (lf 7527091322972686172188) (lf 1125993373519233066) (lf 7527091322972686172188) (lf 7527091322972686172188)))) (node (node (node (lf 11745353867) (lf 8855220876281263800364) (lf 11745353867) (lf 11745353867)) (node (lf 104465954168982) (lf 141298250334244) (lf 104465954168982) (lf 104465954168982)) (node (lf 1098999269653364932) (lf 675616911664529420) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 129749620146202) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 9150566945342316298294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 909834887673495620) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 82465922400276) (lf 8389369947) (lf 8389369947)) (node (lf 3506545) (lf 765702104525652004) (lf 3506545) (lf 3506545))) (node (node (lf 3087368235) (lf 9298276037806919712880) (lf 3087368235) (lf 3087368235)) (node (lf 1646665) (lf 90162369560584) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1098976173398310932) (lf 62129722466349) (lf 62129722466349)) (node (lf 8855193843688383250456) (lf 115455700910118) (lf 8855193843688383250456) (lf 8855193843688383250456))) (node (node (lf 11879686313) (lf 111061479538708) (lf 11879686313) (lf 11879686313)) (node (lf 1504262754990161999) (lf 909820588183601160) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 66528440295513) (lf 1062931982679588886) (lf 66528440295513) (lf 66528440295513)) (node (lf 8043708243428550230044) (lf 8707809056576439468082) (lf 8043708243428550230044) (lf 8043708243428550230044))))) (node (node (node (node (lf 319511) (lf 8043555122140730982430) (lf 945863681806843972) (lf 319511)) (node (lf 102266796662930) (lf 1062938032812687382) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027448465) (lf 1062957271447273480) (lf 14027448465) (lf 14027448465)) (node (lf 140204578660539) (lf 882787997316579350) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29139004497941) (lf 8855256906177794457646) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 111055640772641) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 6272631652368769122316) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 97864454127642) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 9372026955618059157562) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 141301337882706) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 129749620047892) (lf 8523604059) (lf 8523604059)) (node (lf 5829873768000938803216) (lf 8707809048879858073636) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 59926403915789) (lf 8657354760) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410282221707) (lf 945838390622994440) (lf 120410282221707) (lf 120410282221707)) (node (lf 69276749652014) (lf 1126015363751493652) (lf 69276749652014) (lf 69276749652014)) (node (lf 7600770212876601507868) (lf 7748434245155675324458) (lf 7600770212876601507868) (lf 7600770212876601507868)))) (node (node (node (lf 1663115) (lf 9150566932148176764958) (lf 1098989367672602698) (lf 1663115)) (node (lf 134702859460787) (lf 97865192325146) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380739747986) (lf 115456640434184) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664527037) (lf 9002956946363166375958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782210711) (lf 9372080992216517935150) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916399648939) (lf 10805493798) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278219) (lf 76973733101580) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440961) (lf 115456103563290) (lf 3440961) (lf 3440961))) (node (node (lf 810742502202318980) (lf 9372026965513663807564) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105533) (lf 1126029660020228204) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 1125990074983677972) (lf 761937) (lf 761937)) (node (lf 9371765723749927010320) (lf 93465870680102) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 130303739076749) (lf 76968364351500) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 134148203429896) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867093) (lf 801723200399687702) (lf 68727597867093) (lf 68727597867093)) (node (lf 7895981168451274506268) (lf 945849387216158762) (lf 7895981168451274506268) (lf 7895981168451274506268)))) (node (node (node (lf 112711552835717) (lf 8855355982071061905448) (lf 112711552835717) (lf 112711552835717)) (node (lf 65425170161715) (lf 17247879194) (lf 65425170161715) (lf 65425170161715)) (node (lf 102762974726248130400518164) (lf 76967558938636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056895) (lf 90166933094426) (lf 1056895) (lf 1056895))) (node (node (lf 50031738724379) (lf 8043618185729653817398) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 909824992068845618) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 8707809035685718540300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391835) (lf 909817289648685092) (lf 3391835) (lf 3391835))) (node (node (lf 57727649128457) (lf 9372081013107238862932) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 801717702841434120) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 93465468026900) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9372062961325334003728) (lf 1062957271447273510) (lf 9372062961325334003728) (lf 9372062961325334003728))) (node (node (lf 3288719377) (lf 1157562552583929868) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 97859890626568) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135043461982617780) (lf 738672809240461334) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 7379535384781250838556) (lf 8707746006181656166450) (lf 7379535384781250838556) (lf 7379535384781250838556)))) (node (node (node (lf 113260302041226) (lf 8043618180232095678508) (lf 113260302041226) (lf 113260302041226)) (node (lf 3825639465) (lf 1157536165915082788) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 7748308127873434304524) (lf 65427317907539) (lf 65427317907539)) (node (lf 3408145) (lf 137447141064730) (lf 3408145) (lf 3408145))) (node (node (lf 120958896832669) (lf 9372062982216054931510) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564735) (lf 1157554859760517188) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 909809593067159572) (lf 6241820701) (lf 6241820701)) (node (lf 3473785) (lf 801730900605157412) (lf 3473785) (lf 3473785))) (node (node (lf 102815948431499) (lf 88520082333708) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933166948361) (lf 107756703088648) (lf 48933166948361) (lf 48933166948361)) (node (lf 61579966644268) (lf 945863679390810132) (lf 61579966644268) (lf 61579966644268)) (node (lf 8043618169236979400728) (lf 115456640434214) (lf 8043618169236979400728) (lf 8043618169236979400728))) (node (node (lf 16174686377) (lf 17247830036) (lf 16174686377) (lf 16174686377)) (node (lf 1695947) (lf 93465870680072) (lf 1695947) (lf 1695947)) (node (lf 113643749955257345633878072) (lf 1125982378402299926) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9150539909450900865052) (lf 9224317890641246437426) (lf 9150539909450900865052) (lf 9150539909450900865052))))) (node (node (node (node (lf 4899086345) (lf 6863008537417445982238) (lf 1126007667170279492) (lf 4899086345)) (node (lf 64325524299827) (lf 141297311465494) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 1126007667169984520) (lf 16174948553) (lf 16174948553)) (node (lf 138555311210682) (lf 882787998256103446) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 28589181566997) (lf 9371783754641110941742) (lf 28589181566997) (lf 28589181566997)) (node (lf 34638576115755) (lf 115454224154657) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 8707601870102859120652) (lf 8120901657) (lf 8120901657)) (node (lf 3457321) (lf 107759119400986) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 9298122893429356281928) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 115459526410322) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 137447140966420) (lf 8523603999) (lf 8523603999)) (node (lf 8043483056850111528976) (lf 9224317882944665042980) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 90673421238059478307602444) (lf 115454224113672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860459298954) (lf 82471291109384) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974385) (lf 7919697940) (lf 1974385) (lf 1974385)) (node (lf 9150296715071022415900) (lf 8707746001783609655338) (lf 9150296715071022415900) (lf 9150296715071022415900)))) (node (node (node (lf 42333143965709) (lf 9372080983420424912926) (lf 115456103743570) (lf 42333143965709)) (node (lf 846777897163571364) (lf 111055640731674) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1744981) (lf 134148204068872) (lf 1744981) (lf 1744981)) (node (lf 9445872510601273245884) (lf 82471291781142) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 963870386419859607) (lf 9297978767246163886132) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610987) (lf 1157532867782803498) (lf 138001528610987) (lf 138001528610987)) (node (lf 51133398212635) (lf 9002776796880513089548) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 7382827034) (lf 3547567) (lf 3547567))) (node (node (lf 98967590576260) (lf 9371927887421373104206) (lf 98967590576260) (lf 98967590576260)) (node (lf 1450145) (lf 137449758998638) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 111055640772628) (lf 1827025) (lf 1827025)) (node (lf 9297996761853464100880) (lf 882803388063301670) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 8707655931444491223180) (lf 1157518572118163468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 765702099425329160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68177774944340) (lf 82470351618070) (lf 68177774944340) (lf 68177774944340)) (node (lf 7895990175650529263644) (lf 945849388155682858) (lf 7895990175650529263644) (lf 7895990175650529263644)))) (node (node (node (lf 7527046280383705464964) (lf 8855419032465845207080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 10805493786) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206611) (lf 801717702841499660) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105599) (lf 90167872618522) (lf 2105599) (lf 2105599))) (node (node (lf 49481915793435) (lf 8855337975369133785142) (lf 49481915793435) (lf 49481915793435)) (node (lf 8389107757) (lf 141299190399026) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 1062926485121990668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473761) (lf 90167335764004) (lf 3473761) (lf 3473761))) (node (node (lf 101166882300068) (lf 9371927891819419615318) (lf 101166882300068) (lf 101166882300068)) (node (lf 112163609419908) (lf 76972793364488) (lf 112163609419908) (lf 112163609419908)) (node (lf 66527500509225) (lf 93466407550996) (lf 66527500509225) (lf 66527500509225)) (node (lf 6346382606463792283672) (lf 1126007667169984550) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 7583703085) (lf 141298250317844) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 6979633160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826975031351) (lf 738672810179985430) (lf 69826975031351) (lf 69826975031351)) (node (lf 8855274910680699322396) (lf 7748542335944778924082) (lf 8855274910680699322396) (lf 8855274910680699322396)))) (node (node (node (lf 26939175837705) (lf 7600977387255553949740) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639529) (lf 141298250924068) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 675616917838544908) (lf 14564384979) (lf 14564384979)) (node (lf 3522833) (lf 945849385739436058) (lf 3522833) (lf 3522833))) (node (node (lf 34636696870935) (lf 9298077849736501100602) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 945866983227408458) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 82470754238484) (lf 14832853205) (lf 14832853205)) (node (lf 3391869) (lf 882795693897973796) (lf 3391869) (lf 3391869))) (node (node (lf 102266125508746) (lf 76974471086088) (lf 102266125508746) (lf 102266125508746)) (node (lf 12101460473106039078920) (lf 129749619998728) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507057627309) (lf 107760058925076) (lf 132507057627309) (lf 132507057627309)) (node (lf 9371864807339775852568) (lf 7919697958) (lf 9371864807339775852568) (lf 9371864807339775852568))) (node (node (lf 31889461510195) (lf 7919116308) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436465225) (lf 882803388063301640) (lf 5436465225) (lf 5436465225)) (node (lf 140754200232120) (lf 765694407004733462) (lf 140754200232120) (lf 140754200232120)) (node (lf 9150566931048665137180) (lf 1098976173533069362) (lf 9150566931048665137180) (lf 9150566931048665137180)))))) (node (node (node (node (node (lf 9799024772) (lf 9372062967922403770396) (lf 9002920942854914785348) (lf 9799024772)) (node (lf 100617462112403) (lf 88520752676886) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448785) (lf 97863917256712) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 7453286328980669349910) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11879456909) (lf 8043735273822407524396) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 93469293232166) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 882782497342177292) (lf 14967038103) (lf 14967038103)) (node (lf 3490073) (lf 882803388063301658) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613844549658) (lf 8043744288718243676218) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341855) (lf 1157559258209747018) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 2550349844) (lf 16980353237) (lf 16980353237)) (node (lf 3539325) (lf 7748542328248197529636) (lf 3539325) (lf 3539325))) (node (node (lf 33538124898341) (lf 17247141896) (lf 33538124898341) (lf 33538124898341)) (node (lf 118761216090308) (lf 82465117093896) (lf 118761216090308) (lf 118761216090308)) (node (lf 138554371571884) (lf 1098989367538040852) (lf 138554371571884) (lf 138554371571884)) (node (lf 9372026936926361485336) (lf 134148204118054) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 40133852274697) (lf 8855274911780210950174) (lf 945866979804856394) (lf 40133852274697)) (node (lf 64325524299797) (lf 10804838426) (lf 64325524299797) (lf 64325524299797)) (node (lf 6040485971) (lf 1098989367538040840) (lf 6040485971) (lf 6040485971)) (node (lf 68727329366077) (lf 909809595483504662) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2080579607) (lf 8855419035764380090414) (lf 2080579607) (lf 2080579607)) (node (lf 67623924949035) (lf 10805379110) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368585) (lf 882782497342275596) (lf 14564368585) (lf 14564368585)) (node (lf 3424565) (lf 945866977925742618) (lf 3424565) (lf 3424565))) (node (node (lf 28590255439909) (lf 9372081006510169096264) (lf 28590255439909) (lf 28590255439909)) (node (lf 1564857) (lf 141303619682408) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 909817289648668692) (lf 14967038159) (lf 14967038159)) (node (lf 8043537100045640073232) (lf 90167873224740) (lf 8043537100045640073232) (lf 8043537100045640073232))) (node (node (lf 130303739125925) (lf 141303082745864) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458688581) (lf 97859890528264) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991730552880) (lf 7919747092) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7822176177757792567324) (lf 7748542331546732412970) (lf 7822176177757792567324) (lf 7822176177757792567324)))) (node (node (node (lf 41784394776589) (lf 8043600163634562908200) (lf 115456640663634) (lf 41784394776589)) (node (lf 1098981675520925860) (lf 115459526115354) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 1126029657402867720) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711704186634616894) (lf 82471291830294) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054252200188107210760) (lf 9150566944242804670516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261226) (lf 141298653528106) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 50033349713947) (lf 7748515293456293724172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490125) (lf 134148204118042) (lf 3490125) (lf 3490125))) (node (node (lf 29689901285415) (lf 9298122900026426048596) (lf 29689901285415) (lf 29689901285415)) (node (lf 46734412161093) (lf 141304022384758) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 134148203528212) (lf 2105565) (lf 2105565)) (node (lf 8043735258429244735504) (lf 97863917256742) (lf 8043735258429244735504) (lf 8043735258429244735504))) (node (node (lf 61026184060971) (lf 1157536164304470028) (lf 61026184060971) (lf 61026184060971)) (node (lf 121509793849541) (lf 90166933094408) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905641074869) (lf 1125982378402201622) (lf 136905641074869) (lf 136905641074869)) (node (lf 8855247889082935050268) (lf 1098971775352291370) (lf 8855247889082935050268) (lf 8855247889082935050268)))) (node (node (node (lf 13892722827) (lf 9372026945722454507560) (lf 13892722827) (lf 13892722827)) (node (lf 104465954169010) (lf 90162503909409) (lf 104465954169010) (lf 104465954169010)) (node (lf 990910679573217476) (lf 1062926485121302540) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3449251) (lf 111055640772634) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 9371900852629469298742) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 1157559256599134258) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868874) (lf 9224470992137856385036) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3441009) (lf 7453250307880231714852) (lf 3441009) (lf 3441009))) (node (node (lf 1400875) (lf 9298276025712291807322) (lf 1400875) (lf 1400875)) (node (lf 1761481) (lf 1125976880843948040) (lf 1761481) (lf 1761481)) (node (lf 1941613) (lf 97863514603540) (lf 1941613) (lf 1941613)) (node (lf 6862900447727854010392) (lf 1098989367538040870) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 11879702697) (lf 97867339808788) (lf 11879702697) (lf 11879702697)) (node (lf 61028331806795) (lf 137447141064712) (lf 61028331806795) (lf 61028331806795)) (node (lf 2039929) (lf 909809593067290646) (lf 2039929) (lf 2039929)) (node (lf 8855355975473992138780) (lf 909824989183164466) (lf 8855355975473992138780) (lf 8855355975473992138780))))) (node (node (node (node (lf 107763146522757) (lf 8855193846986918133790) (lf 8707809066472044118084) (lf 107763146522757)) (node (lf 102266796671155) (lf 909815645481811990) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 909834881834975240) (lf 14027448525) (lf 14027448525)) (node (lf 69277487677498) (lf 9002812831175090257942) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 14161207443) (lf 9372026947921477763116) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 107762944606246) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 1098955282677186572) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 1062947375842476058) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619609750) (lf 9150566947541339553850) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325179) (lf 1126010965704917025) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 111055640674324) (lf 16980353181) (lf 16980353181)) (node (lf 6862873421732043227152) (lf 909817292601770020) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 59927477723179) (lf 90170758299656) (lf 59927477723179) (lf 59927477723179)) (node (lf 6040420427) (lf 801723200399654920) (lf 6040420427) (lf 6040420427)) (node (lf 62129856700463) (lf 1062964968028782612) (lf 62129856700463) (lf 62129856700463)) (node (lf 6862900449926877265948) (lf 137447141720102) (lf 6862900449926877265948) (lf 6862900449926877265948)))) (node (node (node (lf 11476770955) (lf 8043699237328807100446) (lf 111058594103370) (lf 11476770955)) (node (lf 101716973740197) (lf 141298653020186) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410819158163) (lf 1062964968028782600) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792886373586534460) (lf 945838392099880982) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838725143) (lf 9372026949020989390894) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 141303082745894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 1062926485121449996) (lf 14564270233) (lf 14564270233)) (node (lf 3522875) (lf 111058593857562) (lf 3522875) (lf 3522875))) (node (node (lf 99517413531813) (lf 8855419052257054507084) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 141303082762348) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 90167335747604) (lf 14966972575) (lf 14966972575)) (node (lf 9371729694952907980816) (lf 945849385739436070) (lf 9371729694952907980816) (lf 9371729694952907980816))) (node (node (lf 130304007577741) (lf 88520081489932) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 6979534856) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663295664) (lf 738672804676976662) (lf 140753663295664) (lf 140753663295664)) (node (lf 9371702679952213475356) (lf 9002920928561263624234) (lf 9371702679952213475356) (lf 9371702679952213475356)))) (node (node (node (lf 112709673787525) (lf 8043618178033072422952) (lf 7919747176) (lf 112709673787525)) (node (lf 65424767508519) (lf 129753177489434) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 1126034055449444360) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153061709118423230) (lf 882795691481792538) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 118759605141657) (lf 7379535399074901999670) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094124077) (lf 141298653642794) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 909804097522712588) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424597) (lf 765702099425345572) (lf 3424597) (lf 3424597))) (node (node (lf 57727112241161) (lf 9371927890719907987540) (lf 57727112241161) (lf 57727112241161)) (node (lf 5637734469) (lf 738667307118723080) (lf 5637734469) (lf 5637734469)) (node (lf 1777825) (lf 882798990016725012) (lf 1777825) (lf 1777825)) (node (lf 9371927853336512643088) (lf 909834881834975270) (lf 9371927853336512643088) (lf 9371927853336512643088))) (node (node (lf 12819226795) (lf 141296640311308) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 90167872618504) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982617780) (lf 7231862349700968775702) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 8043600157037493141532) (lf 7453367409167124955186) (lf 8043600157037493141532) (lf 8043600157037493141532)))) (node (node (node (lf 13892837515) (lf 9297942734051098345516) (lf 13892837515) (lf 13892837515)) (node (lf 104465887019158) (lf 1157518573728776228) (lf 104465887019158) (lf 104465887019158)) (node (lf 1098999269854716100) (lf 675616912469835788) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3358983) (lf 7382286362) (lf 3358983) (lf 3358983))) (node (node (lf 85837127663781805736230924) (lf 9298140897932261146678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 945863679390810145) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 765694402843820052) (lf 6241869853) (lf 6241869853)) (node (lf 3408249) (lf 7231925407792333471780) (lf 3408249) (lf 3408249))) (node (node (lf 3892674603) (lf 9372063014101892137072) (lf 3892674603) (lf 3892674603)) (node (lf 57729796874309) (lf 2550300680) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 97864454127636) (lf 68726792233005) (lf 68726792233005)) (node (lf 7895981166252251250712) (lf 1062964968028782630) (lf 7895981166252251250712) (lf 7895981166252251250712))) (node (node (lf 11879686289) (lf 141300800765972) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 945849385739436040) (lf 14027448523) (lf 14027448523)) (node (lf 66528440295481) (lf 82470754369558) (lf 66528440295481) (lf 66528440295481)) (node (lf 8855364982673246896156) (lf 945853785665323058) (lf 8855364982673246896156) (lf 8855364982673246896156))))) (node (node (node (node (lf 144038573555720) (lf 6862972508620426952734) (lf 9224317900536851087428) (lf 144038573555720)) (node (lf 1482805) (lf 1157554856673509398) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 107759522054152) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217690) (lf 8707745990788493377558) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 46731190542357) (lf 8043618181331607306286) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 111061479538726) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 7231862344203410636812) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 1125997771565187098) (lf 3490079) (lf 3490079))) (node (node (lf 270361) (lf 9372062984415078187066) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 1157554860700041298) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 7382188052) (lf 6376087583) (lf 6376087583)) (node (lf 6346382602065745772560) (lf 945846089083928612) (lf 6346382602065745772560) (lf 6346382602065745772560))) (node (node (lf 59927477723149) (lf 93469293232136) (lf 59927477723149) (lf 59927477723149)) (node (lf 119860593524939) (lf 82470351585288) (lf 119860593524939) (lf 119860593524939)) (node (lf 61580100878382) (lf 129749620686868) (lf 61580100878382) (lf 61580100878382)) (node (lf 7895918118056491204636) (lf 7453367404769078444074) (lf 7895918118056491204636) (lf 7895918118056491204636)))) (node (node (node (lf 13624500363) (lf 9298140884738121613342) (lf 9224471026222716846154) (lf 13624500363)) (node (lf 134702322573477) (lf 141299189956634) (lf 134702322573477) (lf 134702322573477)) (node (lf 117661972979858) (lf 1126015363751493640) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445872513900345131196) (lf 945838393039405078) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 819742003801809042) (lf 7527091336166825705524) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001394393267) (lf 17247944742) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978131) (lf 1125976880844161036) (lf 67626206978131) (lf 67626206978131)) (node (lf 3473729) (lf 1098993765584617498) (lf 3473729) (lf 3473729))) (node (node (lf 98967590600869) (lf 9298276018015710412876) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 1157562559026380908) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 93461307244564) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7527109330774125920272) (lf 1098971775351734310) (lf 7527109330774125920272) (lf 7527109330774125920272))) (node (node (lf 130304812884109) (lf 88520081588236) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 7919058952) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 882787994900316182) (lf 68727597867061) (lf 68727597867061)) (node (lf 9297933718055750565916) (lf 8707809052178392956970) (lf 9297933718055750565916) (lf 9297933718055750565916)))) (node (node (node (lf 112711552966797) (lf 9371864816135868874792) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 134151224066074) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 738667307118788620) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056893) (lf 1062939679260966938) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 9297996782744185028662) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 1157536166854606898) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 945832894944395276) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375457) (lf 945846087204519972) (lf 3375457) (lf 3375457))) (node (node (lf 57728185999369) (lf 8855419057754612645974) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 882782497342062600) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 1062942977795899412) (lf 66528037642313) (lf 66528037642313)) (node (lf 9372080975723843518480) (lf 107759522054182) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 7583703087) (lf 88520752545812) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 107756703236104) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511255) (lf 8707601875600417259542) (lf 69827109511255) (lf 69827109511255)) (node (lf 7527109337371195686940) (lf 882803390882021426) (lf 7527109337371195686940) (lf 7527109337371195686940)))) (node (node (node (lf 113261375783050) (lf 8855274919476792344620) (lf 113261375783050) (lf 113261375783050)) (node (lf 3825639449) (lf 141298250874916) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 675616916899020812) (lf 65426781003799) (lf 65426781003799)) (node (lf 3440913) (lf 801734195516096538) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853224588) (lf 9372080996614564446262) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 141300398407748) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 945838390622994452) (lf 8389369933) (lf 8389369933)) (node (lf 3506553) (lf 801730901007810596) (lf 3506553) (lf 3506553))) (node (node (lf 837765199746654346) (lf 10805583898) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729259970569) (lf 111055640625160) (lf 57729259970569) (lf 57729259970569)) (node (lf 68177036410924) (lf 107759119400980) (lf 68177036410924) (lf 68177036410924)) (node (lf 9371783742546483036184) (lf 1126015363751493670) (lf 9371783742546483036184) (lf 9371783742546483036184))) (node (node (lf 16174686353) (lf 141303082745876) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 1098971775351734280) (lf 14966972619) (lf 14966972619)) (node (lf 140754200461528) (lf 7231889371298733047830) (lf 140754200461528) (lf 140754200461528)) (node (lf 9298122869240100470812) (lf 97863917699122) (lf 9298122869240100470812) (lf 9298122869240100470812))))) (node (node (node (node (lf 2751668233) (lf 9371765731446508404766) (lf 9003074065242245660740) (lf 2751668233)) (node (lf 29140480991253) (lf 1157562553255018518) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 945866977925742600) (lf 14027399313) (lf 14027399313)) (node (lf 139654822838458) (lf 9224254824853300346902) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 46181367611413) (lf 8855355985369596788782) (lf 46181367611413) (lf 46181367611413)) (node (lf 34638576115739) (lf 115459526115366) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384981) (lf 738667312084975628) (lf 14564384981) (lf 14564384981)) (node (lf 3522857) (lf 1062957271447273498) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 8855419050058031251528) (lf 1319065) (lf 1319065)) (node (lf 499761) (lf 141301337997394) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 90162503909396) (lf 14967070935) (lf 14967070935)) (node (lf 9371648630159615164432) (lf 90167873175588) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 97318390292645) (lf 115459526115336) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860593516682) (lf 1125982378402168840) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129856946281) (lf 137447141605396) (lf 62129856946281) (lf 62129856946281)) (node (lf 9297870667660967264284) (lf 882798992835510314) (lf 9297870667660967264284) (lf 9297870667660967264284)))) (node (node (node (lf 42334217707533) (lf 8043555127638289121320) (lf 1098993765584797778) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 111061479538714) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369477) (lf 137447141605384) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 1062931982814380054) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 9371765743541136310324) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001260109995) (lf 909820594022334506) (lf 138001260109995) (lf 138001260109995)) (node (lf 52232909905995) (lf 7231925394598193938444) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424585) (lf 134148204068890) (lf 3424585) (lf 3424585))) (node (node (lf 30239724216359) (lf 9298239990318203011150) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 141304022384750) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 115454224154644) (lf 2105567) (lf 2105567)) (node (lf 9371783738148436525072) (lf 909824986230177830) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 8707709976289488486540) (lf 801729253753634828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 801730896981164040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68177774944308) (lf 1062931982679490582) (lf 68177774944308) (lf 68177774944308)) (node (lf 8855220867485170778140) (lf 1062942977796407338) (lf 8855220867485170778140) (lf 8855220867485170778140)))) (node (node (node (lf 7527046286980976582794) (lf 9150566937645734903848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633159703) (lf 8658010138) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 882782497342128140) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105597) (lf 1125990074983677978) (lf 2105597) (lf 2105597))) (node (node (lf 49481915809819) (lf 9150485880549023481910) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107741) (lf 1157554858552557618) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867210) (lf 76973196771340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490145) (lf 1098968476816818212) (lf 3490145) (lf 3490145))) (node (node (lf 11812544676) (lf 9372026971011221946454) (lf 11812544676) (lf 11812544676)) (node (lf 116561655931012) (lf 1062926485121237000) (lf 116561655931012) (lf 116561655931012)) (node (lf 65978214719560) (lf 1125993373518610452) (lf 65978214719560) (lf 65978214719560)) (node (lf 6862891440528599253016) (lf 945866977925742630) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 3288670225) (lf 10804838420) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 129749620146184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69277286588502) (lf 9224110709665224228886) (lf 69277286588502) (lf 69277286588502)) (node (lf 9150422815860589019164) (lf 909824988243640370) (lf 9150422815860589019164) (lf 9150422815860589019164)))) (node (node (node (lf 44531361882121) (lf 8043699245025388494892) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 1157559255659610148) (lf 8120639513) (lf 8120639513)) (node (lf 14564384919) (lf 738667307118837772) (lf 14564384919) (lf 14564384919)) (node (lf 3375385) (lf 93465468026906) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915351) (lf 9371864826031473524794) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 1157540566511796298) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1098960780235292692) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))) (node (node (lf 102266259726474) (lf 141296639508488) (lf 102266259726474) (lf 102266259726474)) (node (lf 12101532535098593320968) (lf 7382138888) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139104127393965) (lf 1126007667169984532) (lf 139104127393965) (lf 139104127393965)) (node (lf 7896161310237346398232) (lf 137447141605414) (lf 7896161310237346398232) (lf 7896161310237346398232))) (node (node (lf 3624304691) (lf 8658010132) (lf 3624304691) (lf 3624304691)) (node (lf 7583965263) (lf 909824986230177800) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 765694407407386646) (lf 2056315) (lf 2056315)) (node (lf 9298140883638609985564) (lf 7748542345840383574084) (lf 9298140883638609985564) (lf 9298140883638609985564)))))))
set_option maxRecDepth 524288 in
private def p32704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec19a8465163704bc12346898cda1a2257cd0dd0cba198c479866111ea155c4708559109a159c32f88f70ca6151c1a0833b066a160c2c0823f117e16dc16c8465068a0f5c1a988e7092e13cc31787010cce1b3c22a809b01f21f4a232c65d0cc223d432f88f7117e16dc58d854d0a8e119457c88e7089227ea86ec65d0cc623cc33088f50ab2213432f90db8b064366330865f067e0cec85585cca1af0d4c2e550d5940217a44fa50d381aa18145324acd96862b341538ae6a1a32b244e6818914f12966331865f0b05274632e83350a8e0d0407c87d313a227ec0718a58a19f2acc866c335065a01ac16250cb843e27ea864c65f0cba1862863c5510a9a002c1c350c5845204b2861c6630cbe1602860c65d0a5a15523dbd0c105a60b3c3db50c18f660b743f050bf8caa13a430385370c8e1c2436b42eb85d642f608e80f4a17710dc26f50b9894e11a2856c521216642b285bc4a706c142d61a9850507b516c633185b0a16713f427f8360a1631acc19150af8b3e165a856c411070a155284fd09f064542ae0978164a15319b437150a78cce1bc2852c6ff0d41428e08e850d0dbf015c07b46c78cd61b7c29b46a589ee15bc0ce83bf0d4a1b8436350a18d461bac381509f8d621c263858708a13b0e4c26f509b9e3a131c7885099895a17f284bc2a91f212a162a1838695072a0c54283428d1f047c066854d068508b6077822d0d1e1bcc353423f825e0ba411f5095894e105c849c353070d42464ef89e30685423e29284dea11b142c31e4a87950e2a241a140cd823e0332354c70b0d51421615f817ea0ff1bfc34646e986461ba437586b6a0fb195c32d8572a0f700bc0d280588da31c2c36849458e161b2249fc6630cbe19744a2858d127d41b62a3853f06820cb4270808f021d2c1e2a3853f0122138256bc33f066a003400581c2958b0f941c849e981f6037a4d5c14f135523c633186610ab61574478406b8cbe1974035861693cb2b5c2638a36912305342e7c6610cbe04ac2138217087a173a3ddc3a106a101ae3dd865f0cba186414a806b057e2244562493780160f2c1b048918cbe197430c806b057e12cc3308937096627944488b3893cb0a544f290571599279614a84b3084e112c82b89e49287111c213406b80d61eec259894315b62b9c4f489ef8896109a4eec3f506d525b6331865f13dd250e3dd806b09662b6c32f8661126f172c0fec43d084d01ae3dd84b30cbe197430c829500d624dc58d81fd04b22c7a0fec65f0cc2173410b81fc926f198432f8427087a172c83d48b1842e0802035c4b300d60a544ee8891884e112c4fc406b852a01ac4ee4753801a0d82035c1f9066a0cb416082950a8e14fc26f84b30cc6198432f865d040241d45698b0712da25cc2c6858b1162250c0b9806b0726160c4488753126e00fc2b689cd20fa29e2583c5b9084d2b4e2dd842693df069c2c149dd94ea2c7a4e0c1c902d922f6152820291770f242c048b7872a001a420c14d02551eee32f865d0c32136c42082bf0966198c3dd8ad7116e2b7c42ac8550b0122de56b84b3116e00bc1c783a107522b4c0058361085e001a45bcad713821f1e1d7838e8f77197c32e8619210a0a5484688b709b6197c32e861910820afc84284b320da1eec2b3829513ba41fc19d832d04ce159c2a3855107be0cd41a080f70f8e296458389d113f60ebc07187cc8f8f088c3e389ee916f136c32f865d0c32210415f9085096641b43dd85670a8e154414a89dd20fe0f7c19a833b065a090484682670cc6197c45b88bb0ad222f2846c259140229bc5a0508b8066001a844c00d0275421614a86610cbe15341a0833b0b961734215842f042e033c84281fca10f038c05150858492096412b80bb1439420e019817aa103095c50e507f8cc2197c2a8854706760cd483e8009034a0f6409e824120f3117c2e549dda0f2277483dcb4114eb096410149dd94de41d44ee47c7871e0ebc4d647bb852a198c32f87bb1606160c0d38a7520f241d458347bb852a198c32f865d0a8e0d0419d8335071e0e842c08a5120f641f407b89cd07562bd4006836108be2cc44fb824101c6088c09e87c70f9205cc2c687baa0fb151c1a08335005e00240d280f500c141ee53c907920ea2cc283cc6610cbe0cec19a9077847a173283ac221040141b642082950966198c32f8a55160a2b944fc906d165e160c0d489cf20e7038c06e506d8cc2197c5378b390b96117c8338af694df088c1004841852a12cc331865f10822b2c5378581165e41b4838c18102dd41be0168076a0db05bc2a38341066a06440c589cf14fa0024835c0f520ab00b40304a6f960a21561d0838e90830cd419682c1052a12cc331865f108216041d084b3052a415c1c78ac090830244420905715822b2442a838f157a0ebc006905f137922b6330865f046e1732420d05720aa2102436c6630cbe22b44364855868a2b0456490671579210682b833b067e057419a81bb0cc6197c2a88547159229bc563859f10ca21042b7819510aa26f41ec90698016417a833c3a9071d22b6331865f0ada15bc456486f8292051a436c86f0ad221b2832c08d000d418e0ca83af20c3038c024505f805a001a82eca55160a131c58c505b83220ebc43f5059890a10ea562cb19158a415e0e48170a0ab2b1c0a68a6ea0a710240f0855b0b4d) (ReplayFast.packedGroup 6 0x2bca34fc65f0cba080421382950c0a186459646758d1a1bfc340449b91fe18144994381867e0cd40e1802f037508ae07081810ad600ec03189cc83bb198c32f85831666097c55741278dd61b0202bc6610cbe1732028c099012e1f22025c6630cc2197c32e86530a9a151c47b88f311ea19d447084090936155c35388e700a221c40ee856b0b521b9c33386bf0096015c1c0404b824e00e432e804b0ee619d4470855106820cfc013808b0e69049e32e866311e619d447084090cc223d42ab865f11ee0144438856b0ca607742d486e50cca1a844738127166216dc45f82dd06760cd40ce81758246091a028c65d0cc623cc33088f50cea23842ab81270cbe23dc02890de820700bc0034057868a11ba028c65d0cc223d4025877304fe045c33a88e10936198c479840902ea014402b80530fa61cd40f1822b0cee19e433386690d061adc36e8103018d01460ba865d0cc223d432f88f700a216dc45f804b0ee609fc33188f30cea23842ab849b0812049c2a88547067e0cd41f181c3068a048c0978381109a1b0c0f081590cda1a7a028c65d0cc223d4025877304fe239c33188f30cea23842ab849b0812049c32f88f70ca615442a38b310bea15a437a88e30cd21b040ba838100a20d141f141758cba012c3b9867511c2009c23287348097197433188f30cbe23dc473812702ea2cc42b488e311b21a9c2a6854706820cec237846901962b5c0478007009627420bac8d911ce1a9c33a81270cba198447a865f11ee15342a3833f06760cd42db88bf08de432c1208ad70122269c10a835d009605d40df48d98cba198c479866111ea19d44708557024e197c47b88710ad62c8a028c0390cba198c479866111ea19d4470855709361024329827f0bea1bc433388d9022e19dc3e980510e6a078c04248d98072197433188f30cc223d433a88e10aae126c32f88f70ca62be446c85690e6a014c47149a78a9a0d0419d90650195239e32e866311e6197c47b81270cc223d433a88e10aae2c8c2b488e30ad621c42d9849b0a9a0d0419d88e70072014c39a8a7f11b1239e32e866311e6198447a867511c2155c4fa854706820cd44e580f90fa6038c52646a78cba198447a86750cbe23dc47385b50d4e0d7c00590e113a11a9e32f865d11ee198447a88e70b6a198c479867511c2155c09385510a8e0cec19a8acd11c60f8c01c90e1166215ac43880530e6a269c13e82790d4e2132566c569068e2bd233ac1270cba198c479865f11ee19d447185690cc223d419f833b164615640b1884c8ceb15442a690930cba198c479881f109a19d432f88f70a9a0d0419d90e50ad62b3443850e58cbe197447b866111ea239c2da812716624386330865f0b954376018800691b3197433188f3081a078c08c866111ea194c46c49a78cbe197447b866311e610340f181190cc223d432985b5092e23662fa86f10cce19dc040481f867e0cec0b14675824e197433088f50cc623cc32f88f70aa2153419f833b0cea156442689a7070e05942b5856910e2238c0978353117e17542db89a88207029432f865d11ee194c29f8341065a13ec16f85370646040c087881e8ceb049c32e866111ea198c479865f11ee15442a390e50ad615a443888e321d2439c87083e30072014c02b87350fa604640f184fb05be08ac33a86650d1a03b407788d921b943a632e866111ea15341a0833b14fd439e32e866111ea239c32f88f70b6a172c4d4422b8072014c39a8119045543960938b22a1c715341a0833b019d4386093865d0cc623cc32f88f706a6437e471856916454376093865d0cc223d433188f30cbe23dc32985510a9a151c1a0833508de03d42d987d30bea2be407186f10ad615a4333887111c619dc1f180530e6a078c115c40d0109049e32e866111ea198c32f854d0a8e1604093822b092e126c47388e106a6119a86dc4cb15fd433e0f1840d0b511b7e16c862e8457049c331865f0b02160c32e854706820cd4865822b0dbe1f4a115c22b0ace197433088f50cbe23dc329854d06820cec57c8a7f84fe29fa865c65d0cc223d432f88f70a9a151c2d985b508d2239a57cc2df09f617d431786ef15cf1bfc37e48d98a9a0d0419d8af8824f2b9c32e8127109a198447a827d0456194c2a68341067623642fa8af9893a29fa573c6630cbe160c0c0822b0cba198447a88f706760cd42d985b7117e09041238091042a25b414a816f158d2b362328735004a29fe067877288cb15441a0833f08c9236632e866311e6078432f85810b0608ac2b386530aa20d0419f86f10cce1b9c2d4840d0e6a1196029808a824f198c32f8583030208ac330814908ca173410b812f024d119632e86630cbe160c19d833508ca1a9e58d88be824f049c53b44658cba198447a865f045623dc2db8b268457197433088f50cc623cc32f8559109a436c115865d0cc223d432f88f70cc623cc2ac884d0676160c11f88bf0b6e2b9c232896d1566433c0358acd11b1119632e866111ea197c47b88bf0b6e432c53f422b8456197433188f30cc223d42ac884d01220844331865f067e0cec85585828457197433188f30cc223d42ab88e10ab221342b3865f11ee194c19f833b21ba2be40fc85830b0211941a988e70b6a13cc0b28123025e22fc16c8279045618bc35386f30e01119632e866311e6198447a8559109a)) (q (ReplayFast.packedGroup 6 0x23ce42680510cc6197419f8335009a430c0e1888f0702220e02089cc90cf00dc003484d84f2199432f865d0cc625c4330896f110616cc2db88cb10ce2134028865d0cc6154419f834101161d4432f897109f6045413c86650d1a220c2d9866112de16dc465886701de00f402686cd12a6153484948678cc6197436689530aa20cfc1a0805101161d44362865f12e213ec2a68547067623cc067846f0f0e0d141a9804d007a101c43383be9107198c32e82790cca1b344a98551067e0d04028808b0ea21bf4346865f12e20b7c27d86530a9a0cec31785671106033c3c38095119623cc1c38353009a00f4433c38112fe04bc012886691e719743318341067615340678787012a232c2a8833f00a2022c3a889230d3e1b0c097803b111d220e32e86630aa20cfc1a0805101161d4432f897109f604542a380ef007a01341f18353109b248c32e86630aa20cfc1a0805101161d442a6833b019e261c01387868d9b19743318551067e0d04028808b0ea21bf4366868d0cbe25c416f84fb022a19844b786530a8e16d424b862f0ace1a940778455007a0d141f1804c8d4b198c32e854d06820cec04b86a48d8719743318551067e0d04028808b0ea2153419d897f004e1a96067878684f3197c32e866312e20b7c08a80510cc225bc2a8854d06820cfc34082791196438c3c3849d04fe031c06280970116254c3a88025004e219c49186c3024604bc447803b070e076c1a28353009a101c35242798cba198c330896f0d0209e4871878684f309e408a849d012a031235ad0d513f51a76375869c8d07045c441442d8cc2197c83c42658646031c35a82078de61a0a058c53f06820cb4046810e815b1ad419140518cc61974330896f11ee02b40168007011a014441d80b10166012c4af85db14c22adc574806b219a2d1c154891480a3197c32e866312e20cd405688f7005a001c2a3834101ea200c16f90e30f0e01442d9808d014a19844b7827f093a045c329833f06760cb410386650d021acc37780c70bea058c13388670096055442642078cbe19743318971066a02b447b802d000e151c1a080f510060b7c27d90e30f0e01442d9808f022e00e4329853f0d1a1bf4076862b01a617fc270896480a3197c32e866312e219844b7854d0a8e0d0419d8335011a023c120846901ea232c4a980510b6e27ea056c8f70cba198c87187870a7e0d0419d8335065a23cc0168007123624cc0568207048102b633186610cbe19742a6853f06760cb445682650b96012c056895f085a1222499c6630cc2197c32e88cb0b9a197c32e866312e219844b785b70a8e0d0419a89349237197433190e30f0e23cc01688f7000e197c4b8866112de151c1a083351236232c2db8933126b27ec04a80f5100524ce87188f30cba198c3c3802d11ee001c02b891b8cc6197429f834106760cd4196823d040f081c025810f015220ea47fc33b066a091a47bd0e3067e0cec004815b218e1a7a479c98b1416198c32e833f0676284c0b188f291eb0cfc19681d091e7053c43348e781220902471c11701920214470c6830de619da46cc3410676153406546f78dee1a1e3708686918700d400347c98ab61f22426c301064503be16f80ee8dbf16dc36f47d38cc619743e9855710991f4e331865d0fa6248a45fc33f067642aa3bec5590ef919e634a86d68cd319a433c46958e161a52441c0c90cea03ba438c2a904051cd612d804a8703198c32f865d07021cd44b84857898a10a2350cadf16660cec19686a090a7022c3a8484d8aba219a3f5c37710a51f4e2ac88528f9300a44d247738cbe197433089730cc625c42a8854d070e249c2ab802713491cd62b688928703198c32e83808d3f198c330865d12de1e1c43389230aba00ac4d2467d95d2420455b43818ad215bc44742c386760cd411e422d8cda19f2026c22d2186198432e89390cc624d419f83350586070c39a88570ab20e04863804d12362694014874487031a7c11690c305860e04003469f8ee61a7a3bec02513491a7e330865d1272198c49a873510ae156456e822d14ee0cec19a89f5047a1a7a3b9c0030cc2197449c8663126a1cd442b8559045a430c1618381011a269c4fa8a130efa030c4d24735845a1b0e19f833b02c91a7e10f88c2858708b4861865d0cc224e432f893b0cc624d419f833b110615ac591855902ca215a116c69f001208b409c86c3115a1a7c0d286610cba24e43318935045a215c2ac865f066a0cb416182c10c310b0e56e8ac70cba0cd41968b2d05860a9c47f46c38d3e06940c086610cba24e43318935045a215c2ac90c30cbe24ec3618ac71646188c596865f0cba1bd630c86e7852a05ba361c6610cba24e43318935045a215c2ac8b26845b1a7c004865d0cc224e432f893b0a8e0d0419a822d0b6e230c097906a8d4f0244003422d8d3e002401c81230cc2197449c865f127615341a0833b005a1b043f5806109f60b7c09788c304f208b404a86a6845b045411646c18682151c19a80f48d7f09a4025469f8cc2197449c8663126a0cfc19d869f0ab2058c42b46a7819e1df2350caaf04ce0964025469f866a430c19f865d0cc624d432f893b164615ac44181bf0cc224e434f8b270b6e188c596865f0cba186414a82bf04022b7234fc65d0cbe24ec33088ad15ba17342e58217087a1a7c58a845f06a2) (ReplayFast.packedGroup 6 0x15c330865f0aa214fc19f83eb0b124324270866b07fe17342e5842f000e04cc336808b0be116261f5865f0cba186419a833f115a06e42a3834101ee198c32f865d0a7e1384336804d0b121b7c1c086c30f7119b62a8854714b210b41f143ff866a0cfc0dc80510cbe197448c887b0ad6296486843eb8a8e0cd41a080f700ae19742a6853f067e0cb439683eb115a06e41ff866d12261f8c43d80d30dbe20b408780b121c21a64003835908cd19b619a833f115a06e42a3834101ee015c32e85510cda2004446868d0dbe02c4105800721c20d641ed466d866a0cfc0dc865f0cba0cec19680d510121ee43028ad113aa062454143ff866a0cfc0dc865f0cba26c45178a6514460624449888d0c0a21ea1f5c65d0cd6244c2a38335068203dc33680570a9a14fc19d832d07d629941058a43098a292434c80cb021e280c3bb882d01521afa1f5c65d0cbe246416f84fb122616cc02886530a7e0d0419680d3105a043c34c86cd164218ac26384c30df62c4c33883f50d92240c1ff83ea8d9b132c264820b15fd1a6604790588cd71bf433582a905562aea336c65f0cba202440087e30c0a1bf4335cad1054a2baa02bc5b30cba151c1a0833f066a0cb407b803500661b340df81b9115a0b0434c872d0cda19ac333806d00ae20043f187a101ae1bf202bc335067e0cb40dc88ad05821a64396865d0e3e244c41686e901a610b452680570d1d19ae19a832d0582151c1a080f700a2197433587651206163c4e7875514a91d962a38335068203dc19682c10cd6197402886fd01aa24f42c789cf0eab038c4fc466b8cba014432f88090fe220043f1858f0cd519b619a8033065a0b0401a86990e5a197c32e806f00e2199c33688090f4220043f1860501ae2992396c65f0cba186a34cc65f0cba151c29f861909c519b619a832d0582159c32f865d0cda186c38f466d822a197c32e86531232244c41684fb05be18bc28b830301a61c1c083866d0d311c7e32e868d0dfb28bc53282a7146d1ba632e8913105a034c5218a49098a2992366c0350066151c19a834101ee19742a88a5907be01342f883810d86019c03287c300a21974597858f0fe117c6331865f009a16241c085f08d8729444e680e313ed1a962ac827d0b531ba42d4469f900e15643d7468f80a2198432e89170ab22142346c0d501a220e202bc5510a8e0f6c03f812f00ad01fe19f833500fd199e32e86670f851a06155816e8cd7181459f46678cbe197445a88a921a62272332c0d514c917c632e833f066a27340df85b58b6a1c7c020872c8b6b00f401f87b888f32aa4594825915b909e602886610cba24943aa87c910d101f602886610cba201c3d7871f0efa1d92028c6630cba151c1a0833500a201f407c880280fb014432e86630aa20d0419f833b066a0cb413c80a501161a3c3a8878700fa013401e897f018626b203fd0c3038501f632e86610cc625bc19f832d066a0cec13c80a50d1e1e1c2a8834100a2022c3a8807d0cbe25c403f84790b6a16dc4a988cb216a248c34f802712fe00ec58d888e88f301fc32e8663067e0cb419a833b04f2029434787871352030c4fd407f8aa2014403e854707b60f7c2b3865d0cc2198c4b7833f065a0cd419d8279014a1a3c3c3827f093a0d0404587510cbe25c416f84fb022a194c2a6853f0b6610b431786fd0cca1b6437785f10912257c23b84791392268c03f853688ab290c1d789b084170fd41cf40ab84e60bfc191407d84f2029402886630cbe197429f8341065a043c41d807d12ca034c28b89b10d4a1e1c054804b01560254465820b0c2e2992105c65f0cba198c4b88335065a17fc3028915040a0b12055c65d0cc2198c4b7827f093a197c4b882df09f6045402886530aa20d0419f80eb0d1a199434086d9019214dc03f885280fb09e4052865d0cc615341a0833b0cce1974331807d0156254c04b89da80fb1974331832d0a7e09e40528341021e20ec19a80ff01a22454105866b12a61a943c3809708aa17fc163803700fa001a352c279014a2362335c65d0cc609e405283410a9a0cec055866781961e1a055c65d0cc60cb429f8279014a0d04087883b0a9a02ac4af849788561222105c65d0cc60cb429f8279014a0d04087883b01a2245419a820b058a136c04944558cbe1974331897105be13ec08a80510cc225bc329855106820cfc2da84970c561bf438087050cca199c33586d90d9e1a4c29b845501de0ecc026839312821004429407d8cba198c196853f04f202941a0810f1076034448a80fd0d4a1b0c03e89528d871974331832d0a7e02941a0810f1076198432f854d0a8e0cec19a80cb0f0e02ac4af842b09c211a415f90768d4b09e405286630cba15342a383410676003406587870156257c03e89530856119a03ec65d0cc2198c4b78341067609e4052854d01961e1c13f8551067e014404587510cbe25c416f81150ca61b343528665135a261c359807d0645082e05286630cba15341a0833b0416012c06586c28dbf0cd419f81b90cc6197c026858907024342361c0a90f0d09e632f865d0cc625c416f84fb0cc225bc329833b066a09e433286fd109a1b0c2b386df0c5e232c2d982468d8723cc13c866500a2198c32e85510a8e0f8c47b86cd0d86254c1a9892291ef19743318051066a0cfc42681c3111e15441a0803b10a5))) (q (q (ReplayFast.packedGroup 6 0x3dc331865f0b0615441c483df006619ac000853f065a0b1c27186ef009a1bc435086790cca1644032806d0d9919e6331865f0b0615441c4854707be013433c867a8de30134331892f11f224a42c5869e8ddf0e242a3853f09c60cd41a080f70cc6197436084550556132c480890d0fb6244c43a858b0082273a366c3890a8e0cd41a080f704fa15441ef865f0a7e0cb416384e30d9a1b7c37486ef0c02181c47e46ef8cc6197c49787e5126208ac3a046e990e6181c43f46df8712151c29f84e30aa20f7c4ea8a65166e416c0c8887301ae204a366c3890a8e14fc2718335068203dc2a883df0cc6197c360816d08aa0aac26586c9921a1f6c488822b0e75115622a8a508d8721d4301888a8d8327541d78b368d1b00b40c080330cd6197c32e86f500660604335868d0a8e0cd4019832d058e0d0407b86630cbe0cfc0df858107421afe1c485470a7e138c1c7838d0d42199633286b38b22163c02846658cc6199c2c588990f7e181c33246a194aa132c59f469f94aa0aac59f468d838a05b233dc9d50cc6197c2a885470b060f7c59b83af0d1919e6300892c8cd72a242a38335068200b407b8a2f0cc6197c33c8ac90b0219ec1e48ac1159614fc19f832d00d6074456882c709c6132c335865d00a2199c13c858f00de24f2349c4cb071d19e6016867b000200d4565833f066a159c0df89bd0aa2151c56083df075e0d7433c83650d1b0134331865f0d1a24aa33cc679158d1a362c5887d0ad624b233dc02d157a15442a3833f06760cd419689bd006a2b041ed83ab009a2b2c5438acf0c8201ac56846798cc6197c2c08ac9009a0cfc1968acb0b3e16440e8889e8cd7190456746538a4619422f8c41709fe15522d3c65b0b4d13e62e485070c7103e608e80f8885f024421d41d785be18b20eac11307f6042629b8679021105960b2872f03ae1d420b2c1e303aa22ba013c65d0cbe0d042a6833b004e033c3c440278cba197c2a8833f0682009c045875702ca1dca013c65f0cba10bc01686c11012009c003442f82ca002427c402782ca009c32f865d0a9a151c19d833508de2554217809b012e23343c489a7048110be32f865d004e15340b2854708de2554330897306760cd44fd89eb0b72111c46688e713e509f62a88547067e0cd40df83df0be1059632f865d0cc225cc02883410a8e0cd413e89270aae059483480f7085e20220b2c1650ca609f4013854d0a8e0244234835e82cb00340b2465384fa014432f865d0cc225cc49385570ca643345544653949a2b7432f865d12320aa4596806b155109f632f865d067e0cec13e816310d509f60b2800d004e197c32e866112e601441a085510a8e0cfc19d8335029204ec09c90e30f121df43ab808b00a641a41b088e72171059632f865d0cc225cc028833f06760594435855904f913e6013865f0cba0d042a6854706760cd412380cf09f211bc466878913f602644aa427d804e2c9c53b865f0cba0cec19a865282b309f40ac465393ea091c11488cc89f3009c32f865d0cc225cc2a6854706760cd4123846f119a16e44aa44c3966229e411489f6880b1bb41ddc6e10cf50d260f1840d0101009e1a08547066a03d432e865f0cd62334330897300a20d042a8854d067e0cec01380cf070e1e24493855713ea0d244d280570056030c016886b142605940478131000d0d2632f865d0a9a151c233834912a9009e32e865f0cd6233421683bb124e014432f865d0cc225cc2ab8b15068215442a685470a7e0cfc19d80cf134a1e24015802710d61d5c0b288bf011604c482a83cb1602137c52684c712d50eee21683450cba197c33588cd101204542d9866112e6014432983410a9a151c29f833b019e1e2402b827f093a00e4005868d1276415420284f9117e21ac2ac8b150bea1bbc37886ff0de61b1436d83bb0a6e29341c484c309be25aa346c6610cbe435a335c6610cbe085c2e6434993ea2bcc2248b1481df13ec077813f0c5d0b0e24280b8827f1c14055c6e10d2501fe2a8854d0b11015e02b85b30cc2197c32e854706820cfc19d8335065a03dc03e82c30cd60b1c16288ad0b9a172c0ae8205041210f402580070d1a01fc0b981c307420d642b380ab06922aa4217813f0f8502ae02886610cbe197432988690f5e21ac421811509f60b7c0eb80ab0c5e2b9c359434980a2198432e85590ab6201c459834901c604fc4f1468d8aa2151c52c866d07020134338c35907c519b62a38335068203dc02886610cba1b0c34f8b228cd70144035866b07d7198c32f858307d519ae0358aa900a201ac33082c30a8e0cd41a080f70cba0cfc19d832d21b226ec84880e30d3d0fae5588aa90b3e2aba161c2c300d628aa161c07d066a0cb416288ad0586013403f90c307022942161c32d066a01f416280570cc2197c1d085cd0b96082421e800706b20d4451d427984f220043f180d70f4109e6346882d01a6244a03ec3eb219219ac2a38335068203dc02b80510cc2197c32e855102fa17342e590d9041601f445681a707be1a84026856908aa20244b580d5123101f62a38335068203dc2a8833f00fe0f6c85a83590586269c045807d04f21f4c217466b8a8e14fc271805709c20ffc1c986610cbe15442a685cb085a10ac2c4c38706d50d261a489c2885f272c52680e313e90ffe1fa839a87d7151c19a834101ee) (ReplayFast.packedGroup 6 0xd7c1b386ef08aa2ba45008a6113a60aa407187da88ab198432e86410bb625a2216c65f009601c430188ee819701b403880cb04b229842658b0c8197279456d40b1865a0cec1338335167e2ac459d8ae504b20b1452a82a900e101f60328b07011a0244058804d041601f2058c53f0a9a122432e8ab914562ac455b8a0b0dd22a8a03ec3350682151c07a8091011a02c4583865d0196115403e8b2d16521ad4526407d960e0234048845506760cb4136820f0a7e1534244842d00fa2d1c50f86df164101f619d832d011a09b4107804d02fa0cd41a0854701ea02c432e84c30b3e19b447f807d14a22ccc35ac64104f101f6048804d02fa06a403e8641163e1a3e4488a808cdb25b40d2812f1666190433644c38cc6197c02889630c062432216cb07011a024422a804d02fa198432f854d0a8e130c2d985cb21b2119c1a2873500da1a3c320842d09922982261c09111fe25b439644558a7e15342448b3f1676417450c8b1908ee1152065c0910a7e15340468489160e198432f865d0412173437e80cb165a2ca45268a130dd22c52065cb070122197c33082090b9a1bf42a6854708d20d04046833b019602c4001804d098605cc03d807306ca0d7c397872d0d6a167c3a88b368d6b198c330896112961e1446280990d691d4632e8af516662cc44fb84510c82253a396c7350a9a151c23486630cbe1cb42cf80510c8218045008b1f1682112c4a8472f8cc6197c23285808987197c33085cd0dfa14fc2a6848906760cb41368663067e04f40ae872f0986167c02888eb10ba255c2ee89aa8987198c32f85830cc21734261871f11711cbe397873594ca2c842638b128e5f198c32f85830e5a167c02886410c0226ac432472d94a2132458b471f8cc6197c2c181dd142d1bf62a6854708d2198459d905d164a27e458c8b39089617a44a646f58c461832378c1730b051bbe32f865d08aa01b4485860112111ba632084c908ee257236fc25f08ee23a2338c5510a8e19c2366c6410c1d1b26265839088ab197c32e8455120d1b0614a82028d7f198c330891f12c2157442e46a195722cb433c8aeb04ae287a33ec18902dd019632e865f00ca185c2598619052a01342a3853f067e0cb40e8867d00d628ac35084df07ea1ace4f4807a8d43197432f806b0c2e12cc26d809115362b1434fc04d000e0d042a8854d0a7e0cb403d810f090a10dc1b58357070d19f61968335058119ee33d8a0b0cfa096c545466b8cc2197402887d30cd6156c49246658cca2ca2032c33f065a0744032868d809a0d042a8833f07ea0e7c1cd807700f641b4003804f011519e633186610cf223c446e855911bd19ee33e825904be283233cc6630cc221244258557108919ae330865d0fa621a2333c6410b3519965928a1315ba190439a458d88ee10a2216cb41163e10b457d445592b6180c4ae4381852a05c2115caaf1666096456f40718cbe012c46a860111ad01b63038605004d019e004813880cb151c29f833f066a0cb416384e300e201945688acb03a2163456740658a8e14fc2718335065a0b1c32f80651626290c15588f500da019a032c6630cbe0e0411585470a7e138c19a832d058e198c19f81d100ce01943208b33165229842cf82ab08a9163632080668457198c32f822b166e0e062c1818102d908ae59f8335065a0b1c331833f04562cb40e8859f113108ae59f8a650a8e14fc27186630cc20d0419f832d165a07445a3859f114e014445580d70bae176440c88a5112a02d408740f7855605c2038c07115a22b0451784cb15961acc1c84071838a0cd419682c70cc6197c07b80710b02160c1d090a30d7d03de58281c9153501c62a3853f09c60cd419682c70cc608ac03880f7070207241f58a2b08ab132c48643818cc6197c59786a110ea24342b5891084fb002c1ae422b830201c40b780f78d3e0aac0e48a2a80e32cfc0e48ab880cf197401388a90c0a2272032c65f167e1a7c036404d806619ac331865f0cba0d042a3853f066a0cb40268065005a00d403780f7138e290c54d806b058e138c589807104f20aac2c18b030322019a038c035006606040268065148619ac3408b1280cf1b0c300887880cb0f94019866b0002198c32f85510a8e0e24016806700de01c41b2822b0b060f7c032835d00d62a4c4dd8aaf07d60eac0c88880845700cc331865f067e0cd40df858107420e32032c3890a8e0cd41a080f704fa15441ef86630cbe14fc19682c709c60e04032858d08aa1cdc3eb88fb045623f222ac38908aa132c360458d8cc6197c3644065870215441c4854707be197c0b480651142180c36f43818712151c29f84e30cbe0e0422a86c109961b0a1c0c3890a8e14fc271855107be1ba436f40658712115415586c0809b00cc33586630cbe1974026802d006a271c1c08583160606440324381806619ac32f865d0302019637a8035160a151c19a8341005a03dc019866b067e0cb416381d114862c4c15585470a7e138c0328641161901b644b86011135019632e80510cce163c481404d8cbe1974346802d009a01ac30c8617052a12cc1c78547066a0d0407b8033067e0cb40e886630cbe160c03280330cd605bc0368381072221b42c589cd00821efa1c0c6630b22163449f87ef0ade220a036c6630cbe160c1c08aae80cb273c1d78b2e809b151c19a8341005a)) (q (ReplayFast.packedGroup 6 0x3409e42ff87520d320a8cf81067617fc0c586a102da05bc83e86a50cf639ac512812d05fe09c416682af0d520cb40a881288d4b0a5412484771e8e37bc351c08d04291a5e34b8f428d43062c19d816f052a04c40c5816f052a11dc6f7868f1e8d1a7e26383908d37085c096469788ee37ac347c08d025a1a3610b82128cf7131c214433b9f020cec0c5816f03f604b20f0c1e10d4919e617e90be81df045407741d78cae075a2fac6590be917ce32c85f281db045407640eb822a03aa323c6550c8d192632a8648810b0464042408182320202064c1170191031608b80c4818f045c063462b8cae18aa317c6570c5d18a632b86288c5b195c31646738d7a1aba338c6e10d2d19be37586ca8cdb1bac351464b8de6192a335c6f30da5199637986ce8cc71bfc36a46618dfe1b1232fc6ff0d55005e38580168a6f1b8c29b465d8dba14da329c6db0a6d194636c85368c9f1b5c29b43238d720c8a326c6b70645005e33780168c9719cc00b410582260412083c113020d020e08c80828c7b197432944f98cbe13e231dc661213118e6006835e869304641a446378cb6433a2fec00920f517ee32f908c847f0a2411f408b8242022a079c11d01e503c608e80f0821f046c08745af8cc616ba2d6c6630b5916ae33185aa8bf3196c82940cf823e033a2fbc65f0c79173e32e86508aa319842fe454d8cc217ea2a3c6610bf114fe33085f689bb197432744c38cba193223cc65d0c95119632f863a88ab197c31c442d8cbe18da035c02f00d50bae28182ea87d700dc1cf43418de61a6a19fc6210c390cee10182a51cdd0cd6191853721521aea098c5e5085218fc259861e80ff04c47fc807f1dee062c0b6407f9dee062c03f432d8d620c8a098c1311e420964196814702da04940ff432d83ba412a115c3230d7a1aea0eec14d14ea05a4094413194ea0a940658e5881eb004c5e340cb831602c60b6807f828204a203ec14d00e3062c094406d88e210a2035c1a902f90196019807a80af0f2c1cd40518bd2178a026c18b02dd012e10f812c804f019432f865d004e186415f806b15160a54330865f0402085c2e68ab30446278a013c04d0a8e14fc0368027103e001c0258051086e10ec02b836b07ea138a02bc36506ae01fa028c32d0676099c1b384850cf61a8433c8664809701342a3853f00960fd4270839e8097207c2a3853f09ba198419a832d058a012c5a38b2915d2298422a84c30552243c2ac884e80970cd419682c50a8e14fc26e833b04ce012c55c8b2d14ca2c845898aeb098e096407a404b865a0cec1338455085a11e4038807c804f01b4032804d0aa215342a3853f06760cb401380cb09c601440258ab9103e0fd434680070736015c0268007165a198c32f83410aa2151c29f832d042a05cc2c180b1021e287c03a825f009e19e41aa83e280a3009c2a3853f00ca01b42718131019601342a8854d06760cb455b881f07ea1a34003839b00a2015e1368485086e0dac1ac838680a32ca4331865f068214fc196821502e6160c4d58b330162167c0878a1d1092203c05490e30ed9012e09880270a8e14fc032806d09c6032c320804d0a9a151c19d832d07ea1a34003839b009609b4242843706d60d64863805708dd012e0288215009605cc1f580b104be1c7c2cf8a12826301b401380cb009a151c29f833b065a001c27183f50d1a0e6c1d0813104da121421b836b06b20db41a68af68263013400380650cc6197c10a81730b0602c41158367218e19c421b40b18682153419d8485019e02ea013c06d009a0cec196802708760d9c242800704da0854108813103ba2ae45968b470162287a0eec43b06ce1214115833b065a09b40268369073e019419f8b2914c22c3450e869f0cf2132c0b986bf0b3e077219fc641009619ac554825f142504c619f833b02620572115c33b065a09b45588b3b164a286440f80b184be19e2013c04d04160194036804d0cc20cfc19d8335065a009c55c8b2d168e29945908b13103e131c003807d00e203d4115820502fa04cc541814d10be173c058422b8cc2197c2e68b430bd2231c5698966804f198432f8455004e2ca455b8b1f161a207c03e8465168208ac14a8603098621842ac896688cb22b4347422b8cc6197c37a88551665009e115864100da019422a881f004e01f458a40278c82013432e881f000e01f44318aa908ca009c102817d026629dc0a589a4804f197401386610cbe17344648ad3164d11963208215052a183a22ac45521b6292222ac4c9098a290a115cb3f15622c1458c84c516322c9437e88ad112229f207ac6630cc223b44758559108d01f6330865d00a225a42ac886280e3198c33085dd0bb225644b0885f06ce156c490406d80ca013419a832d00fa01b4836807107ea0e6c03a82c508ca05f2065c5470a7e1382058c5e9168501c62a3853f09c501b6026820b065a0cec13383350162023c162867b00da032c55c406d80e201b421640cb802a287a058c0b10cba0cd419682c501962ae45458a2b156e2a8c15486410992244a065c335065a0b14058833b04ce198c33080cb165a2d1c5328b2116262bac2638259009623b4475858b0aae23941b288da819701340be832d0676099c00186630cc2197c1a085510a9a151c19a80cb098610b423c859f045603d42c0896d035208f41ed85cd08d2) (q (ReplayFast.packedGroup 6 0x3af47508bb305ff0ddc17f4881875e0ea46648ea1001200b4003867b109211dc43fcfd7011a386242fc56702a2217c03e487d827a084c0c086e690f70a240b148798c7210f41c6842507ca21b6238836a90d708dc108485f8e5e212e0098bb2903311dc17c4803847204ea3e9c3af0752329c34bc00920bd165e22886ae83bb15b42cb40f588be1a5a044c091042901fe4018dd480fb01fc0ee807d011203d41c6838f096620640b886bd052a1f4c2c58ed9109610ec23884850bca092412f8259042a373240cc38f0966072440c886b1da503d6044807d03ba0ea476981c902da15b42cb83e91dfa0ea45388a730d5a17b42af837b1781022603e81dd0112217c35e80f51db1217e03e808902da064403f81dd0ada165c2ca83e90caa217c436884b811e024400a884a90db07748348c9b03ba41a44d9834500fa1ab42f688470ac1217e03f81dd103221b2044c07d00fe07740e281c914da29a440c886d071a0e3c3dc83e50966064421c8c9308b6115c837808910bd21b61d79069192501fe0ee807f1dae077403f878780262f120eec07d03ba062c0b687b9075207247a986dd17ad0776436807d031605b40e4816f03ba023c0488787002221ce5d182a517a9201e4038e6a83bb062c0b687b9075e07240ee486d80fa062c0b681c900fe1a82435c43910d310f435748658a0e17da031c0630002017a430c439086e11f426b485f89ae1554240843a90ab14a42e748538c3a186418a863c90a3187c30b82e70bed213617685f684df0244109426b84de0c9c135484b9b5e3734424c2591179211e0a78b4e908b0a5453a4843871e12cc21c883b887a0d4240cc08f01222064724481f84b6080a40ccdc91da217e612d88bc80fb17e403e880f80262f2a2fcc07d1db916ee22f836080fb17fc0c5807d07520e3c2bb8575069a0d44096812909d20b642dd85f88f7f11c421d476d80162d8234bc80f0871135e26884d70aa9077683487be80fb07741b38697103e01f43b6481380222f5a404c61d0bee0c942e7407d83160df403e8c3a900f0a947a146a19eda1b745ed41dd831605b434b8807103e0e840ee881906d620241b690c5102610f4350481f9eae01f480c481988be204e21b880f80060d820eec3e506ca0e44259843b000602441ae81dc8d431a846cc480998921b7482641dd9fae3d5c0ee9018900f01fc7b8807d2079200e0088bc68f87167c2b146c59d46112c68642f98896109213ac25b0d890896263842680ff1f0c03f822504ea0be40e486bd071e131c72a47c3844a01fc13a82f90f420ea45388a7308e611d43568efc874b004c5e042f99e020ea41c784c71cb109d617c822580fe089476983a90f85089603f818b04ea05b43dc818b02da0ea454683a5075a05bc0e381cb20fa1fbc4018d3b084a04b42208225059a0cd2401c3a9151a1fbc239868f8d5a3d4a13ac56702a101fe13a82f90d1e01fa35ec59f0b2a0e3c0b885710c7e12cc14a86bc8fe309fc19a468f8d1e072433d8171052a1e841c784b30fa6167c72a47d38ae21654310863f0c351e860e4816d0ada1e842cb47c98bba1652347c1c90d1e167c07a468f88e2165c2ca83e50bae0dac009836d0abe2f1a03fc07f05f219ec72c407f85f2159c23b8dd900fe02343559069193d0df60a5812885f30be433d818b02da072403e8ebc85f3062c0b7829502da07242b3847700fe01f43478e3a84eb09d476e87c9068a3b6476e87ef14d6299c2cf86450fa60be43568185031e0e341c783e7096a0df23f7c4bf07d20e423e9c5ed0abe125421247c994d6299c1a2847308ea3b643e186ad8b3e0be43228185031e1ab23e1c38f098e3922356c3ad0d5919160e586450b290be62cf816f02da15cc2ba82f9038e13dc16986ad874a0df619a865d0bde049c2af856102ae0df213ac2750cf61ab23dfccad0dba2d423dcc38d0b1e15d23b6c3a1075e0d740058cb084eb1aac34b818b02da05bc17c856702a2071c13a469783161db213ac295031641f423a84730bfe0e841d683a50f721b745528697025a04a414b82748f7341f45ee899116a2167c328827d0ae62b9c1b682d30c5617a42af46ad9cd61b745d146718ce21ab212ec25d049e0cd2337c66f0cb91e861c584288dcb0ea41c645f98bf218ac57386e484eb09d419a4789898e39923c3cde3054a36c23c2c36d087a0d7a3bec63f0c311dde14a824904291dce14a820e8edb1d44259838e8ecb062c096475585da17ea3a8c16f0aee1cd614a833e8e5f0034396c4c70e3f0e3c213870b874210f41b046fd801a060437e86ff829204e237ec3a10ada0d741b685628de700341d0836106ba10f41b686a08ddf17a42e046eb8c4215da374c2b704251b8e00686a48dc30ea436fc4c7071d143e11181fe85e7143c17980f88dbb062c36a46db842e174236cc3a90daf11241a846d582a604a2369c16f025a1a3614a868c8d9f087c0ff46cb88921092362c22103fd05460a88f808d4b0a9435c415182a239bc263838f084e0e841d783a9087a32c43528f568d7f0b8c0df45a58b4a06142ba41d58606075235ec6210c351aee2f683348d7308040b786b7842e1ad60c0813c8d5706441d786ab02de0e3c310829509661872358c5e908961702357c3a906a11aae0c883af0aed1a9600483608d4317a42de85690abd05460a88edc8677) (ReplayFast.packedGroup 6 0x249e26d839c924b0c34292810e924708dc10741e9811607a48414921806a0e7248fc4a30aa1125e24f849692370a442a6427185ee09c4858491989f62b9c83f90a50c5a03b4155819a922f0f241cd491585e215fc232491389620a4c067490b894212bc05d4909846a083a066c4b10199241e1eb827c917f00bc0bd830b02f9218627f85050871009e01388be8be3009c43044d7804e135a2aac0270be10d0e01390ac8597009c2aa42c9804e0d0a122c2c9064a0b2a121c245065e090a481c5af0b5607ac480c1a102f522760e4889c91eb23d441b48ff83021f2247ec0d30fc1226e44d889d0c02225a47dc3a10aed1bfe2b186ff0ae92056259820a90231f9441780d111f11e2e3c5881501aa2042215c42b09bd23de006813891eb244406887fe91e7156c09448f18426060434d48ef87ea23b601a807a905b180441648eb806e05f2474c03702fd015e018805680cf069403348e784b6178a472c6410bbd2376153817091b708a409548d78492085c10848cb87ea21e2463c181025122e62238424914f06a4017817a91172b9c3284883854e080a43ec5e90c8217821dfc661077d21e601883d1073521960c4812890ab0a1c2a844a58a8614ec25584a521751fbe27e84e28fa700341ae428f851e033a3e4c59f0ae91e860098789802a2e4237ec63f0b251aee2f485608d5b01ec03a864583d2022a321c013182117b60098ba8831f2f5c0088de482a305440c7864500fa17b41d486fd0d7a05b40b88eb11eda064415288b919a63fac0168007011a005471745eda01a2bc45778f510b3e07242ca86bd0c861ab42f686ba8dfb07247b686f385fe2f6a35dc561029e3042347c08d042519160a8818f00fa191434786bb00121bca35dc1c902e20a540b6818100fa04e409e8149028e092435d838f0d7a131c746885504291aee0e4816d0ada1f243d0468f8d761fbc263867b071e11cc1d48a8d15221a3a35dce650db2341a322c64503922124450816d1132085c0c081910292004c09a80091699191637e86450f12000c00486ba8f13060409c813d0d4a052410b8e6b03fe08042cf856102d217642ca46fd8dca1e241c846f38392004c0b6819116921b645ab46bb8fa60e343228191119632b2322c7ef02da41f43dc83a907162a347a9842908e61ab2308d071027117be0088bda8b4b00b465543ad805a32020c7c15100fa00342d286bb075a06040c28191031e04f409c81490c221bcc2cf86fd0ac21af43228571071a0e3c32c85ef0bda05a427683e907ce0cd4089811501b22912379c883002a3db2308c72f0c22215437987c290ab3a3404682371b7a206668988191d7d1bce1b68878875b1aec2d2815100fa00342ff907d02de05b40e481cb038e1ee41d083ad06c20d7421e836d0c223db42cf87c30de6157c2b981490bde0b4c315813b0e0e085c1158115014627c2308c00d07420d741b68361087a1cbc212842708ee0e2c30888079d1a02346de46bb8b4a054403e800d000e1aec0c08191027a04e40a4802d100e1cbc6698cc30b3e158411b85e919b1201e6428c8b046e167c2b085e9191d1aee03e800d000e16940a8816d0f720ebc01686bb0e5e334c66186f3111608dc66c46bb990a322c44586f3046e323a2d2c15100fa00340fc86bb0302169409e8217040207fc12c88068d7701f40a885ff001a05b43dc83a106ba0db41b0843d075a071c0e4816f053a0a5c83e86a50d763ac4522859f0de6157c2b985ef0f7f18ac3a8cae721611aee0fc8425084e0e2c30888068d5711dc21246118b3e157c2eb85928b4b00340c086fd027a1af410b816904010a861d488428533004c60b4251832205ba0a8c15100fa23943558251001200345b082ff1991094603e815111ca1aac2b3825102de060409e821705320a841c784b30b4a0244374887d0c2210ec43282bb10a9169646e8fd705fe301a289c08f1c190a861d487bf0dfa15bc43e889f20410a6603e86b904a301f40a888e50ace0a54463861115c22b8c748829905421efc2d2838d071e12cc28984bd11ae187c30e87511ff618fc31081810ae204f42d188a7087210cc04784711c1a17942ef82510d751efe1d488da8c23024443e826f042a213412488530c7e18443df85e491b70e847eb86f306c2117c7fd48c7852a01f40a888e503f20a9446d838f096618743a88181027a04e410b8289118e229c21c808f03fe096c6e048db8752236c75048e591ca00243558cde91cb1aac66f8ebd0d4a3fdc048905e91bb237404780911c1a237e00a8f4691bb10e421e845f0dde41a467248db87421bcc1b0845f1d8d23660c0813d042e0e842b78361087a170a46bc5e90c3e187431f86210bbe16f4238843d08651bfe0c086fe90cb185c4328438919b1ad40b748cb994e0bfc5a8487d812221f2464c1ed037d231e1768240918b043c03d48bf85d207941a148bd8c42227a45cc00919a62d6c17f8cc6909b187c30c8501109922b65248a47068522ae0169064914f172430e48a5888e170a450c25903fd227e2f485be913309640a34895875e0ea465f4893888e351a448c3af0752329a374c2330dd1223e0f885b090fb08dc43e488d80263002445c00d10f9220e0068cd31c5e220c046906891073ac43528fea82a305447b88881802630c242fd09f0c91054603e856702a2217c440838f098e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff413c85150a6e09fc090872114d600640e1c689045a29f20acc11b025e154c19e865b02b105d620681598b62209a097c3330a921ff437c811d0192034c53887dd0ffa195430d8101966a2cf42cf8b2a819303242a9833d14f2047c064877514e6243c24e827f025e04743ed81210e76046c412833902220cf40f1840d0202031416b82db01ca039c460887511c60094855884e8203047c3ba81210e76046c41280fd06060c04470889711aa03fe01289ab109d0316062840d03c60cd419180e907760d22062c1e3020203fc19183bb0d0e0312097c0c90aa60cf432d8a788193046c36182fb01a2032424e85b68193046c17d80d102421c8c3618339066604bc406802503be09ec5388833081a29cc41a85590192238c04280950cee206c85383410bea05642d98174819309ec0ef802502360474199833d007200ec071878b0192070c34281230d3a0562097c11b05f60344361812f04fe16de5398834825f046c08e812f055b0bf411fc7fd04f104be17d80d10242046c3918553067a04bc0f185b1106504be17d80d110be046c16886550a9e04441158707055a206c0978835123616cc2e287690c5620da097c2fb01a2046c156881b0d860484391811110be0b44056820714e220cc19686a904561c1c1998549025e17dc2e4823f10610ab608882fb01a2217c16880ad040e1b0c04a87ff019108fe04b8019019104be17d82d101a2195408d811d06660cf43b4883703ae18ac2db856b0b66206c3c5823f025e07e40dd8167055929f606480e30109217e08d865b14e220ca3ffc2fb02360344361812100321c8a17dc2fb0ffb150419585ce85f7047417d87ff0a920ccc37cc61f08c90bee08d811d0f320bec36182d314e61ff413f849d067e195c08e81210e3a046c3cc86550a8204442a9833d06562cd426e82790a3a1be42d887fb03c6167c42f46f9823604743cc851d0cae048438e811114e21fec0f1840d04560cd437c86250be929ce2a783390aa119562a0832b0bfe137432a4a6b8242046c39081e3104d1f7e08d811d1052034c3ef48fd8236047447e47678236047408f875f01a61d9a062c34901c60312447c7fd01a220d23b4c0d109f620da361c11b023a047c3b480d10ec519562a483330bfe1194090811b023a154c13c8a6b14ce1cec32a81db03c61b0c447890c8cab04743ed8549066617fc232891109f60b7c08d88250a3a0c1c32a8553067a29dc5398a798b622432539c111023e1dd4090873b0a9e0ce42068335093a29ca53bc11f0eea153c19c827f14e715444874a718aa60cf42d84a6d867a0cac0e84a6b82360474303860311e9299e08d811d0c0223f647e882a94cb048408e8333067a06ec0e1802f0016016a530ca3f135e0ebc5274a598796002c02b839d06860d7252ac28104d9294604d8350949b12cc1cf4a4983ca070a523c503217929165228d3108923c0a522c44708963492521c2b5042600140be4a3b851612ac06740b5816a14ac0874a37891e146429b45c7851a171c2a64a2f83de022a515c46108c60b2a511c3c90739287e1ce840f073d2876318861c9433104c2d74a17836a26cc1eb892d8b0a24b42c34a13846e174a506c1cf039a0b22505c5cb051a174a501c213050208522c4c53b0a7a1622500c21f13f704b410089f983020a540be4935861204f449a813a93ef05fc30f81cf0b9d27d61c2835e8a4f103c430843b0a4e10e24f9c9170a420e724f8c63113d7187430c83190c7919c617d82b10ce2041a4f4c1d100e527960ca812893c7048408e800900b502de19c811b0656047c13380b693bf08dc09d49db8892109a4eac121023601d24e9c121023627461fa8074939f087c10042c38236047c04782c2939b188c2bb410581d6041434a868a9397081405b49c9830204b24e3c3e500e925ee009897a9387048408d81c500e526f622889ba80430284010834e93770ddc1a749b3801206d409e442b89fa147c21541c1899210a20dec1bd066207024d8c2810275169e0f1840d0b4d238613f849d018e238404149ad87460e9c32949ab8506079c0b1427d8992109a0d9c3cb04f906c60d981ad059106ae0d581b1059126a617684f887ff00d41ff49a7805e06940be49a5885a17dc29c85010b9e187a4d1c50108c9262e20b8a8507c5261e23285d2917f069445f497f882624ac0bd819f034e16c24b8c1a70b0922fe0bd817d117e254248ac50b12291856291861509b925be18c830f11d125b6188830911d125ae18c894092b7003401b8955027a04e40be82e112b5245648a846505ce05f24b3c03707c225960068361073a1f4c253852109fa104416545558a3e15524b1c3ab0699255e0d3858692a300240d2806712a2255c09e4961898a0e424afc88b0c552576262842692b305f40bd8139027a2554170895892af0b844ab495b91d605ec4acc30b12af079c16440f98a1a03e2284c50901f1255609e82890271254e1bb834c92a306940048067051204f24a7c41d0b5d25360d1894b806605f21f0c03707350f761f0854507b9250629685ce927f136c21d45558942155249ec3db0b09017e0d4806b00be24ee17290bc92730f1c1c282ca926b0a0c498493382fe05ec498c1ed05c60b22497ca2701c6277a496c00d05da15e427c83609257104c0f585ae9253161c2c184190b5d149e24f85270595) (ReplayFast.packedGroup 6 0x5d2074c1210236010406280d10e460b4402d8567023a101c2068811068215e42be82770f1600ec48c40e58c9a0cd433480e90101031608f877514e6063424e865914ee0394090873b023620940208111012a24340f1840d018a03f4181830111c2225c07f8164863b09fc07342d7893a039e539818c81cb010402d831d063e0b6c07382d701ca0b7c43a88c1122215ec48684bb02421cec206811f0eea153c4718499093a24142e3818c8977048439d811f00321dd224dc62f080e222a1ecc1e3081a16a21dec57914cd0d26328866107790d0608d811d0ff60344419418d8082063448742778082046c08e88f4833b069c0bc418d8236047444741658082046c08e88d5103a034c3e54107831204b2020c107008104be33987068083046c0208a2d024200cc4e38041145a00cc5318a5d14a605fc0e28666808304bc53185410666152419584dd008211540ce8a5314ba19040c6889b0c0a22d2097ca630666152432a804108aa05940978a570a9e0ce452e854d0682181413b8968868329744b982778bd2292a0b2c1c502e101060208a6302ca06760c6812f1151063652981c9144d05960b38a6c812b154c19e85ae8083010404a8a63025f294c3208a5c812b289c0b3833d0656294c0e8889c8083289c531804102ce25dc19c8333067a0cac151829b0c0e025445684b70982294c0e881c9023e1dc42a78339024204442a9833d0b5e22bc0b2840d025e1544459409594c61814303809514660ccc1ef8a2702ce0cf41958a5303a2072445a412f893a1fc2082c6410bc90256531809502030a9c0b740c980620f441ce409594c60a9c020805b0ace06040ed8101012a26bc1e88a3f0976276406482db01da1a4433689cf0339032608e89d903f2298c19c83330fc618043f08341144208f410f87c4812b046c08e810103b6016c4bb8111023e00e40c4818d007628843af87e30f1e147418386010fc20d2451f809507b217243e2827701920cb2080c1810242047403189af007e00ec3eb409586560ccc19c833d115a153c08e854907a20f244d78a390076119c4ec84490fb10106199854914c6048424d812f0082016c2a78339067a0cac080809514660f7c10988ad000a13144ec8a3f073a288c2bf8a3908ce112439540958242046c08e811f054e1c8438787190e7e1cc428b84ef060e025416b81050152080a080c333023a298c090849b025e047c27c855914660a9c387871902021ce22acc217066615245318121093604bc22a8041046e04b4510449b823a298c0908333023e1c74389873b0e9e180c3a6849b09f204043a3449b823e0484389811d0e3a1ccc04a89d88083060408e8a6300b60ce40908333067a0cac0978041144206244d7806307a228fc26288ad13b20f7c519823d054e087c39843df812209bc27c843880830ccc2a4811d14c60484097845503020d044d783df093601042da86070e31126e39b86070e890f7e02d8349147e0f2408e8a3913b20484097854f0a92047c1ef84670b9209bc51982a70e1e1c6404a873087bf0ce40908333067a0cac1ec88ad08921ce4303874887b310cc21c800506d20e7a1a4c3390666154c2a4833d06560e2426283db115a003422f843306ce0d7a1a0c05b06660474531833902420cf41958063136600241e884f900b228fc00284c5087222b2097c12f0c0a180439f412f8e7a181c3ab41078ffa187a064c695020d016e064812f00b628fc01a815987420e7202dc3a1149e048408e83890752298451c800b005a016a097c11d0192293c0ac8a2d024204bc0c0818b032228844d78009005a0162097c0c90aa615240978349147e0d041ef434981920564516816d006a270a097c0c902b228b40978921147d04be1c6812f02d9056624d83d9023a03242ac834902420ccc2a4818100c626bc2fe803b0fca1f5c0ac85ff0c0a11943f4415982b20f6408e80c90ab20d24090818100c626bc2fe803b0fca145c3eb8a4f032e059c33845fd823a032452783d90242060403189af032e15641a4816702b21cdc3a085170ce2048419985490bfe18142328742893703245278559069217f406485590692293c2bb85ff07b203242ac83490a820cac26e849a8cef0ac4354868a8937126c300860311f119562a0832b09b9186e21e85f5842e174a1ecc11d0192293c2ac83490242154c2a483df07b200bc0058059030217d42feca630dd618722fac5490ab2154c1ec811d07be002c090802f00b2060406485fd144217d4519812d043e27622fac549066617fc23285590aa60f642fa811d07be002c090802f00b2060406485fd144228fc34d833906660cf419585d304de10f44ae88ac8beb04742a985490ab20f7c1ec800b024200bc02c81810192293c1a483330bee295c30e89cd14c517160c0817c8b6f13141c74559806e274a0acc7fd02b10d2651f8a4f024204741d08a610752018c2fe8a6514710d0601689d505f70f941c641598c3e032408d85410656298c0ac817589ba05d43028603107105d6416882482b3046c0648a630a920ccc2328541065620dc415860709ba20f2097c1c50242046c1f280788203025c4ec40c98a820cac2e7811d019204bc06b811b01aa29c43cd86550c3e0402097c1210236154c19e812f0e4205d42a9833d0b6203243b38a730fbe1274088811b023a04bc3c784ef02b2)) (q (ReplayFast.packedGroup 6 0x35606a80a28d0b0f9437e46799f4a3a941528fda8ce7087c3b246718c7e166a330ccff011a35b232ac2a502dd193610b812a8c9305343e14407888e088420346479dea053c7684637829a236a24bc153092d144e2898fee8c2b11245b645b58b6a0d32301c2230141017636a805d069917f60c085e48be7114482145e5857e05f22eccbdb0b9300545ca45c7829a054c5ed45b988a20d422dac8f30ae90c5e18b810e8b5312cc4f7457d898e27ba2b6c9a510a501762b6856280b3016402e850d217915ee29087ee8af300c41e282cb07de0e6a2b7c39f0736147c27f84e08abb0fcc1e24559823a048402c454f8c46170a2a6c243048e0afc14080888a6f0c4401342eb85d6018229ac2a500990f3e18482c8878b0f141e7453387e612042c445278c260b9c22a446f8a7214ec237451d8a8a152c23741b7886e10ec27e846e835f06dc0d782c88a2f060414a88ea8a2b0a5403544f982560d3c2ae85c089df0a9410044e981220842273c2ab20ad139614a826e89bb13f4282839c89770884450449b857e09ba24cc4db124e149c1cf446d86da0d3a235c46d0a8611aa24bc12b0b721592203c3510b8615bc09643df852a07140bf43d98f760e721e7c3cf05950ef62aa839e877714ec2704341873e12cc2134159884e0d442598158863f03840c08060863b003446c40c5822e0312189c03313ed078632c81e0860f145433c41658a0a0592181c03114b10c061fe8a3684e30b34138405f805e017a17ec30b12a10b5e1c18938855b25941cd40ef85be03ba074c40f01d10a4e14189b083d30f244f94161945e07a202dc49d00b5057e0b0833702bd0a3e01a89d084f3147c24b4277832205b20ebc4fb03ad02d618980b484d312a42e34265806a274a11fc4ad123508b60488436819b0a4c06641df861e18520edc4af051d070e11b892304220a5400188cc831b069c09b813d0002000c0bd89ab042105d601b839c82cb119c2a583e282230bc407fc50708c903f611d813681d310441ae40e788be10dc072c00306bd035e15a8a0c81a3023410840a989ce14e427240a783ea286204ac009036a04e2040c3c106ba10441cd405b84fe17ca020c041023a046c11f80a90082020404a80d50236047c08e80d70eb209fc24e81210e2a196402d85670222181c28a82fd014e1e7c27682d30c5a1c1438386c70456101c20681db0f261e6c2be878a814f025417e80810a2a181c054804101aa046c08f811d01ae1d6413f81210e2a196402d85670222029c27587930af215fc3cd878b03c60b3c1ec822b0aae1c343c886490c8e162c2eb879506c61e5a053c05b0082020404a80d501ae034417e85150c0e18fc054811b023e04743ac827f093a048438a865906720444199832b0c9e14dc38486890c8e17642eb878d0f2e039400c80c7014a029a072c11b023e04743ac81210e2a153c2a08489014a006406340d1823a048408d8715080e10343c985790f35029e134861f07bd02560408041014e034c08d811d00b6025450e865504f2145427780a90ece09fc24e86590aa60cf406885af023604843908111104e29ac20680e681a3046c09080190e41029e02080810ece048408e87190032046c08e804100b6025450e865504f202043c7851702421c642d980a90ece09fc24e86590ace044405380d10fba039418f81db0f6615f42bd87d7093623f2072c11d0222048438c811b0f1e145c06887dd060e03a420380e5077a1f5a068c1e3081a03a2053c11b023a1e3c020805b012a287432a8279060e020409087190ece02a432c811109da13ac27480fd11fa1f5c3ec87dd0afe17240f187b30f8a0b5405380c4812b020402080d101a61d9c0ba805b0082020407f80d101a6047427587d709d21f6404a87dd0152159c0b24175823a048400c871882cb048408e8719081a078c2a7854901060eec37686370aae11bc1a987d481ff048408e8081008203440698719012a1f7420681e30a2e02a43b3849d0cb2044429b822d0032020a07ec11d09da13ac47e85790fad03a629b822d01050396090811d0e32159c0888535080e1f5c2be85790f6e23f411587070c5903462a9833d01a2020408d811d0f1e13bc0908721015201043b3827f0cb2016c2b381110ffa09e407480e5080e10342008821104e208c2be857912561e2c47e881705b618b4182875081cb0104040811b023a09e407485150f1e13bc0548767093a196402d856702220ccc2a486c70e0a075c07288fc81d30ccc2a485ff08aa299a073c1c30a6d03462d78a6a8153020402080a901a6046c06a8a73105102a6040804114e6046c08e87df01ae1e72040c08101520474090871d03be1eac19c833d02c5031624e827f04c902a608e8081023e1d8c090871d0032039c08e812101021c74062811b0f32047c3b183390656238405280a904da1f3a062c11d01021f6c090871d00820cf42068401068228643f640818082031407480d10102046c08e82ac81a3048408d8041018a0344391805b023a196c32b8341106e15e42bd882f00c600f44ba40e98242046c02080c501a21c8c0f180950681020602080c50d860b5c02080c50d860c7404040e58c3e1152040c111018a0b4485880e904561c1c32686690242046c02080d10e46016c2b38541023a0cac07280810a6600ec01e878b102215fc13b862d0bfe) (ReplayFast.packedGroup 6 0x10f40c0862106d62554454419983321d6413f866d0f2909fe13f80031ebe3dc41d486af0b3e1f2421e84510ae2060444d8f7284ff1f9c00180150e9a0b441d486af0b3e09fc3e4843d0ae23adc0c0889b8c4204e42e581490bce15823f3c0150e4517667ee85971fe106660cc80b38eb200141fa826507fe0e7c1d084ff069a0db41bb836b0a3e176423f80b30596106c14747e58ace00141a283f504ca0ffc31583eb117e0e8427f834d07c60db4382c53d0a961bee244836a8d8f024c315c00507ea09941ff83eb117e13fc1f1841708360dac059828e8bfb174c2e5844f851a247a0ccc7590332113c1d48345071e132c315808d0d8e17f437d80151eea3ddc0a88f2e8df738dc71c81511bf517f60468005068a1bec00a8f711eee17f43e446fb8ace284441b859f11591b1e6e9866d802a3b5a315c56701263bcc56c8fef1fe63fd4052859f02a222b47ca444f9fba3d7c0468321802a38820ccc759000600140cc8f171ee2411c416886f1f7106660fc8093014a167c22687e50752165c17f86af0f920d342b886e5071e113c1b7865705ba0fa4265862b0df61c0c38280170cda1b1c4168119022a0c8402281988fcb167c0018f070d4a3e9c57e8567000a0d1444d88bf199a0f7417783b90fcd1d6621887590122023c3f288df106d1f963ac808f0fca0b4400a8e6e8fcb000c00287e51c8e37646f786a510de37fa3f2c7e505fe00545f047598eb210c600283f507fe0e7c1d08431119b0d341b6836a913b085c09e83ff0faf06043eb4769855229d23acc091011e1d6444e87688af315e4391489d8122167c0478003113a20d41d486af0ae215d421e8451071e18840c087b30966172c4aa891f0865227604880151e7e1ffe17f8bd48ed31ffc6e64759811e1d643b488cd105e227446a482f9b8a095c73947698b3e023c00186a5105e227446c8df910620ea4357859704b215c421e876903fe17d631085f491b3023c2b38003000a0d1444d886f1bce281c1d488bf07ba0bbc3f38c6e90df29d412c829503fe05fc10b81c510de04ea44ec59f0006096c28781ff042e04f409d818102921f242b980150ac20ea431088af1ecd20be00186a5011e00141a2882f1c56380c1d4889c905f000c352882f002a3ce2417c567000a0d1444d80151ed22ad41d488bf07ba0bbc3f38cb48eb31d643ef87948eb3023c46c875911c220bc4248dc891c3207c15280151d9d1d662cf808f000a23843ac8dc9075229d44fc857491c3207c14a817d030200543e483a91da923666ee80151dc1235612c8db0919b167c001850f03fe085c09e813b030205243e485730ac20ea431085e70b9a3ab2460c2a90d9922d60c0817691670e841ff483b924e0e8426d839f06d220ec21948af8bce1732456c005117e226c39082ef07ba1f9a454c91f0b951f4607187d0913b159c44d8e471436167c45f82ef07ba1f9c63e489b8b5a067c0f5817a912f0ee43e6488f87420f8243acd0b011a33a242fc013172920f6675808d1a4520e6726808d1b5d1e7e3cf80910e7120de28980911c6520d670380911c41031632c80c48ceb0e840ba42d19b82023c75a427f8446114453780a3014211341a889bb0b82170c16884fb04fe0ee4063867501d920ce7da808f1bf920c6797808f1bc120be6e5808f1dd120b61528203028a05c2415c2e104810b9617280f09053005473444f988a208a427c482788a2354a412c2cb09ae1174219482382a61a523f3c0e30fcd208600a8d3e903b0fe41f882ca889b0dcc226834e90370eac1a84817802a350a408c0151ec5203621181508efb18843be47ff802a3b422bcc0151cc515762ae84d909a615e23fec0151a0d1fee00a8d388fe3005479f46eb83021baa3f6c4cd0cc628f452086508fd30a9482b47e5802a3d922aec39f0aba0e723f1c5e908ee239a3f0c3770f851f7e00a8e488fbb00140ac47d9802a3b523ebc3a10f91175621e859f0f86158409583470bce085c2b886210ba91f561bb81530f851f2e00a8f608f2f062c2da469b8f2e024434d47c59c2e02347ea47b79ac2023467947378e6e023c0488dcc8f2f38140478fd08e671ccc04887968f67383c0478ff08f3f382c0478fea8f3b381c0478fdc8f370c3408747999d0e02346db47238e46023c0488db48f2f1ccc0478cf08f2b394c0478dae8f273bec0478dce8f2333bc0478d528f1f33cc0478d748f1b33b40478d3e8f1736340478cf88eeb053434a4771832a03b23b4ce01011e3eea3b3ce9b011e36da3afc3e500f51d66783808f1ba11d5e224834e8e9f3ac40478dbc8e9b3a9c0478db88def045408b809c80b7016c37b80c68e9333ac0478d288e8f363c0478cfa8e8b3acc0478dbe825f04bc15847439a22023c67447418cca114a39fc44704491cf600a8d3c8e77111c35747399fd6023471747379de602346e9473399ee02346b247319fda0234718472b94a20122391cdbb011a3a2a390c721011e024463847219986023463a452f8a5e043a38cc14d10c91c560c890608a1b143407947138892111c330470f98ba0234629470d9ace023467c470987720d42177c0f105ca0bbc0be46c388921b0a37ec449088e368237cc44b210d1bb6799819519451b0e2238d5a8d3b088c277413582c604d234dc08d1c251a5610f812a8d231164219468b8bce159219fc33f0b85))) (q (q (ReplayFast.packedGroup 6 0x1c3249cc18b1381249e38987dc91ab1324452c2ab0d991d666a6808d19dd1d0668381dd092b005443a41dd8eb2005403f875903ba1ff429a849511aa00146a48d41103e10c414a8d3d02fa0ea447f4495802a34da0eec07f03ba1d643fe8535114a1f9c24a8015000a3d7c7ba8f6d103e0ffc14a83a111fe05f224ac3a9071a1abc1c7834d07d20f9c00a84bd092a2a745508f750ca609d43a048a5802a3cba3acc1dd00fe1d0c29a878d068e1e2c35ec7910d0b05342e2c0050b8916d600283a914ea27e42da43479b26023c6804313829a231a0eec07f03ba0c4c29a86e1068e249c0028d511b0605342e2ca75080f0a542e28128868f01fc18986e1080e351469e8d410fba351c2ea815316dd0c4e03f84071a0e346468b8d1302b21abc3ee8d0e860f07fc473843d0d79077603f84071b52346c6a486e11b1201fc6ce8da70fba05660a685d480ff0d1c03f830708921b840ee831302b21f742128ef108ee02346e84313868e01fc18384490dc2077413e81590eb21a1422487570fba10942138a7506da3b9c788847109660a541b583f906251d66370882d0d0b1f7476a434783ba0d1c3ac883c868f0774183807f1a6600146978d2b0b3e1b846938d1f14ea228414a82a9042e34d41a3842709660e7c342861e868f10f42238d310ba2174c2f386210abe0d1c2b8427f9ade023468041dd860e01fc13f86e103ba213600a856b88921f741d8c6ab1ed107762b5807f04fe112418386e10e120ec4002884d084a1f742388351069e0db41b583e503ba22940468df9141e22fc63948a59f26330456a88be83bb07240ee89c0909b1f74375cde7011a3cfa2b5c07f04fe112418386e1076215ac00a87dd0d8f3f8c0468e268ad73d1c7c4808d0d5637ba13fc3b1060e01fc4b2801500fe0c1c1d886e1000a23e43f683b100fe1c4c21e827f000600142b5808d0dd633bc4eb83b9117e1c3a2b5c3b100fe0c1c37088f904fe108c2b383450d8e353213fc07f12720c1c1d889650dc2159c00181c920ae270407b8015052a060448688f9027a085c13f884d0cc218fc452856b0b2909fe001813d046e09fc6b349659a92254423b80a508461b843558429087a111c2598003000a024c69e8d47073a0e8437549519a72023467649398762351400a892b99fa02346b54927800a0fd41ff839f113b0e8436dc4b309731b6c1a643b1860e01fc0018005076212e422487090db21a9421384b306a20e841ce889d10de24160098bec913b2a5c65488bf1e5920564598350897301fc25c83070dc2000c35283b1000a205443788a11aaa22746a8481580fe0c1c37080030d4a108c69e8d370fca159c33547e583f2024a25cc3b1060e12e46a2466b868a18aa25cc003000a1a944378d58876307e4183807f084600143f284490db2024c0528757084a109c2478511096612e423d83510cd60e841d8839d16162c2432947e5860e000c6d386a500fe0c1c37080051b121f943f6c815084d1f9603f844700fe0c1c3708d8908461f946ad827f1f85056600281591e1d0f666e2808d1d290ed622480050db2109c35584b307b223f2183c90500fe0c1c22480050eae1b64212842706da123c238851109660d441b583a107620ed41f2839d1d5e3aa42cf85930c821fb2490ce91011a3702482c07f060e112436c86ff800a109c259835107420e7475543079a0a01fc1838d1b124e248443a86ff08ee0e844828428924f248468783a90dff21d423b8425087a111c37f492180060014436c86f1a0d1bfe00a80031a721bac6a3430780fe345c1838003000a34246838d130392167c85783e507fe0e7c1d084b30dfe1b6e214836d10d90c1e03f8423060e0dcc23b84291a1e34240a884c51a391af62f386da86e700546a4430780fe345c00188751a12341c6878d1303921b944e083a9071e167c35e817107ca0f9c0c084c50b2a1bfc09e836d06e6085c1b588a108e22d141838424918313244604675896619d248dc6210ba51f865ff87e11fbd24662cf86fe922313244f7490f9b8e023474b490d9a0602346b84905896605d21dec26507ea0ef41ff48fd9d1202346dc48f99ac6023467a46eb846e284c375813c9077069409e40b3888e1aaa03fc0b300fe3c4c7b6883b2082000c00280150e722124437883291eb004c4cf48f380262fba088c5d10222173246cc0150e8522b60088be080ff10c403f48a980262e3a03fc0b300fe39ac41dc0150e9d1f2e0088ba280ff024404780b30006001403f87cb07520e341a6838f07ca0db425984cb10760dac24088a91c1600547a148a98d4a22a46f5886f1bf922a600a881f1efe3cc414a83128f971f2c711489b802200545ec483b9c7a00547be407f811e02cc03f47e7802a3dc2059c0b30fce226c479883b10432084399483b800600143528d3f1b2621bc6a947e7816622a43f388f30122023c001800510761e346788d010d4a21bc677483b81221fec0478005002a352412d8871107622b2454c0b31136023c00188a907522364479c7fd0e8523661c6838f07ca12cc26588ad11b2167c37f857106da18841b584810c3a238e30b88e1861e173a46cccfd11ab00546a248ad9a96005468148a98e7a33d244dc0b30fcf1d243acc0151a3d066628583e2816702cc0cc466d84b23ef213fc59f00060fd41ff83a1069a0d443e4857106da) (ReplayFast.packedGroup 6 0xfac1e1892512061bc403d43a7800a27c40bf430780c2029c68f8d491a0e35146a088c1074e351c1838d4a879b174c2e684dd08610e9e22382210ddd0c1e03f8d431a0e18c41838d3d07ea0ffc1f583c3079a13646768265059611fc1b584ad094e172a183c4c7084e186c2bc406183f20184052809281c31aac12d8477060d0186053806101c20e9c10f84ef0b690e9e22484270e9a131c76a40e19cde39cc7248e6b01c21d3473340e1843e11241a884270eae10940ff838b0bba1a542ad859280c3029c03f80611a3e35146a48d431a0e34dc15288c10fba41d421e8d470402085c2e986311a95018600180051a7a35146838d37098e0a941c78391084e1bcc1d083a707d210fc06e80df0caa05c407081d5030201844dc462b874206042c240a78c5600540538815014e1fec471807f1a8518ae0538815014e1fec471807f068a368c68a866b118218ac03f8345000a285472188bf07ea0ffc1f584ff09b20f8c2a584170df519ae03f866b1c7d238e132866c8ff7029c40a87fa91bf18c44718a1c902b112440a4833873e12cc4ed47fb814e01fc3fd8833000a0fd41cf84b311be20cc00189430d4a109c6ae8d591ab610f445088c1042e20dc6af48df9a3634546848259110607fc4a184271a3a085c68c843d106f18c42e94833800634dc3528d068fcb12a42a8430f8c620db425984710c2e28741b5830f1281029e05380a50fc920a63528f2c8fff35246a0847704b61aac3f181ff11ce10f410b85e70ba2351a3f0c4c70b191bfe1d58cae814f01fc0018005014e1bfc2a9903310de3d8a37fc0a70ffe112403f86ff0aa608944148eba8aa7001433687e10aa6240a414c449000600142138757084a21bc25f84b5091e0dbc41946ff88920894224807f0eae10941b6847106a20dac1d083ab1051029e3ff844900fe000c3ab8425084e0db4247847109660d441b58403014e1bfc35285b509923eac7d88f2d04463ecc53a8faf052a287237fc0031d5e39ec37f86b71ccd029e1f284eb07421444001869f098a0eac41488331142085c111813b0292029c44c886d1366160441b8c9090db3a040e48ec2906f18c4647483388f61b4452f8a5b0c9d20a67368c81036a02540538584904335046898d9d109235523ffc07f000600143ff88211b1221bc69e48219042000c00284c70dbe19ec1c8842707420e9c1d583a30a3210fc414886f08f61b444ff89fd0c9d20a60028d430cda278c4db47ff800620a43528d3700261ffa414c0031a3634246838d170d6f228435b89c09043000c002886d1a351ffe0018b6b0d4a2dc23fdc0031a2a1a946ab47e1868a000c002866d034e1f823f3c4df00811f862a485530ab224f228bc21f0a2d1ece0088c2e8f3f2a5c3368ed48f2f00445ef473985ce0b12379c3ab071d1a2e10b868b0ba11abe368847a8cdb000c00281a712b1176626289428ad7131c7b54513875631e2218c4a908cd0ed623f836a83bb37a40468f4082b338ac0468fe680ff01fc21883b480ff0ed404884230cda077403f85130ad600543ce879f0d5e13e40ac87b28ad7024479f87ff1e85144e1da8091084619b446f8512876b15ac00a81dd076a1d342eacf6d07fe0e844a98bda8ad701fc0ee83b50ad61d34336873909f217640468f410baa1eca2eccde91c6a17560a685d5102915ae1da866d03ba1764046856b0fce077400a88211f1117663a68fee8ad71d3441b43b5876a02343fd856b002a3db43798f5e8ad700542b543b580fe1e5c33681dd076a3d047ee8feb0bb2056435743b580fe19b41da86e11e7e3f7c0a687e08ff701fc3cb866d076a07743fd8829106a38bc35784f902b238d2414c3b503ba1b842248e23069e0ddc5c947978f2e005433683b50d8e1b847f7808d1c65208622486aa8ad70ed40ee86e10ad51fee37586e11bd11e5e1da8f710dc23d923a0c8c702ed19b60ee807f043e15e4336808f084601fc1da81dd0a6a087c0ff86950e82053412b88328e83378412d8f388cdb01fc0ee821f0af219b233ac449084e19d41a8466d83ba0ed403f821f0a6a16d60fc8093014a07fc10085b50cda20c22dac44901aa109a2bcc00513f50ed61da85b5084602442bc45b5876a1e5c4148722876b0ed40ee807f043e1d0404785170b691d0603f81dd043e0ed43cb8517043e1fec36d81fe8b6b20843398db2876b0ed421180910af20ed4047842303ba01fc10f87410b6a20bc0ff45b59b6237146dc85b50e9d1d060ee807f10421d02417c25b105d208610f867303fe095c7304741876a023c2118db30e8236e228bc12d0a2e08023fdc2d11cd224e473e4797876a07743a6c4490fb90ed60ee807f076a3a9c75a8e690d5e114475b81591d611b6e12b825b1ee90ed636d81dd08921d3435783b51d5d1d360ee844900fe0d441d083b90752087c0018005014604b40ff80e10302095c0308ca88db7077403f86db0e9a1abc1688e690e9e11440ac8eb68e830ea403f87970e9d1b6e0ee87410db601fc0ee8765800a280236dc1dd0db61d0636c88fc8e6739dc0468db28db70774224807f043e1abc3b28e7a83bb077436d809108461fec39946db83ba20843a086db12ca1d0403f80151a6e25a46a046db87fe0fd41d086db07d525a61ff83a10f2d1d064b287410dc21cf24b2c7410dc2077403f895111f224ac3ee871302b2)) (q (ReplayFast.packedGroup 6 0x18c4218463b80222f522ccc7dd087a1c4c31885d30b960a3431d891f13b90d1e03f88e3060f205c183415d8d8e0c1a053c061014e156c0ae8449068e1664046873d0892109c2648e2d0d5640e239ec061014e156c0ae8449044a0d1a387c6410c111666112827d1fd10d1e030855b014e05742248347011a166475786ab1b7116662cc8427002a131473a459992ba243a1a3c44901260294487895d11f9057603f815d0e9a0d1c47c8d891b16154e264858c868f05742638347002a09fc486892b0d9a0e3c14a83ab00d61c3a1a3c9510b1a35220aecd1d1a36341c43a8d1702b311dc2cc40a78ab6018403f8345000a1d2405384490aa60d1c04685e5057e42140c081e50e7a06a41d382ef08d61124335874f0eb200547118c7302b238a40a680e30bd21e9c3fa829102b91d668628f668e9f1f646e8473d844a1cf21a3c55308920d1c3a7866b1de23f947ef86371e7d1d3e00286310cd63bc47ef8f3f029a1d622a9c4490aa60d1c046866b0e7b20447124705850609b2053c7490ab6018403f874d014e0afc1d387050e9e111c112873c8e0b23e43898224814f156c03f80610e921d3405380050e0a029441e88f912a21c34112814d0e2618c43acc78b02511c1603f80610e921d343ac87050c621fc439f87e11ff91c1603f80610e9a1c141d086df0fe11e2e0c082d08eb301fc03087490e9a381c2638225071e1c4c1d086310e091d36183874d1b451d262ad806100fe00143c5808d0bca0afc0c0874908921e4405383a70eb21f7c86281291ce2053475f47919b7e1aac7624749857e346c43a8d15074e1d223c5c55b00c201fc00284951d1e029c7468e631c9a053446d81291d26060431882d0892b12546834759907243146e1474f9b0e1f846d4474d8fc23612382c5870b0207c44a78a190e0a16ba3a3c3a10b0d156e2ad874d109a1d3400280151a7a1d1c6a4474d8e9a0dce263867b13b611dc1b9474d8ffa1124212801508ee39ca3a4c0b31a311d1e1fa8739949a1632363c0151e890bae06483d1036a0bac4d9463f8a5211e22ccc25f020915e626289da8ab7156c2bc86c7011a166467788151bf1166604680610e8e1ce42cc87dd08921c4c4a881c91382415c07b8181052a1ccc486459991f21bac22489db0392270482b8425069e0d4413e84b303020a54238836d074238b430f858506d618fc2ce83e50b311d1e47e874d10e91ce6495874d1c4d1b1e2bc855b00c21ce43a384490e9a109c3638f931fbe1bac0ac84b30992270482b8fe903020a54399861d1fca18842f485bc8e8f1d3447e47398eb224ac43a88f912a207244e0818120ae03dc14a890d124e1cce318863d943a1864494861b865218f22bcc55b00c2186c04685790cd636c4338c013170d198611b89b28c37018430d8449044a1ccc4908e630392109c25984c502e20d444878295071619c430f4387883e0e1a30dc55b00c215e63ac892b10ea131c4a189510cc207241c789c10742060407b85870c6224322adc06100fe0c1c224855b011a36fc3a682251c49156e18384491d1e1f741a3c2251fc10c1e6b4808d19f501862ad801500c10b460bd81cd125101861838061043e15e416840618ab60b44183806100fe0d1c12c861b014e1e54101850f052a0aa478c83a71e39186e03f806105a20d1c2ad8003000a21bc78a455b85a20c1c3b2807f00c2156c168c61b002a186c03082d111e50f3631883cc8df710f484342d18c360c1c03086fb0eea0b4237dc73920810b46001882d0df61e5435b82d08e7321243a746fb80063c6c3528eb88c37018479783070c36087c2778e688db71144377461b80c2186c76b80611e5e1a1600186a48c37018473445c587a2161a183c307002a171403083070c3601fc3fe86db0d0a3dba35ec1a900d603241e886130b0d1a1610181ff052a0aa41108f77074e3dca30dc07f00c20c1c2e280150ab5171618380610ffa005479785f91ee9156e54f8f6f0cda3b5a1a3cf1b163a19b4822430780c21d0c1a383070e921e343c5882d0d790c1e030807f0e8e1d0c00186a50f22029e471855280c3156c1838765060e0184053861b04b2171428780610ab60c1c224827d014e19ac40a807f1e1a3c2c7888845074d19ae26389da8b8b018405383070c3609642e2850f1cb51716053807f1cae0184183861b089217143ee8e508b8b109c53a84b3098a171230dc4491cba089440a8f0e8ab70c1c03080a70ab6087c4508695029a3b044168fc28ab701fc2ad861b089220b411288151dcd186e12c84491cae392c287842714ea220c72d84b30b8b0a5450e8e5e8ab739744168eec860f0184183855b0c3601fc3358259000a29d40ff85c5052a0aa4110814d02fe366c6cb89f11b3d19ae3428d128c370184183855b00fe368c6ce814d03f200142bc8129044206046d4817d02f60c2c0e689290c621ce22adc61b0cd6156a378c31b0b9d19ae12c807f104229d40ff882d029a0aa410b82211aae04a46af8d5b030218c449485d30b9a0cdc3f2461b8ab620b46ae455b9a36342468b8d130392053444c430780c2029c0098b6c80c30c1c03087650ab514b631888df0a5a185a2adc30708920184053807f1c923b8476d8edd1db2230477182250f3e156c76f85b584461bba2adc345000a18c41d3829511620f32183c7ff060d10c600283f507fe) (q (ReplayFast.packedGroup 6 0x18ec6f140eb992e0ea464c40ab864602ac0754085810a06540c48e80810b32340c58c82805300a404241e38b0207c40dc408383c6020a41fc331066e0902412c5210b112076002843682b702e405f84ab02b514ae292852b085d202e2cf85948fcf1f745df8bcd04462db23eec7dd181208a45b947dd8442087c5c047b1805a00cc5a9457b886e15ec21d47a388be15562aa8436803300643ee45558032155224fc019093d14de00c8536879f00641e7476380322492336c0190cd91b1e00c86c68ebb00644124725803220722aec0190ab9126600c8498878b00641e241af803206ba38ec01914550c0e00c830281af006406b41ab803206aa0d8c01903611c5e00c8a0c8d97006449a45f1803224ca17ec01905f9156600c895a8a9300644b342d780320b5a156c0190559009e00c80268a8300642f844d78032135a1a1c01906850efe00c90c08597006416542c980320b2219ec3c1067a0d66000839a867b0e0c1e0835c867300641e4836106b600041c2838303d2288c16585010b02161c199c1f1129d0cae1fa89168587014c5174285835a07d409c42658172056e14280ce82430f2448b800106b9047e49f84db000a0e7a08ec00306b1046e1df865081a70db431c403d834e04e200cc03d0032034c0088a0681a7004c01e40b7857e0852020c2bf011100f600c8940804b0e843e94019804a000408d811f003202344bb80b8804b0064046908b00490066132802512e600644df802f0a82048408d854900e60b0c05b80030ab2137c4ba401992e62b542a08121023a152408f80b7011e279c5198ad909be038c263871d0ec600644cc4025807a00b4012897b136d00f64d7811b127a009408f82c3000e02e423880d3008226dc54f800b0079034e4e28afd00162bb436589ec808325ec00588f5007b19ec51c86cb13b1009619e832b03a226bc02087e7133e0ce4199833d06562564090811b00f20f9419e833902b600945348013131d009608e8189007a00944c9898d1306038c0a087b0804b048408e811f029624bc38b80250eb900f6090811b023a20fc40587a30e4a00f4069838d147d01064d787e706720cf40208163026d0106199899f00820cac16089af127a046c08f89ca935f048408d833d065626ba4cfc12102360cf4195899f135f00d44f4499f8a82152416184de80970624025499784b2143a4c4c3c906b90d661ac843892eb05cc020497392e600140fc83390242046c195811f04ce25d405e49778242046c4bac36900e925ce0fc80b692cb0ebc0c889cc927b023c4b947e7927a25942a083330a920cac3f34965867a0cac0e88121023601cc161832b0a82173c49e833d03a2048408d83330a920004002802d00f206fc160836506d2010421b84e3087a18642bf835d1282004c54789bb154d24f64ba893d000a048408d833d0656074403c8333005a06fc4b283691432205c21782c70c2612cc2c083a1071e226c50749758302048408d833d0656074403c83e512ea2afc561869f145925d62a0854909be1b9c02049658236047c4b249738a820ccc2a4832b011a1f9a4b4c29504251f9e16087e692cb0da405c4959950e004c4cb4941932600544c4493d8242046c19e832b13d124c60f68162925714142344927846e1742492c00d211224c409e491f8a4610ba216c42d13462304232490d83e6022a283c2ab054e393224fc49f0a0e0b2a3fdc31106160c9c19282150479198e3fd80bb021d13363288663099923f620c83da91f300cc0bf48e7898e036a471c00504251f7611b87dc9183117421c43cf85020f3a29bc2810bca14dc84248bf8c62287430c852309fa137a0cdc44b11b6431484380a30b86076416e819b2142075a458c0131855224e44988b1098e132480548b1a02e132c7ff48939d4a3a6c2628e9890eb21d472f8e53098a394243ad09b09961324783486f9ec63d3c1dc8ca88ad715ac7bb8e6909963d7a2b5c56b09921314733456b8ad639d2426c091087120f601b817a904f13fc2714821846e04da3f8c7f10151205e0448a5504dd20463ff8f511eb2112c69d47ff8ffe224c69f47ff88a211247b947fda16613823fdc08d021d1fc627084ff07c11f9600290848fc7068c0be452f80e614bc03b47df884216ba3eec93504251f662e985cb095a0a342a847a7818602823cfc5850b020bc422ac50708a91e5622f84368aab15541af4609898a18223c8c281050e17322aac3610aaa10e23c5c3cb06b91cf6223882683ab146c0ea43bd806a0ef2077c65701dd038639e80e086e707b417881be81c30dcc00a8f611ed21f8c0708f668eb30b8c160474d80222f623a4c6310c2d1cf600a87130e7300445f2471387ea00d439c470d80222f72363c02f117d17d60088be68b33398c0468db08b1f069c2adc6310b05154e10b9086892b0604218c6310b0d101e08a8117013d0eee12b8882874f163c2b143078552132418343478a860eea183c427087a09fe10085f50c1902ce14a9072814f108c0598815014d05763188580816701842ad80a7068e1254059827f002a057213fc9511a96154c6a4415d800a09fc41e890d12561c34264814d080e1b32059c0610ab6029c03f815d057e0c1c1d38927002a35240598d4682bb0184053807f02ba166400a8061014e01fc0ae85991e9611dc21888b91e9110c6052855b074e) (ReplayFast.packedGroup 6 0x1ec03a831b03de19121bec1cf02fd0c6e00289d70d590c360ca837c860b06244e042f7802a37fa174c421095d0b7612c825b1bdd095e3d2844b08a23f4202dc25704b2016a16dc19113810b060fb87de857b004c5e74271926a06240c58c668077146401d423d85ee09c2102c4f70cb615a4445862c83df106c1ae41d39b6209646e241af89ae10ea01dc48f07fa00ae357864e805300a401d88370c62172c146802a834314a4470411f8e9214a446f41198c3a148c30c40cd881e273c1df8748812f26fc429830904cd00ee3188581106e00a417485cb051a15443ec853b0076025c066811f023206843788078835b2e1c5a580e316d106860f782c9006a0c6c03d411f906e18c42e5828d0076154429d88e10c62160401488371426172c227828d0076025c2a8853b0a860ba430e811f07a223a430d81b8823f08b426f40cd8c621f6441b85cb089e0a342a88581019a18741c98119045a081208cc83700520ba431885cb051a046411581b50479033601d86310b9620dc14685510a76238201dc6310b9620dc14685510a96150c3ec844f0b0200a430c8749035e00ec1c980cd01ce0f6a01dc8370c62172c14680290b02113c2a885430a7618643a481af00760ca40d681a10eb208b410484df1176074a01dc8370c62172c14680290b02113c2a886190e921f640d7891305d20b241e782bd061a0aec05e81b9023204cc115811f007509ee4b38a0f12e508ae2a1854b07b5081630e86190a46137c2a1855083bf07c42d741af85d206d40d782bb0479025e18c8026805707c42d7854b0aa100a641b86310b960a342a88431005620dc318861905c2160c20c8029000a082416040298c6214ec218802b0e9213fc0148423012e284c26f83d10792074e1ca8117801e001a04bc631086200ac3a488370c320b8401480970002045a08cc6390479045e21886310b06106416040978a7613fc21188b709bd00ae31885cb03be10c431885830832281c46f40298c6218f441b82e10c62172c2c1802908e210c420c828d0e6613fc015822d040a082415d82c903d607dc04b866300f2033627f85212139025e25880cd017e1494165402b886220dc31885cb0b060b84146802b047900ee04988b6805710642d781f50272000416040298c62172c41b828d0aa220dc31885cb0e6618c42e584a3095a12c4245843109fe160c20c85670b6617fc0ef8619127616bc0e981f503d607dc08c84f300522474444878310b61d2c3fb827b005600ec16d80970d0500a632b86290e021c0c38386650cd2114c01487610f6a1ea43de811705ba09ec11583050ff100a604b87790ede1c443b5803b081600a208cc94702322524442885911461dfc3f9865705ba09ec182875103ad1cce14685510a76237a279c4f509e61fda160c5af0652240c16041df83be1cca503c53b140d289e4ff8c13029a2f5a269c52109a60fbc1654a23808214dc24d4235846208d416446638a4a198a4c4c3c9216e2622510c3af0f9128761b687c29437167c2b842eb8062002417542fd80d60bf4453408181021c741b04a15807a16244b84a118586243420f835c91c70afc4719084866718c41ae843106661602012c36d00490c5e03a831700ed1e8e00280010f45283e0a581531a8128366ed8dcd044633aa38dc6d10cfd046608c81150e35281e2a883370b5d27fe5e08efd029e3b4a4b3cb7b12ce2db24fecc13014e30b24fcc14b029a2fc24fbcedf17c6054c7bd473d8f0e3b5a361c73d0d863eea3d2cd651ada111c6b0438b8f560e2c3d249a38c26268a4f9c5290e91271e11486ee87e30fc41c1836a8f170f04165441180ae1e2c49b8411138d09a6254826910aa084221cc45f08710cf61f7833c93db21ac42a8926893300d424c49e9812212140ad822c93cf10ec21c89e38902277622d82ca93b30e8421849d78822107c03a411d88be0d6c08e835e91cf045408988e693ab052484449d3806225ea4e8c51f09c512be20d8584859b024400c42af81f611c405f420b806a082a138c2cd03f609c432f82ae895712bc255854b0a860d7c1ed455d806215721e7c2e1079d273e290840f059517c60f38337065217c24e5c48707e60daa4e3c71d06a613641ce49c580fe417a4e1c2bf122f084c4e1821481a710f406940e98006001448b40c9819221e429083d1001626240748361094e42cc16545658bd215924e1c28111d223ac4b68026937f081442949b7834e00f40be817b027a25540f3898e92ef01cc4bb807a936300dc24c45138752144a087c31b021d264e14182c88b4f0ff44c944fb8576187c18a8214880b13ec16f80ec86170b14122830b02f5020e2d384050105006600c886a935f0a4416441bf85c60b2415e81be8b1307d44a743f987f2162228dc08518fe392c0c88e568213146c084499f890e1622087c531021d2666282841705950b0e20d82c2932714641f64083881a020a4c7c2e106160b2248bc91714460d0c4c4498d88ae0b2a4c1c60502dd25ee1e582ac92ef1054486497597aa2f8c1108bba8c8f191c0a581531e8525ce68f814f1a55259e0a68b6e92b70aa41528bfa92b3004c5fc494187ae0d8249fc013173924f615280de926b34b40c88c569267291477d8f1908a234a239ec73d1f32112c6a746c38d863e82497c0130fcd1bf66bc86fd1b1d24960c48cae91eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd441d0849502dd266621e84470052396a4c6ce7912723a824c3ce6b02a6236c683449d802236c202dc49d00b51c2e2db870b12b9260e5d78bb50c6e2daa4b9c015104f36f46e1863719d110e60488438823b117c08e80e706b6147c413496784921bd221cc45f0f2a10e407a89d09293004c5d648e191c201f448945778316260c2bb494780262eda49dc013126b2e945d98ba7125f072446e460780262ee20e9ceb90122023c68d8e9503a61b3a2cdc1c902e20e44303859a925b210c6404179830205e248ec3ab0b7116560098ba083c319040e489c10bc216540b881e1028d244e0098ba483c3061c15181e09207051c09481c50302420a480c0330a6d23860098bb091bf004c5d748438756210a462c3a91189139610b84e48a6f0afc29b8212918b0d441c788c1887a12cc42644bb9d1a12ec75f48bf82d2051a45ece4b00fa395a45bc07f054122be00a8dbe9147004c5d3488b887a00a2345c34f087a1a2c095460b842608441fc82950c42182a444c74502fd18b606b82b90c591b2e3658e66910b0afc22743db846e21ac13783f906120f6c3098635031a0b1a42dc14b0d2921663d186a690ab10f410b86ee90a31164428446d88da0daa428c34f06da1c941b54837887a11b2237c46f0fdd1b2e0098baa89d313a4365826e905f135c4f3482b89a223020ccc39d143e066240bc485011e10d2069ccad1952034c65a480996be30541d58c228ff311f439247f7830227023f9c013181913f6053807f00c23fb2012c7c9004a1f0a215c1a71295079621584fd211e02fa0ddc1e503a20c940dd47e3811e12141b58699070614944ee843684cb121404782648fbf060447b441397b630b40a68bc481ff0b9c07f41218826107409047bd8552080226ec4dd20d11ed650c81210b59128625384a104591e6e1f0834302e91e2e047815b0a4a1a623bfc457070a0d6a132c265017d1dbe7158e230bd238a22e5c08f02b5154614385468867135c219428d89fe1544197828d130d13fe2e884ff0b951d6e04889168d7f082c29281ef118513fe176846489a7117c21944878676255441543ef890e120423e83c107de0d8c4f1835a890f120423e83c1067a128c1cb43c583da1afa1ccc03509460e641e2808a8907002486e44759c5238943118e2c81eb17f4285850101e9068630e81a10c2d10467a788491f2d0ef642881a11011081619e803504160fd41ff83bd0a3e015c102808a881306f4524817e878f002c208408b862e022c322832911890f061e3878a875b0f842698174843b0ffc27f820a840b0fd44e583c10efe0daa080c383070a0b2c3928487021a07bc05c4099887a085c04d80990ba2174c48982f30eb5034e24180d319560eb46528cb30bd226d4080876f084a1bbc2de847108e611d410b821d211205242b2856106da10241b5820505f51dbe24180d3195610f43a983a10dbe3202080ccb30906034c65583ad194a00344ae8101087a052431c836d0ac90eb624180d319560034659879b08ee31bc04680070f6a0eb2241ccb30ede120c6558c810f6b15f462c479b8cf632023b7c76f19491dfe23f82ca8ef327bc62c476f9966324c2108b50820304ec09c876f030232bc0d381011945034e6598483194a1de462c90890446052437780d30ac9120e048877f001a155462c843d09061bba3bfc09119261e6c21e822d08e201441248211042e1dfa3cdc9c718b11e0e0d3833a8a9b117c0144483842e08a4274826f1926003436542438596135c241843a8083090c2a68041065e0bb404b477999661de4657876f0f051de6659821718b21de43c1c21719261dfe2298b508ef30034377843d0aaa3204048866d194a1a74651476f842e1dbc653800d0dde10f431c836d0ea60e8448c8cb08edf1bbc2288c58880b289c4ff840502a63d4a3b5c24704210b8610a82e104211bf60c886548947135425146798cf21bf415582a71d0d1bf684b8e788be71bf42f9900f0896407a2f9c4490be510160a589fe83af06440c58c96827f075c09f84048ec30d7c495835c8eb307b44d74751811a270a24cc09109311d2e79e874980262ff23a2c1cd039e009c4c7894a8a5714ac3cd47338c82202a38ac01116a1125e1bb849713751c461098215102e0a0419282468e0f1354267898d045918b615a803312020b2216cc5c10b7a0b6431647038cae19642de457f842e22f44df42f185e215fc524428b8516009a380c5d30b0e10f43dd46f58bd21782378c3af0e29137600289370366015c26e84a707ee0b2a357c621115d1ab615586f48d073b3c334c01317791996771865b80262f4231ec015171d18a600a8e308c37005449045b1898e13247f445af80222ed22c4c013186515a649781fe8a6300445e9452f8026306a294c1811441149e0e2852e8a47064451044f79c3602347ec44f39f2202346fb44df87421b7a258c0a70e8912be185817c8947133c16544218442114a1fcc5cd0ba612a442a41f783ee10842d840bb800a02ea097c605025e18b21e7c3cf06a60fe2229c1530255113e45f802884af16cc12b41d3889e074a208c0310821113e052882e881f24b419d432b806a0caa142c00d05090ff615a87e287b70b9c4d143cf894e26621dfc5010a4d0e5629886f085a300cc1684393920e0f5c0da80950b12161218dc00d142a1f4a0f7c003000a) (ReplayFast.packedGroup 6 0xc5a168c2d707fe08141e88405051e0f0c0098b5713ca3052147c205041608741fa83ff006e05841f1828f00ee0e5417882d102e618621e8c2050f660ed6053875c85e30bc430988ea85af0b5c2ae87b3076a0ffc18183d109b20a640098939182913661fa83ff006213621dac2d7006215743d9830307fe0fd410583d1096627e426c8fa31f3e3e747cd858d143a0ed46fb44d9874214ec053905f009e0c5c23f88cc85af1ecc01a83f5040a0b5c1a080130e322d5c4198b488683004c61d830516b90b5e4fc80130681081610584d9043a0fd41ff820505ae0daa1a0c20b09660fd401a8b5313ca2fcc1958beb0682109c4458bf68e0318c43804341888e0d023d9c4db006a1a443d9861b104e05344208cd710ca3ee2420c8f31382062441bc01316b5209e669903d060a3ed230dc61b07fd1ece3488827106e0c0c2ae83ff07421ecc808895318611ece1e8814d0a760fd43d9905f009e41bc18b81c508fe0dac48588398492051a3d9c1f911e627040c587b30e6120de81e8fb5119624e481d48278606270c3a886bd000607e400a8e13138a1cc23aec00f11851d0e1f984d907d51a46446862b029a004c34a8b788c57004c616461b857e179484282f113d5136e26d820a8b3b136c2ce839f143e0da41f9875c8b3b11f43484243909608f61ef823d1ce639ac7248085008239d42b5858d0d9a090c00285991a0e0a9c5008e6084870a541218e610b3a252c4788e6284870a541538e6304262e8c10b8452847b0f7c36580850b2a251c46f814d002a090c30d8005002618ac11e88a28c5702345c3461b829a186c31584c50d9a1a8e14a88c7129518ae74b86951a39186e0098497052a2ee425dc4c50d99090e00a84bb0486029c00181f9121e1c2c3cc44bb829a12ec34a88db0256085c4518213042209241848147058e072417383f91d0512ee68e84c50d9a0a5449d8497829a125a1efc041129239a211eca7507be2262042c23d1cde08f40428e91047a3af472c814d0d2a345a16cc5e905b108f60428941047a12ec731859d8066280468344bb847a25040428743097505e653a8899052a07140bc81288aff18c416844bb928202147468ec104b207fc10f8d12847b25043658085008208f47318e731cd6398403e8e6d09760a542278e7108422e8a25dd07502de39c40c08189134610c464083d71cc908f64a080850bfe12ec0a68913039205c44e08147030608f409544bb810a01047468ec11396096425d82030af70a5422744398892206a1c0c1890da502160428e6b1c920e047308439000a17940c086d5174510e624d8e60870302140fc83810f9616621c0c0851ce61b2c03e8e6d1cd639240208e6911c239ac739886519020e0473885650d760db42ce89071cca04a4223862b06a10e064e48e65020f002c1eb8332810b02140468005020e237c0fc83d90c360e044b943d9829a231c2f24381802a010436583d91b6627740e48381089d021608388df029a004c042857b08722eca2bdc2bf092f19341094439802a053421c8e8311b6342221cc14d039205c40a38b87052a09243514085820e237c02086cb029a07c4094812b042e084c10882bf04920fe40a3863110da02144eb86d920d226320f8c01316d5041e0fc8107002a20e2083c6cb1cb2397472a8041093622f472581c9002a05c46d782950d46084c227857e808307c44a08107104e041c4a081f10082125c73284391ce2261c5d1449797460ddc0a984971081041e0208107128207c43a18243802624d2083c9410082041c21c89ae820f17b40208091002600545c38485045a15ec41b836a80831b2c083894103e2090c4578041104d23860a98ba28083010473248af91c2288c048802f1259090e08381f11282090c3a1c14d1146240c150c259128d090e048849a83a7023c12141078d962504083874303e20a840e988279cc6341c10f84531745074e2118983011e074c03e8015115e1d9c2a688269307053443289830d2a00546748699090a12cc268843707220f941b584a704860e0c68649839d0e41a4642474383e21d0c470ce63174610841bb815310831a2c738474388462384047801510821d0c6da48e1829a228c34a801519d211b634c8485096610dc20cc391087a0f9423642a19cee39840a686951a1107c646f8e6a835f02444158631005209a422c85cd042e04b40c084310ab6106426b82cb13e606ba083c09112821b2c0f88e611ce639ac1508e651a0e238473882290dde041c21e80d300161552470c54d10b239b40058ba319021d1e0a989e4854339ac1508e71092e2e8a150c8c51cda02444e441f18d960a844a04089812218c4014843d04d217344df835101120e8415d84310b0207c411a42a1854217b40098bb71306153447042a181220a8400989c9175e05344208129002a085c0c08b8704de1a6425983bf0e8e0e3a4e4c631005210f413483510b9a0e8410b89c9086125062ca8e488aff15fc72d49018016250224dc901016d0106511849b0f4601024ffc1190b9d27766df807d1b65275e73e8eb902a23aca4e8c44f052a268a4e7c44913751d0636682950e811d0e10f87428c6b18d4163423d83f628d4518823c841b05c414a812b042e083229bc537016d272e72a8ebb1cfe24e475e49af8026260a150c09100260a845d84935926a2ee24d1c029087a)) (q (ReplayFast.packedGroup 6 0x4c5fe838f07420ea45aa85cb180a229c034805e822f12542508269115200e42428699086e12cc1ca86f3022e3e421cac69909a212141f887b284d312841828495093613dc0098269171a121434c8437096610f41ca8b5320d22faa1cac49b071e0ea45f98bf90112271c5fb42698026126c0718b8d0072126c0a684850d3210dc268826901e6057c4f48bf90f5a1ea41ca85d70f5d13de24d894689430c140a683a7094222341ecc1c907b112861d3888d074e126c4794305892a27e44d784f713e60c140098b96860b121434c84b3060a004c2508b5d20d2304a250c8c5068a30e4562836b094206bc0db462b836e128430dcac506d513de1d3862a892b12540098053184912564f583a700a61e7424a849b117912563ce801317da004c0a681c917fe0f6641c8788874f0054029808507b213dc24a80051402125430d84f707b21c040a684c7014e000c1d3871f1af50e9e26380a700061c7c1c883e5085211c41b58d7d06da0e9c44c47018eca029c3e28d7687b3014c04284950c3613dc2638701014e000c002871f00260f645fe4701900e131c053870100061c7a27bc4f70c3612540298085105a21b426380a700061c7c6a744f780a6125430d84f7010a1f16001872c89ef029c27984f7014e1f1443f47019c2a02347e9461b80a619340298495092f004c00a8bff011a2e4a24ac49710da1c0424b8a1513ae41a4009814d03f2014c5a489e50c36212c5be83a10fba12540944a15892e014c326c9dd029a1932503c03314011c0624b870113ae004c0a6886d025206044a5829514ea2e0a08bc033022d1c0624b89d7029a1c04009869516e91c064eb814d092e281c425807110da004c10b8221016206045c0870116f9281e24b886d128d275e24b89d190da004c5bd464d80261a545bb4497892e126c4e8906912d2125c24d864d00a6275c0a6801316e62794602861b0742236c09484951811275e4fc849693a3125c4eb849b00262ff4029849b13a22dca4fcc49b13e5275e24d864d80a622f230dc6df0109125e32684970c3641a44c6c14112d3004c5aa461b919a125e326898d092e275c83480531396021430d89ef12d2108c6718ce100fa04c466e461b80a602148348719076a108c029861b02620c14826461b860a186a4ebc9d70e3225a60a69069002604ac5b0821712d2415a4ebd0690282319224bc94720d2125c0098b52892f014c04289cb20d20ed44eb80b3092d275e21180531f8204c47df89bf875e1b7a4d1c0131719263632689a320d2014c4c680130e322d624c6d069199e0c14816464d937e26343a4805309be19344eb8013087a112c60d8c1900fa00a460a464da01240040a68071200627e44e39007005218c4134864d0b9927e621e844b0052401a4dfc98d00a626fc46688bd13e6004c2248c0b138e01f4213842518120d3c1878c0493e7004c60149bf80a626fc4e8c9cb13b526fe4df89eb0026014c2248c29138e309c211805313a2032c61149eb80a627760098c2093af014c21389cb898e02124dfc449134626bc0098bf9138e1b645fb89c917e526be0098bf09347014c482498d931a26660098b74931b004c4c68b710846014c04284c7170601f44a18b7d13a22e024c6c01300a62dda41ac0611ae913de05387990f6e131c4f784f68f8b029c211905713820a540c5844f0f891e763ce808d1069261e4c380150f39261e04680151069260e2238b8092e7004c60f47a58f4a095c2248ff09293004c5b445c9802617223aec0130eb9251e0098b709283141423348c190362304379493b802630a249ac013188124b60098c189227004c607490f8026309a485c013180d240e60a880d183523c60098b9091c3004c60a475180261d4246fc01316ed23360098be8917b004c5ff48af80262dca425c84b03fd21b610f8695028607fa0a0c18910ca05040b6484b828604aa420c351069e1094213851109d6123c20184cc904f10f407247b388ae074a3c4c64d042118660098b928bef186428085f68ebb00545c64751802a2e4a30dd04b00fa413a157c249055d137e0098bea8263137c09843b584521be2098c131089d078e22484471b0d04c63188431056e0afc0f1405389b6014c098878686872d6c1828c30851f27d4178413182620c0c3a841b380160d0c0d94131840a0a3c0b383b50262393c1ff8e59074227041a889990a3513764198d04876b081409883b5190e00d41fa883318a90ed626e8131076a0fd401a875d029a20cc34a8e86876b04c41da8d0c89bb04c426e81890c3606244e088151d411d7640a8e9c8c37270468b44dd806a04c41fa861b1cf220cc68441318ea204c42ae854b09b91d460298013178220545b646bd80262f22098c423026114ee4248ddc82630a3c098805309b3212415e428f841612cc1ff83f500a619a4147841700db01b41b542f18e860bc21e8cd2d078310f40148932826300d402981311de60fd41028eef1066348a1d6c013177d04c60988053040a0e92098c0530f0e014c4078053057a0eb40e480a702e20a5410a8249026211c41ff83f5074223321d6c0a7138600d41fa88331a410bc61e083ac85af02340478c0085a305344f240538f660b5c3a182d10aba1af41ff83f506061364202805305e2004c3c48c15182611fc50e836a85e33f5c34a8d7a80a700dc3a885e500a6) (ReplayFast.packedGroup 6 0x3d8c6a1850f09463e0a007c4ff01ea005c08e834504b6080c14a8033129605fc0c081c509a601fc003800f00aa0ffc0e58f6110163d9227fc0f504b6005c27f825b04060a544d3894b002206045a88bdd17c228845ef44ff802e080c14a894b030222dc269cf791db61b545ef41ad995a1f2465840f584b6005c08e8275035a039c07a86cb04060f76154853884eb096c08e8017006609d440980e704d60f5e00689b684eb047400b8275035a039c1c486c706cb034c3cb8011075e2f9c3498ba284eb047400b825b035a039c135c2dd03fd06b612d8203052a00cc0bf8f5d1ea63d5c7aa81c50e65047600b803309b609ac08e8259002a09d40d687a90d96201c67a86c718e60bbc071836518e60d1471283dd112d06b600b826b023a005413a81ad07ae10ce422842a87af005c135811d002a09d40d6805f04b229d40ff829511f227c450641ad868a017c12c84db00660f5c363851305de0f743e6801303590f5e45b8dd684eb00cc13a83d7136e003447843d780be004c5c4427584b2017c13a8a75052a004c4a588f917360f5c5cb42759c2e375c3c48cfb0a1e390208ec01709b6047413a8deb1bce22dc6f68b8b1376254c21e83ab005231bc6f882fd084237221ddc88b014109d6456825b103e07fc14a88f90e1a10cc3cb89f1085600444ba411d89b609d46f58de51b622e2c67688231b921e243638df101a6088c37d811c804717a42cf86bb0046157a13ac3bb04e910ce1018295129623e41ebc181038a0cb21ddc8ad04b6080c0ff8295042e252c47c8181038a1c3419687970f06153416e42759ea609d47ab4365834e15fa13ac25b04060a544a588f9030207141968f55034e27c476982751eb10cb62cf880b0efa15ca17bc7391be50b763cd821f0f3d072e7b286411ed5071e7a38f4b1cc63cfc1e88f4c802f005c47a88a9002e005447a401783960cb417b8017038e391c1dd9050838f0b744344017802e072c19682f700be071c76486e31e4d071e00a81c6865b005c0e5832d03920d9407383d7002a18fc6e243d784b2212400a8dc31b8e21f46de436581ea017c1b283d7002a1fa46e243d7801a1ada1b2c041002a14ea08ec00d0c7227d41c1843281eb00d41fa833d04160c0c42f40e7894603d408e800306ca0d9c2dd84d32166138c073852507ae07ba196c75d0397005c0e58db11bc237cc15284ff1be2117c2518de7065a37d4265827e89ff0a9483a86e31b910cb62a68ded0dc601f20e5c53109fe1ce200bc017039622a46f141cb802a072a16ac4b30415072e31d80178b3a005c6ff8def1c8e071e4248dc0802f167400b8dc51be620b47014017802e268c4248670802f36c46f08de5140a28246f582a502e2080c32a81cb038e09340c0820105aa0cb400b8953074221e46f8869d19d921e66d884a31bce0f4445b8df5086237b2434c88314ea0a94765439b8736082c43c83c310bf1354045459d90be16742fcc0150e71167600a84ff8bf21f2a256c279023d128e01a83f5041608741cd859d09aa0c5c20d84a308fa11641b584ad011621e427f485f802a14c242ac2a910711ace0e283e50d6520e626586cc904b35441118fae900f38a44cb8cf48e0f3d9c2878d3c8a7340dc2878d8a81eb117c3ca80f508fa12041b382cb0a720a321f7c33d07de1c1c21740e788be039c1c2828c8c7f0a940b844798c7e247c23c47dd89661b323dac21f0f791ece00a8e1e8f5f087c69e47ad93762f623d4cdd100be379a3d2c5450a3a138c426476b84da1daa123c247061209b419782c68e230244388424784220b841238327058d1ab626586ac88df10bc237822c8f3f088c76f479b9a3e08846a34791812221ac11b826f061209b4197842d0f2110d68338105096611c443484348f17025c1fc4789801a16ec22f863913ea105c219c36708651e1e09d893102791d9672286ef1c751c0610b89d48baf004c623457790aa155229cc3d306b5127e242822d0d32127c3f7450382a60ddc345446d811e11b220cc4b308311406004801889db0eac34943db81220f6a097c4ed025d13de1a287a489631e6c1ae44a187921e7a24fc4850f1503d622f80f4878314e41e0449588ae278a1ecc94f0f6909ce2588e9e822b147c41241138792161a079c50301e5017e091805e812f0a0404b40ab822a02aa084c1130211016e139805a87a3132c45243c18a02127c42643a7875215dc83343878262017c1d6413180a60214182805f098e004c0988345179e01f4213844907a104c6044830500be014c5e09069179e01f42638bc902622f344f78b6c860b017c3c340898112014c16bc05f0533004c5e141798782109a044c00300be014c0098bc5014e2f04396808480d300545c4405f80be2744009808900d2017c5b88b8302d305340bc408980d2017c0098b83029a022208bc01316f1022653a80b102d22262034c14d0d2a017e00a83a700be01a40478091115101a60348e0900260b5a034c08d10bd017e24a805f00d2242c044811684d30e1c2408316822f004c5cd4089890a10dc1ca8299090a10dc1ca88c5126a02242428699096618aa034c05f074e220202fc053010a1254182814d0942017c49c89c103020f644578013171e121434c8c05181610dc259843d138e0e3c4ec8c0880bf128424a8269022e22a42428699086e12cc2688395119a))) (q (q (ReplayFast.packedGroup 6 0x24424d80e70e2214ac14a9069039606e422d845706ae1c941b5806500ea12540b982e904ea252413790730026132c5cf427581a6372467690631bd9072e007804f07de01a401986a7001a024424d80e70e2214ac83481b908b6115c1ab872506d6019403a849502e60ba413a41b9809e003c1f780690066024424d9069045a2134240836909c615140454069809e003c1f780690396003c02783ef012206e4006855500d213a410b843d10b2226c71186ef1c5101a6034800f009e06e413c8091001a15542748217087a216483482c10eca0b3418b82f7210e09ba13cc00f0122013c006855508ae13a442c882f07060fc43e9827907a61d540d043179b861bbc6de42f799de340c1e88ce8859b37ac3778df08583003c048804f07de06e4006855509d2115c22d872510b241a416089e7092a135c1b589a906a609d42c081df081d0b0629e838307e21f4c13c83d3077a09d600a83648373003c02783ef0372091e44d86191bcd06e60dc845d048d09ae4238c9a8373003c048804f20d20fbc12382750372034c6e483811bc1091e027800f01ce091a0dcc00f009e0fbc020809120d209d4388852b05760adc3b5833704d606e40e88929077e2134217849506d20ba403c426b802209aa13ac04f001e02443d1845f10561e542a087f909020d9c18b841b06b509ae5b78b5117be1bc45e9404f84d6013c13a426b809e0bda0e5cc29002238aa034c27505ed013e034826b0066003c1fe80910d2e03c402781cb090211f4238849b06c60fac29f87a505960f044308957059a11bc1eb84750d9633d43b780e3100909be0098b4a84d70b041b1800f012201a434b826f083209ac23883990ea209bc23c441986c601a4160826f09b6106400a8b931c4633d44de8e28883301a41378363001e024434b82cd001e11bc238841888df024423742cd802a0b02137c00f059a09ba23cc00f01221a5c00a846f91820f5e63b8c5318f60f5c22888d70ddd0b061b1800f012201a434b82c1009e072c23e84810122126c01983eb0f4a022c16583c107ca21844ab846f1ec22f64437895288df11e423786410d92164c735859f1cd90b06007809100d21a5c251849904de09ac1608399890211f4048803507ea230c1cc831708360d6224cc00f00d2024434b849906c5128e1b1800f012201a434b84db0582126624c88c118dd12664608714859b003c1ed82cd085d11e64608cb088df230465b426b885e08b423784cf07fe147413583e284df024411b879110d609bc1fc83090c690fae11b818d0f210d8e3d0818e859b003c048849b059a08dc435882b000209bc18480b50ff209b403d833703a10b0e1d78b56820b132c155907280d3003c034804f020a072a160cbd90022379a0e5c091093613fa082c00f00d2013c08281cb0082003c027809109361d4404882690996004c421801520ce2d2c5cd8b990a2a20e2134c01500262e7a0e5c42d00d200cc007804f020a024424d826902be11e41608f6103962f640a987ea84d30d8c13442c1801e01a4027809109360414020848100660b0c265869310860e4483383a107ca0c5c160849918de0fac6f6449980221e5c5a883eb83521612161c5f51be9013e01986a707ea0f841f5875b09aa14ac18b88ed009e106c3224105831e003c0348091093613fc0488471008200547088e1f1c32132c32081050eee183a106c14d203906be5de80111b9501a60d78069035e004c0d784a3058612640078091041a11c427fc42f045a134e08a87ee841b00545cf8b97173605340e4810504920832251c45d035d12663ae81ae88bb017c034c01300d110d60b88391038a1d7a0d7c1af085b2eec1cdc0111b9106be00781af09320b0e251800f048f02441238710835f0b0c0d7839a883310bc20c822c873701041cd80111bea379c1e88dee87372f645f383d117c106be007818f0736379c6f58b8b118a0ddc0a98ded0aca06bc6f843d798ee014463d439b831e003c008839a84d311f4134439b81222f645ee88c517be2dbc27c89c917c50b0e2988de083af075c653426b806a09aa0ebc8c5195d04767958f55194e3d5c7a981d71441003e08e800f002a22a208ec00f1bc618ec007c00f023a09d600a893e823b003c17b40559046352200bc0091075003e00b811d001e015413a8259006610cc161800d03fe085c19d90890f0e06940a48a11064e149c44c42c384b2004c101829517222e645cb8b9b173e01fc3998435038a23a45c94275802e003c02a8259023a00cc10181ff052a09d410f80f519f109d66ef88711b5d03d60a688990252071445a4055802a003e00b811d0066003c6f5805504d6379c07a8dc905fa26dc637800d171637941bb896281eb281c67640559bea37ac6f680551b9233b407a8df101ce379403f8697171631bc1dc895281eb188c111889e80ab2e2c4118cec801f005c08e825b001e015407a86c10855015600b8033001e09ac13a805507ae3d3a135c3f5073503d612d820303fe0a54035894b030203d413584a30f5e3b5207ac25b03fe080c07a821f1a960aa468340f59a3e324c1d5872a80ab096c08e827504d6039c2518f4e801f096c00b811d006603d41a284ff001e015403f8697040607fc14a82171296068c216845d0e0e0fd41ff853305860c5a22ec5d3087a116422e870906a21c944478ca880ab) (ReplayFast.packedGroup 6 0x3502010c09d004203d403e8d47141e350c432810718b103d60b483890022283c4f08d37025200cc0c0817d048e0a5426386df0cf61a7c10180df084e13c423983fb04aa0422056c1531439027607a816916de087c34a86f703fe0804096825b049a09540ec82cf132a2f9c85880ad098a257442b87bd15ce41fc4f78207088a11042ee80c70c1202743b8862e81eb05a42ff802103f22dbc10f86950dee07fc0968201132a093412a81d9059e42c432f80f502ce27ec15880010e5903d64398bd28043008416180f50353004c4368b8281eb004c0b4825906ca131444185b710da29d483383ab052a1ec45b880f502fa30e40d48b5c86cb017c18bcc3f0eea2e12161c0210a5e008412c8169080a0b0c019801300be307460b84c50e8207140a342c384b2017c0098c1d11062faa010c2c3062e05a41b2821f089200821b2cd4104f60ddc210868b1a8d0c5e20286951a750b0e0b4899513222f745eb8be516de276c224844d097e1aac1a8864b135905a60078169178a004c161416985860b04009800f185a05a461a42c1801e1cf41b183170026003c1604363801e0d5e797834b801e23ca18bc00f17b6017c182c11d186d0bde82b8c3085d300446fd42d787560b364a98f6c8587003c76b8bdb058334fc4118f6c84f308f47484275814e3cf2137c44b0b6909960078f5e848f08f4737422d801e018482f41d7875e16da0eac71711f1074e11e8ea083a311246a541cb875616da0e3c4491a6506862828461019a18c438e836b0a3e06820ddcf55071e1b1c44841b789ea075208ec8dd028a220a03aca011a7d01a68398d3a809f0c1476b4041895a00a2007c00f090a0104116804f07ea0ffc1e7836a809f003c03a8041801e023c242804107ea0ffc1b583cf086d010602086cb001e023c027811d001a06ec0e38006809f0104007808f090a04743ca804f1de23f947ef8bff1ac6054c46d404f801e023c24287950082013c03481b7008240bc6148f0f084240d20dbc25907ba29d2020c00f00820e2403ac04f093d0106007846d00ea0e24027800f011e06dc0e581bb038e001c00680410fe61a4c36483a107ca1dfc3f141cb80ea06dc3a441c7801e121403787e308ae20720ddc00f011e121405c82650b96129440b41b780ea013c007808f090a06ec0db8795001a001c01981c703963a14764892f1d99072e12c801316d6143c5da41c78d4a071c4ac41b780ea013c0db85ec837701d4007808f090a06ec3ca81cb00261f9c4258bce839709642b441c794ea004c4ad41bb8712010403a804f036f06dc00981b984b2306a0dbc203055205ce0098c1c80eb003c2368389009e003c24f8389009e003c047848500ea05cc3ca800d000e00cc0db81c71e5106de0db8e611cea341c73882a714dd06de3528f3b1e72215479a417387120476027800f011e121434c84d3086d01d61c4800f011e121403a8795008201a45ea86471e923b4446d8d3880d3013c03480eb8f7a3b8c7bf845317cd01d679e8bd71ea63b4c4118d3a80d3003c242808f0f2a0b72031c0e309960372027c00f011e136c027849b00c601a403a80131852309c5bb899717fd039e0098b590e12308a034c06309b6003c242808f1ec210dc1ca8069087a1eb203ac00f011e018c24284db086e0e5403a806992263d3a031c06300d101d621e843b09a22142034c00f011e121421b8395087612cc03481b7094e186a034c00f011e013c2428437072a10ec26884b308b2074c392836b06da107420b815d00d2017c03a8697071e004c1618c1480eb101477f8efd0f863c02034cf571ea63d543e1838f029210140338890809f136c03a811d1276003c24284db011e10dc21e804f00ea0e5403480e7023a1b2c487884913ba26ec61280eb17fd0476007848509b601d4027808f086e10f41ca80690f5a3d82073c00f090a023c26d8437087a0e54027807500d23ea44dd8bec80d31b2c80490051e9e401c8008f9700d207247e780e70ddd01d60318075009e003c0478485086e0e5421d84b30c561d2a075c5e903921704073c4e502e101d60078485011e10ec2598437072a039c07d806301d601d426f40eb9e5624f473240e7801e023c24285cb086d018e236800e809f003c0478485086e0e5421e843b09a2136c22c872506d60db402783db00c61b2c07388bd1e7d039e1a7806988224022031c00f090a023c21d84d1086e11640e9872506d60e54027869707b6107420b815d0966018c3a5838f0de622546624063801e1214047843b096610dc1ca84d108b21c941b5836d03a6056c07d841d082e05740278697087a018c236806900eb24f42f640699f3a1f1c65c406380c60d2c032c8910dfd018e7ab8f551e563d4c2918ca6809f003c242808f0876134421b845903a61c941b5841d082e057426d804f05ae3d847968bd91daa1b747b1404f801e1214047843b09a210dc22c872503a60dac20f841702b6042c20e815d00c60e5425984db009e019402f83a5071e1bcc0758c9c80cb04741c786f31122075c662404f801e1214047843b09a210dc22c81d30e4a0dac0ad810b082e107c0278063a0de06ec0e880630662291a027c00f011e121421b839509b60104027805f08da3b944248f04809f003c0478485086e0e54236811c801f003c02783ef048e003c02783ef00d200cc353800d0082)) (q (ReplayFast.packedGroup 6 0x3004224881b102a2ffa182c3050026003c1db8bef16e220540078bef16e211245a9881b17d90ede1db83cf102a003c1e0cc3510922eb21dbc00f068a0f041db8b4916b21b645af8b6504b2143c5b180290c622d8411587f70b0d0ede1db83cf905a2daa1dbc3c10bfe1124416834f084e10941a88403091e14441d583b7080e266c26643c1801e2d6c5bc8c1f075630d412c815106a2143c617843d005230ca182c013060a30345aa8b73001e300422481cb07962ffa182c013001e0c145f78b7116a620545fd81cb17d90c1600983c1060a04745c24305801e205418243cb85aa109a1e0c013078204745b343c1801e0c1408e8b85087230aa115c22b12810b8e6d581cb1b0d04d619882e302690ef60a481d4835312cc4a14177833e04e40f3817680e700cc03d81a900e50eee35288d8873b029c82f439b80262d9a1cac0150f6d0e1e5d88151176d0da63528ba886cf306c4248ba883ab167c1b341bf837e07521b3c5730d5e15821b2c5f70c3d0d56451872d11190c7e3a2817a85e708f45d942e980262fea172c2a704a10b4e1d7869284e3003c138408b867a022a032c34500c906f60068486825f0b4c09741af801e06f20bcc00f02f1021604281ae803f048c00f42dd801e13f2030c00f00c1066e114819a85870fdc35f42c18cae257a15ec04f1db90226044853685630ce425083d902420cc422a42af809e3762126c6d917e5048645d81210499015615484c903820154101405d82a60ddc02e41b39802029c5fe4057800a015c1e581b30739021e0438058841f214c10740f385e60b94079861c83330fe4309819884d714341b0425b805218c408c871c84ab131c0fe8028849b044c0ef88ba846b10f401484f683df013c78041cf800600141558681063e03720e3c2a70cf906be11e8eca82f305a4779415985d22fba098c1890d01041e0c586d281eb06c42c2404f801e1cf4083804f01ea04c4044849a8263041c02780f5057e073c216404f8262013c0f7413182f219a40f7815902f20a64098810682f3096c0bc81af020e07e40f7815902f21d3c11a8387177506f629e854b09120fc20bcc1ef009e041c04690690d06041c0f78159047a05e40fc809d13960e1c68f8c9313de06f476f4179847a05e464a8eeb137e3b9a0bcc09d02f2203416041798d7a3b6a0acc1ef00a608140bc40f583de041c1388875049a09541aa866501ea25741b481c7089205646e740f5839e0a5415c80f50c5a09ac3668d3281eb023407a8933084d09ae366836684ab09340f78271047a21d4054865b04aa004c1614255820e196c019808d20d2057c17781cf0572130c15e864110c609ec0af88631002038c13541cf811a00cc0bf817d042a084c0e78261004d093608381ef04e221d47718bbb046a00cc046824d052a05fc0be8213042a073c140802683df07bc78e8ee91ca6139c76b424d8d9a3b820f7c1ef0d05022e1fa80350606022a0f7c66503de139c2ca41ef9dc2235472441e587ea0c0c0f741bd8166113a083c00f020d05e61fa80351da6093476b410784aa06f40b482af0712041c11e84c702f20d92083c1bd05620abc1c48169006608f42638395020e004c5b68bcf13de022412c8015179a41a45c480290c620bbc5a7878b01c607943e741079dc2041c2bd82dc872b05a4157839500262f2404490690dbe0ebc5a74395898e3b6c38f86df00160ebc64942dd9a3e0b7476c42af82d20abc102809c8563095434181bd02d20e6c1578389047a131c0bc82b0855f0abc029825b9776096c1ca439b837a081411e8169054a027426382b109b2041e68f8ed91dc20b7408383ba8563131c15280df01f60ac482b8bba8563131c0098ed91db60ac40168434872b3b4c4dd8ed886cb0e540098364872b0e5468f42af855e2f0a16ecedf05ba1ac2158c52305610b0678f852319410abe6938ef9139e3c220dec00f04aa19940de827110ea05a416082af06ab349c4ed8ef8858306f41388665073619940de827110ea08f405480330732057c15482ef07760b041aa43bba0e6324a1aac7ab01c6004c5a742c1855241cc135427180660fd410583ff0ade1fc41b583cf022a24dc1aa86be837b0b043328271037a0abc04e42718cca09c4774850720ae3b5a138c1bd0cca09c426482a90d9a071c213427187ea00d426e8e4e837b0b041228665037a09c41cdc00b0e160272138c27107332db40098d1e84e30e6411e41bd867a0cac18185ab037a0e6469082710ca90e6615484c920e60ac45a741bd837a392c72b851b1caa141c2cf8876872b3b4c36c8eda86d333ac0ac8d3286cf3c1436c8f2286cb2db45e086d917910b0e5c48159179d0ac60098c92855f257412d80130c2a2f0212dcd1f08923b4a0e3c1c71e0909565df80131da109364198d1e846b004c1cd41d9864e03d20d4c41502c1040e0058102821325ac30f40f5866e098401040eb888e1c2204ecbc300263b5202ac2af01bd008611a8210803f00840d4801e8043007c009801f07120d943b48242803f008400f80551ef900865f2801f803e008410f838901d6091a010c01f013a05a46a584c512ba10f4507812b042e351438786210ba60b7200fc021043e05a400f844b0a1e10942ed85c0803f008410f809d01ea01f434a8153003e27dc1dd8f7881eb1a540a98a071e610086010809d0842) (q (ReplayFast.packedGroup 6 0x63400781110c86244c09b8237006a063408880170026305460e81d716ad0446006833b0222422209bc03502b2069c336842b0c5a08bc09b828304210bde60f8c3307ba2de20acc03504e200d436382f7001e056220fc22f08330984068415982b2004c20c841b16b2308c0758c2688370d1436f86e110111066365841907562d3217bc0350d8e09c417b841b001e224c21385f30d8a004c6078b5705a6307220dc0350d8e0034009841b0e5a2ddc6138911185504160468104883b1cb43a8441b8d962ee45d881d71699106636585b71771105651d80cf09560d8217bc2f7001e190c00780350a920e842ac8181081f004c6198c2f139a30da17bc0350d8e003c0acc013183e2d6c6178c3705a62eb2082c263042900d60ac8237006a003c17b810511e6029c0098bfb17ea2fe4320860a820b00d4082815909be0fde00680e900310f6e4ef813d02230444148878685ef056417b83f7014e21ac11b821307f203fc173892707b627b21fbc03506950bde01a8159026a137a0acc00f006a0bdc36181590796041217bc10513a605640078035020a103c36183ca82b30bdc01a800f001222ac0ac42f7801e00d47dd8d53020a0bdc7db82b11f320d6645985b885ef003c01a8cbb081e1b0c3848f98806b041417b803506060d6401a848302090e562418359811a104201ac2f7006a08dc1ac83f7072a000c10982950026415c5bf439583f20064053839486b304d401ac2f7020a0fdc207801316ea2e041fa8035088e0d441d0835887ef041417b841507ee004c40a8c1c882b0bdc082840f102a004c60b81c901ee2ea201ac03511864194208c0a70f41103e08283f7801e0034086808b8586022a0f6c33b211207b4464832f02c50fae0098b4886bb0d7485c836087b7150c254846514250ece007801906ff02342e44321802a1cc217bc00f081d0b8e0c889c1186104160828905020a251c17182f7020a0ba62bc82e885ef04141a542e3820a0c8426f4105820a237c19081051226078c224801307b630aa0f1c00f12e5049e4c38018820b041419081271332078c05380190012004c5a482d983962e120f1c00f022d049e082812703c6029c22480190012004c2bc881b16cd078e0938105001e078c00486610032023403f862883c7049c08281e3000608dc1098295001e004c17b41e3801e07e400c808d002a1c8471c84ed0e45049e0828321024e08dc0018213052a004c0e7d057182d049e11b81f9003204f404681810f6600543408798820b049c0048105073a0faa093c10505c6073c0938d871b160f644a1412785c6049c81b8105039e078c1ed4127820a0b8c0e781e3024e33443848b0f162222e44a18351069e005428884eb0766123c015865115ce0b648184127814e16e445c8943069e144425b8403091e101c381864f0cba1b440938013002a0dfc23d86db0bd2085c2de82110c02259a0e7c10505c60c846b981cf200d0b8e08283eb07ee10441718c688823111c40d895d18d50fde2bc83f70892206c67343f78892250c4ae8351098e0eac64843eb820a0c841f58d7f1a1a139c6bd43eb839e408c75184e72041073e007889313dd04160828009001e0fac6c08d951a221a4c26583a1039e417a1f5c321020a0fac00481f9002a1e7482f43eb87ee0faa207c013186e30c42738bac87ef003c2c484510026003c1a883a9185e0fbe04a89b310f608cc11780878652021a1f5c00f202e3a6c2739010820b003c19081052052003c8098cd9209213b475b4105801e0414815800f0d96139c81341058642003c08283eb18c636541d586931a210fae228800f06a20eac66d8c8909ce335a1eec45106a20eac66983d593762d6a082c00f198e35d480b81051d350c8609a832107aa35440078fa71f5e112c7d983db884e0f6626486ca87ab0f54190894705d2131400983d793de2fda1eac34b064304d41ea832111be22c4365827d0896243a1eac32107aa004c006872d16d50f561db8013189e27bc2638606876f00343854321864204d600689df046e0cec0f68163064e0a4c09a892286430edc00688ab001e0c841db8a17001e004c1ea43b7801e25cc1eb8013001e30dc1db8bac87af003c1eb8ccd204a06444e0902687af003c0098b5b186630bc4b28c3687ab2eb461b8c330d5a30ba1e2c33b078a422207cc50901f20d821e0cfaf1f66153c7d543b789960e3c1d086810302103a0d5c1490fbd04d6163832f058e08cc09a4087805a00240d5808705910d563968d08860b10f411240c5818a1702135c22b086104760098305023a2ff4006800f04d608141aa8bfe84d7003c006826b17fe043431e426b801a3034007870b180104760098305023a09ac5f5800f076e08145f643b797de00341b3c72d174909ae007811d00260c141b383c104d608143658849185109ae39783d483cb038c26380dc823b003c0098305076e04740068015171a2fbc5a98b7117f604345d282450152256c13e84c901c610f413587da823b004c18283b7023a003462586b718a1043646181e5021a1ff410543d5801a2edc35b8bb2879f30dc615872f17710ede5f58c1d054e06e60dc820283bf404c6ba8997202904861e4898902420d84319846882bb0f542318360826718c4014822b0862057409985cd0952119c2a281de855b0f24156430580260c145aa8b73001e) (ReplayFast.packedGroup 6 0xc60688023018a05dc08e8031001206142414031804605dc08e80c501a200c400486a512f634320c2c0a7077505de06280231ad235b40bb8d61001e0b746b280eb0d2e31720bbc0c5004635a40688d6b039209dc1818c5c818b034401180f9023a03140a7c0610905049e004822c818b008c06880f9023a274c00480150d4a053c01180d101f204744e98ea10392004c4e0905709060b3c14e8ea304e6088c2258603024e03120a7c8c3002a1a943b340f9801e01bc07c834501a2008c00981b3090504de16e905e81f30344011800f01f23f640738fd081f303444e9806e81a301bc0a789b300460254144824105da06d407c80d11f5e354409b8f9708a21eec2c3414f81f2008c0a780d181f204dc007817700de002411680d11f3105de09b80f900de00240118f91001e0e747ca413780de0e4c07c8023026e053e7c988251aa2003c7d38faf08960f0453789ef052a12cc19f413780de03e40078009026e0d546a9413781f2003c0098136827f0d9c5f7413787ae2fba093c18502d904662e1813f014503e607c811900de002435286ca823303e4089c023117903e607c811300de26cc10b80090d4a0a840ff411380de003c07c811300121a94009800902322dd44e28b7c82330024011905f175a0b740a7411380de003c07c80090d720a9c352811303e200243528013175a2edc12c880d0a1e310a089c013079d03e6007806f01f2008c00981b30d2d03e6037800f004641a40098c010f8a2e9a06ac2a70d7101be011811c806b31746618cc50db232fa011c00f006a008c05b806f057e10aa05bc237016e0fdc1e68001000a006205bc2370c6217340148661089e0aec15b80b7045610c43ac813313bd02de84482910ec501be03780d5002602dc40a82da81ab01bc05b800f0026049c5bc406f80de02dc06a801316ea3064073c5a904150356037800f0c8502de05b83ef0045021e043887a816f01bc00780b70d86004c5f68beb10362d4a05bc06f016e004c06a893b181e30845bb8c270db6085c0c640d581aa2dac5c0873f16e9035606a844901ce206c5b140e79286206c2638b4c816f01bc007801305ee3042037c0350046003c006806f079203a41ae8077216618cc27d81b1022501be03780b700260b8c5f640b7869601be05b800d00de0234009801501cd01be05b800d00ee004c00a8023072600d4006800f0f0e105403780e7883a2e1a037c00d000e1ba408282c903620a142c1863300dd02de007837f001a01dc05b406f82021d841af847f02b601bc1b540b7801a008c1c980350dd203e40078547002617246188c2d186a2de46198b5b175a04140e485e901c60b240d887c103ce23da03bc22f05260842011c035004601dc15f89c3006e039c474800302ee04641b280b712d60f8208cc92313be25b44c940b781ce0afc1b285fb12de27fa03bc035004601dc08c80b7011a104409b4119846e0f1c19d9089078a0dcc10740b7846e00644358213090600040cc4077804601dc08c800f0d860f2c03b8023001e3edc05b86c31f321c2465d8009138901de08c802300ee09340098b7505b72e040d4c1a90415093603b811900460e540098815182e305416d8b5680ef046401a800f049a35d46c78d91002a415c03f8cf7052a1ba40828076849b003c01180131822049e1ac8c328233008c05bc2050069008e01a8023057e039c05b82370426248c471800500060c440bb899313bd02de01a802301ce0afc1b280b70b9e269408c40b7862a0c643f280b681cf08cc0d18a4280ef15b410a402380ee24140118077026e039c00c8111811a1d72073c00d09be004c1268b7080ef008c0938111014e0064004807711be11240734077846e029c4358213052a0064000816f0302208414189ab02c607cc009807707ca1b9434f8bb086432ec440486de8223049c007802303f2044400c82b580fe0c82093c127056a244c01a801312050ece26380de856b008c11b800d00320234844814906760604009801517362e5c0ea8b98824f008c00781f9056a3ffc0068126856b003c01a82b5004600341d942b5a02a0544807414f8026035660c857d175103467d08d4f0afa39e2011c0d1001e008c0a783db1f623eb47d58faf1f5203545f6414f96e2356c6ab8d551aba356406ac14f0b3e1aea011cfbd1f763edc7da8bef00463ee2068c0d101aa004c0c6cc25002a415c5c982950d1d034606a80d1056a0f740c640d1801e044409d8787050603442e443dd801204f409d878703020a0c3b9816e87b7004c1eb418d8026063215ac01307b5044600780090221041615d810481ab004c15a8009026e03545bb8b8116d61cfc3968b7481ab04dc10b83dd0d96309c5f68c2513de112c06a905687bb0f5c1edc035001e0e1c263872f0afa276c60c43d797ee15f45d242b5802604dc10b82b50d962ddc5ac86f9184d0ad609b82b505c72e945b884c707ad0ad601a800f031a0e1c397841b0afa30620c6cb7d16920b6c5bf4137826e004c004800f002a22ac5ca4137801e04460098bef185e0b8c5ad4035806a04dc11b8111006e0ff40c680ff82b2000c07f4159846e0f6a088c137006a08dc0c6811102b2029c10982b501ff08dc10980ff10d50566088800f12e604dc11b8035001e005c0098b5b186e13b45d640ff87f203fc232854313d9044609b8237006a))))) (q (q (q (ReplayFast.packedGroup 6 0x105c146836b0bfa188430988eb0302031c4198fd71faa286c7e9406785e21c744fa405b804600f4076811c80b300dc41e84af039a03aa01ec03d00b2237a01ec087007a01640338009072608b44cc403d804601640078031010e047401e80d1012a004c02d8b4905b22de204acc5d1aca35840e58d70810f016446f8059004602540048087014604dc6bc40a3810e02540048059138a266204ac059022e021c02c8095075e003c01885b3002626045bc8b7516f62dfc40d86e503ae0fa41f38a21143610fc22181970581025662f8c6505fe2d22043c059001a003c0098b6b0e5a2de2033c023115e016604a806700b210cc043405980b203cc00780a300262d646118c1f181e0ee436b40f3812a00c400b800d00ce025402c8031010e096407c801316b230846118c25006603142cf8083100603cc36585ad05061f4207cc067010e096402c8013185621c4365403d801a00f2051c095002e00c204ac059120a019c043806f0012004c02c86b71849021e01180591179019e02c893a80b7004c02d81b880b301640188067001226cc04a81b512aa08ec043406780b2008c0078031023a069c01e8001001a05f4099829500ce004c00780a303720eac1a88a75089230d2051ca7516c9019e011801316aa30045fe81cb181900f60d3803d027a21ec0fa823b0652079c2ad82c5033901660338059002600240078031002e03e405186d901fa0da45f540fd8e5e1c2c09f8387177103e65f986a51761028e004800f175a1a945f740678026003c0338c39185a1b64609800d0e5a2eba033c05900ce028c6228023023a096453a81ff052a085c47c81c51132052484483208147019c36c80a3075e075c1c786df09662ee45db8a75052a18743108a1b1765028e5ab800d0e5a2d32033c00f006216cc6178b5b1342267461a83af04b2080c1c781ff0432086c6188bad1442286c16984bd053e064c3df40598046003c0518009002630046028ba70db21cb45fe401780120694017801700ce08ec43d81f300b1028e007801300462d546008c05075e028c1c740eb865e058c07e40d1834e00a4135866d034e163c41588fd0861031601980350107067c2f88138806b00cc01a81a3037d00d618f813c806300c436380310106044c01b800f01a2031401a85f30fd900d606280d1006a26641f583b901d60d345c083771b35034607c808380621b1c041403b834a00ea041c03511be00d404180c501a20fac00989831035034601a89988107034401a80230062020c08bc01316f9034601a80c501a2045c6c38c6101d635ca08bc01317021cec5ba40d1806a237c01a800d018a1cb40f840c5801e00d408b4083834e00340414035818a00c401a80d10227069c41e88eb039a082c1df892881a303440078031006a03b40899043102a407a089c0d1006200d40768113023219d44964119801e40fc80983b912a630ca089c00f19b23384665844913762d8a068c03501ce034207cc03101db0034007820b07ea081416187f081a3003c06880ed01f2044c2288709069e40ec1bb8c2e8227003c0ef40f9801e334c663845107a903b6007802319863f447f682570e11034601a80310a9215641d08181040a003c20740c79fd63fb43e48fee814315243eb8558808f0e842a44035818a00d201dc067067620fc43d4035806a243c018803b0446011c100805b852a10aa023c00f008e00d4489845100b6004c5ac80eb1845016e8128709199900ee0898035808e00d4007801318662d8c21c8c18806b011c007803102ce00d401d85670142016c009891d1821028600780230142004c5fe89430147131c5d340a18046223201dc035008e003c01881670142005400980a30076016e225822313de143c263805a814730bc28782590b2e4052050c0230026300460286d917f900d60118047001e00d42b389690446004c5ad844b12ba27bc2638118806b008c01a80a319aa165c6634047808e243c02380a1001e25cc051c0150026112c11189ef05f2143c2e0851104b2092c248860308f61c6c06340a1804622f4023c00f008e00340098c330e5a2ed2023c0230062003405080470446003c051801501da00ec00988a11889016e12980d1040100ee225822313de0be41d7850f0b8212d425f838d04b2004c0a1865909221bdc301802b0076016c2d1856281db143c12c80131869028e0188167001e011c00688370e5a028a023c0230062003402380a1834e020e3c181bd12aa2534120404781da008c0098015180a008c0078c0108962574018800d02ce27bc17c83af0e5a12d425f838d080e1c0c07c8c0b025e028410b8227067642240c08149008e15d420680830f72168412e814681431c0c203800d0b82170c05085eb0bb6189c063867f0d0e081c34486a90ca60c041598401008e06040c981bd12aa0c8c17a826711a2234c1a988ce825f0ebc3778217067642240c081491442011c2b285a7081619ba07cc00d0916124424987610b82085c84481db047e1e04495877a81db008c4b440d1825e170a051c44b12ba088c4f7850f14de12d412980a30b860b7c33b80ec818b1b1c018c02301a200c40628d4d023a0c0c0a78d4e818b03e401880d10046047418180c5029e3e82062c03101a203e4011811d0606003c361814f0446003c7cc85c10a1e0be42ed8fa28063034401882eb00dd) (ReplayFast.packedGroup 6 0x52c76a40cb817e3cfc69e83931daa032c5ec40bfa0d207e43a686ea805700ac7b08f4f1a7a2f6400789cf1ebd00ae7b080bf1ebe00ac69e40bf811a003400c80ed1ecd00ae0fc808d001a00647b3802b1952112c365841f0aa61e1a041c0b7019900d67b08f65007200cc05f800d136e020c7b1803512aa200c11c8181077902fe08581f90a6e004437540b988963d9c21e8bd9084600a47b5856b038211c44808ca901c641cc00880db052a0aac1548de701f63cb479f86eb017e02e4039803302fa084c131828a8057002c79f8f6107263d8c0a78f6700563d92076c4e90aee3da2015c3931ec62f641328d3d00162a6454a844b05f227bc288815903020c7409c813d0022246450d8149042e0dec1bc862501da00aa0accd3d001600940a4813b1156085c3d38de6829f3d844ef8237029204f40c081d51ec9052e00486cb002e20a20a3cf5f07523dba0a1c02317b505061e981a0827f003435c4137887a00a4408413587e6267a099c9ab12ed04be19983d304b5022601180331446022208ec0330c5a05fc3a2821282333e0c0ca8cb280a7008c02941179ee2029c7ab410b80ba3b5207ec43d088e00a479b40f3810e03ac07980130d2a00f41388bfa81e7021c1958da5170a0c0c1868c6a81d705340a58c3e819b00340ac80190cda04d2026c05d057901060fc80f3008237240268de700ba37841818c6f038e042a026c0eb008303cc0078de9001a045c6f380410e1637d2020c0f3009a00346f5800f1bd237cc676826f1be20104014815d06661184066835306d5013608b8de701e600346f58ded009a37d407e8de10d8e31bc6f680c51bde14a44aa40fd81e601346fa811701fa379a08bc117065603ca08bc0f31bda0134085c2051be903f60078de9101a37ca079cde5001e37a45c58deb139e33b2026c04d1bc237ac07c8dc9001a03cc21e87530c720e841b689191bdd03e60fc805c809b0a9c07c804d1b9103e600680d481e7003c6f480f312ba379a079cdeb0ab215243eb8dee81db1bbc3c2856481d7007c6e44081802237c203ac03707c205d4290808080bb01742b3812301d601d479f8f471e96003c7a08bd501da3d340b38d3901e63d240cd8e6281e700a4182824680bb03ac03a8f3f1e8e3d2c0078f4117aa03b47a6805d1e8a3cfc091864713ca329408187c5048d01765ea800f1e7a01747a28f3d1e8208d41128e6280bb01747a140ed801e3d0426286cd052a252c0c086d51e8503ae03a80d1803e2f6469e80cb90463d8203ac07501960c0c652812306563d144f2864717a9032e03a8f3d1a72003c33a8f4080eb01d40658303006e048c5008d4318b209ec4f240cb80ea00dc5008d4316de34ec02e8d4080db0fd41ff820b131612cc0364075806e032c0078074819700dc1fa83ff04160cac1d084b3140212e469d40c7867a0ac40f4871d067100f606880c7019600f440a88ae81a3028c06380cb007a017c0098c0d17fe15e45b940cb81a200f605180c701d600f407688cb102a004c0658b7c81db004c02f80ed170a30ac2248225177103b601c80ed01e62dfc5bb8985130207242cd885702e216dc4ae816d07ce0fa400a848d05360a8c278818300560cd412781e081e715e4224840713b6266c1a8834f084a12dc2608403091e0d22076c3a700e20534610403d81d6028c063800f007a232c0768013185e30c40c581c9025a1a340b540ed801e0ad201ec0eb014600b402f800f002630dc60f803d175903ae05180c7001e05040098b5b01d62d6440a8b4881d70504009897900be2d9c4be800f16b6215c4ae83a70b6e258400a80b1091a146422183a3030e060c015825d03c22d82063c0c70e9203ac00580d10146017c1818013181a1c2c5ff40eb931a028a068c00f1119031e05180c701a203ac01180130f420234202812b042e084c14a81ce81d7002c455830300be09a4385875081a3028c1a08013029a005438c8b61169604ac0e48171011a1a32063c00f0c86003c05180c7001e004c1a140c7801622ac2e440a3804602560278023101d021e011866480df008c0278f2480cf0b8410a80bf02160b1a02dc4c507b100f626582ab0d921acc07b4031802606ca011c031004600f402d82eb001204da018c03d00b61b1c018830309bd00c601e805b001200c4007905f0606004c4fe403180de00f4018805b05d60024011800f026e0fd482f830300ce021c2ae83ff01260e8423f836b094e1f643108a1b11c1021e01e805b00de008c1758009026e0c0c03381c90026306c60e8733182901be011805b007a0bac0378009026e1d2a037c03d13a6016a033c05b00121a94750405b807a00c4011805b00de01660338087034e0162043c1a70ab223ac41e80370b1e0f340f58239131d019e0d388eb006e19b44d8830b066203aa02dc05b022e016c0078031007a019c1a2801316922dfc5bd83f507fe0ee450d8165131618842fe836a80cf016c018803d00de021c033899880b700f4018806f0026016c0438345001e0fd410583ff02ca262c1b585fd0c42184c4758181012a2054617409591f60ffa02dc00f006200f4037808700ce004c02d8c13182e306c60a859f07fe09640ff83a102ca085c48d8570810f00f4138806e80cf1d0c006833d00cd016e0118031007a016c0378037001e0fd410583ff043a0e840b283e30a96)) (q (ReplayFast.packedGroup 6 0x109c21e85d3141608244444117802a17d2084c015014e022c0488105822e02b47ad40ff80a2022c002866d07fa03ee07f800313be022c0029085057e26ac4914051802a0144053809110220412028c051002a1c32028c05101f60054001808b000a1cb401a81091a8a352435584770bd2239421e8d4b00060a3a084c44b13de1aac13e84b31f1e0e7c84282bf021103ee00a802e80a316bc07d80510896109423b8e73004618dc72e40519a36014412f8d0681f72064760408b8242029c07d808d0122022c7958e651a7637940a58f5d1eb605047aa81370d5505060a081591da5052e09080a701f6022c732814b194e3cac0488003026209f47698811046e1ad4340408b81f6022c5d1808d01f61272045c0fb0242022c074815b8f8a00d2045c14b01f602340fc800302b6378463789511bda1bc4045415b81f6056c298408b811600d20adc0fb115a048407d80030e5a00d400885f9040a23545f3414b8242029c07d808d03f2000c0a58de50b320c0c040415988ee0be4212802f087a070c49382490bce178a0a5c121014e03ec409814b01f60c0c01a87c50241052e07d87ca824303ec048808d022317bc6f440fb83f200f408840ad898e02b402e8ed301f606ea056c159098e3d540a581211eba1b7c2138891084602b440841598fc2379404684c709363d74366829504260854140811c829739947ad849b0243131c046858d1bc903ee79e80fb052a0a942158f2a81f7131c0908f5d04aa03ea090c14b194e002417e81211e55052e0318d3a824326cc26386a51e7a08dc07dc14b005d03de0a08f5480d33cf40908ed302b200d426482a901be03ec07b86c700d2329a07bcf2b01ee0714477415982423b4c79e82a909922a440ac8f2b12ba3d6c1d980dd0d3e1a4c0e0858d01ee11cc0db41598d8e224436f412182820482056c4c90a023d6c0a7803517ae3b4c26481c108e20e441f2836b1eae02b47a9414f922e0a543668f5680a311dc028414b93de34ea0a0c18f0282023408341418a6a3cf2093cbbb024e2f5c3978ba2824f049c09ccb5107560e3c2638ba2826707e4090c05d1e55047e007811982d23d02089cbd50dba3d0a085c2751e8104163558f5a80ff01fc833800f1a7e0e2407ac4c7048d01fe0078d3f00fe1a5c62c86f3098e341a076c0350742036c7a8831b1ede0ebc3638caa81b700d41d5814705fa32aa06cc08d03b1033606681811a7e3cbc5ed80db08a2036206dc147074200bc2188f770ad60aac7b886cd1ee903664dd8f6c819b051c17e8ed700033dd40198f7100ba39a469f85d5019a3ddc29b85e500fe06047b790c5110a0002066c03509da1a4c41c8cab0a2a051a065d0c51a7d030e041812d043e34da060c029066642540a040bd888e206a05cc00f01ce3cba01cc44706a100be7c3802f1e6e00e476f89f7017201c47c140b9807227dc05c80351dbe00bc79b88cb10ca32ca05cce7100723b7c0078f73098e00bc79b89f7017232cc03884271f0610f44808810817300e44fb802f1e6e219476f40818e5a00d201cc039010200d40078f73041612cc4088426810302f401cc081007202e47a440bf801e054205cc00f1ee600340178f371ce20a943978035060632cc12881211f0500e6040800f1ee639c405c8039011a041420f86e905920a1407a83a107921b7c01a40b98102003c7b9802f1e6e3e0c7c5880d013f081401a4081817e3e2c7c6802f1e6e2354738402f8002003c7b9805d1dbe027c01a8d470d8e32cc017829503ca39c2017c00100ba3b7c3638cb31ef63e1c019809f006a10ac0be85291f05000673880011eb2027c01a800f1ee6029c26386f3196600bc29b8d470af23e32000c001196600e40468102807302045f14001801e351c04f80351ee6131c5f180b90072038c0088df1011a27dc0af872d07220e3c00083e50a6e0bbc054838a817302e404f8035017b39c40078f731022089205cc00d0066001c5f1808d0101027e0078f73013e3d6440a8d46813f3e1c0078f730172159c0608edf0a920c0c04f83a10f923dea05ccf83017a02e2060c0c11e92003c7b980bd1a8e048c33a8f59060632cc4fb89e48183145c6a340bf801e3dca05ecf83084602f44e182b1084600dc40887ec817b3dcc05380e91eb102e6089805d1dbd027e6598f83030204640c88edf0ab23cda041c6ed0316249201ac2651ec200ac0418f4f013e3d9c01a8ed500ba036a04fcd3d00563cfc11189ef0896170c10084b30c420a54302861d1ed500ae0418f4f1a7a027c76a802b006a379c7b3844b0761027e0418f4f1a7a048c0fc8f61017208a47b380bf01b632a45ec815f02a61b2c04c80e3013e27940618f631bce1bac0ec811c81733d842298bd881073d8469e89cf17b100d6006800f1ebe032c0028bd9017e32a469e80350cda020c7968f3f0022379c73380e3054a184405c80d9084a027c07d8471018204cc05e4035817e2f6465480ed1e7e08dc066803503d903b65ec80bf1952003c7af8e6701da00d41838f6a81db02fc7b18e6719521bf479640db817e32a47968bd903121b52065c42317b202fc654800d00323cfc0658f2d1a7a1b2c07182a5002203648398de701f612cc2b582511ec600a408f815a8197003484540bf817e3cfc0658f6317b2036c79680ed01f23b52076c0bf02963cfa06dcf610dba) (ReplayFast.packedGroup 6 0x3c03f80f91dad02066a486cd1a8901fe007804d006e2f6c1568f511eda254c1d083e112fe25c2026c04d000600dc29b8270809b0134001812302ce219c006802480d3003c025c07f006a3ddc02580811dc5012e0348d4b011a01fc0258f76811b048c7bb844b005e2f9c7bf815f0107054c04c845280ff003c7bb808300fe3d72045c0031185020e5f3800300d232dc461832b001a3e1477187471efd01a602880691eb902060408f5d001a1cb473a408180061a5c65b84391a9501fe40a8d4a80db000c24140699efe01a44dd8be680d3003c0e88f7680c3017c0754059804600d202bc003140501460019068809715ac21340078006001a024c003020500e61fa820b113a0ffa012c003004a00cc15e8697009200d41ff83a1007209c4017853700b201b2024c0030d2e04e40018697009231643358c8080930eac02486df1a0d0126224866b008f26ec735402b80fe350a012cf2b002e0b540128271000600dc29b805d0d8e3b4a012c0031eb60094769805d1386053c7ae4025994e39947a98d3b0166000c7ab800f1ea223a44758917038a06040d38f5500d20cb47ae40179e56003c7a880351eae3d6c0568e648007003c00180a500a1000e02b808f004a000c00b802300561a6c02387668057000c0128057011e00ac02488351ac9012600b8023004a015c047802b009201847794049809200ac02b808f004a223400b4049843e212c00b40478f1e1e4c02f821f0f7a405a00bc057011e00940018f51005601840854005854a018c7bb4003804a00ac001802302f2009402b808f00561a42001c0570092015c001808f004a00ac5ed8e69023e3d043c683891eda00143528831136e005c0768f6f19563dc448c80e30063007402240258056000c018808d004a398c0408057008e00c2024c035008f023c0018205021900ee4f7802e804b02340188025060600d43e28046802f005c01d4047811a00c40128303006a091c02383b71ce9011e0468031004a0c0c01a8247072639b43638e61101a39ca012c04b011a000c0028025008e01246408e6b010626dc7368e6f011a00d40028003136e015c018808f0e3e28842b5818112aa0312041c08d006201247358c810096009402380351cc20edc73a80831cda148c7374083811a000c01880491cd6341c739826f018200ba024c031004a02340ad4047811a0af2012c04b011a0af404186850106023402582bd006203a400180250302156447b813d1e6234dc7998ca31e6a052410b87c306da209c84340258106023402582bd006203a402380251e6201246a040479946011c0454025811a012c15e803101d2009479980491a850096046804b057a00c40128f351a8a01260248548804b02340188003004a1f240a483a1027615241b082170df634da041c08d00960af401880e9190239b47378e6b010602847304083811a00c40748e6d05ca081473a404b811a00c40158093014e03a402e808301861954640804b1a0d029e04680d081270234018830301a1023602b808f011a000c01880530219023601180310056023404987c504f1024e24b808d804602343268298811b02343e28030811b008c1214031814e023401880fb0126008c05380e5074903ee01e84f28127029c046802b0062014c33c802303de080410f8d4f20ae35ea018c08d014e008c0f7809300620396053801f122500c60158057011a023c0184093811a02460298270811b029c015808d1da602447958e65000a000c4db8f5500d23d747ad8093006a3d5c3638005000626dc7aa83ff018a0e844aa88ff1ea5024e0568f568123029c0468ed30056015c047810b0d0a3992046c02b00ae023c08580a71a76399410f808d09de3caa046c0a702ce04ca045c1ad195d012607183a1009101d6110884a80af003c028c09300570244028807500be00ac04680fb0116015c07480f301ca10f413e8dbd18da0b446df40e58056023403a80fb00a2022c074801301ca0db45cd8b970c922e62045c02b011a01d404580fb00a2017c04880a703f21e6470e8e1f1c321904264860f1c2a0a540a688c711d503ee04880a700a201d402f802b0116023400280fb020a131c07f8e1d1c3e3864320860f052a05f41898e14820b0144091802b03f208f449040ff800603ec396809081f701d4015808d0c310246048837f00eb0234015809103f207740538de50b32014404580031bd61cb401a830301d231bc6f68def032a1f241d084b080a301d4011802b011a022c02880a71bca07e44a8859901f600d402b85490ab231bc1d0818120c103ee03a80230056022c336805103f225442cc800507fa131c4f780fb005d01d6015808d055d0146015808d012207e46f480230e6d00ae00a802b012217ba015c0a700a2005407f80750bfe00ac7328105010900ae03a80ff002a0144053802b020a1c4c7ad410581160afc00285e5011a03a41e38409064a0cbc1368908805700540154075802a03fc0538075022e04247ae80e90057041401541179cca39bc074823c8213005405384c9020a00d40748120820b022c00a80a701221f140824075802a03fc048800300ea00ac2b582470e3e042203ac117002a029c03a8e65099204862c68f5a80eb014400a80ff057a022c08b8003000a015c03a83a1122a04847368e6f190206543e48e6a82431324028808b000a))) (q (q (ReplayFast.packedGroup 6 0x1e4264816f1286109c0c4844901ba03bc306405380a6008400b8001024601541238e6100f219f44658c8080ab0084020c2a90992037c0e080af0081014e010801700e23d547a28e6d01c2010602a8040804301a403e80350102014c034808100fa00d400b80211e7a027e04f81a9005d027e014843d084e1094187834e804301a4040807d006a000404f80b91e56008407e835109660e841cb852d019600ba05cc2a520ea00bc0148631087a05bc0c081890b8a161c3dd8ca6813f01a4040807d1cca28a45128841010710f42238029005d020604f807d802e00040918389048e01f400f8f2917aa191c39688650016329203ec017098e008403e801f00c501f600b873f005e007c7a1850317a9008603880011e663cac07e8426802f01f405c801700e2020462c89b513720e246568083194e11243ab89db084a11341a8836f0041020e038832b195d01f600b80b90102232c0388d4300e22f7c5568aab07120c0c7aa84490eae276c1a8842506e20dd4010c4eb0a220d2200bc083002e34ec0108083018e005c01a807d00d234ec2ec8080810703d404080c50172020407b805118b2048c656815f0106109a07bc0b900a22d4207ac0510102031401780b90ef1005e01a80c700fa01a405c808100e215e45468a91002e11142208f5712c216dc1f383e90235031e04080011e5634dc06289da8173020400080c701ea01a407b802f01fe02e4225801681ff031c0008d3681ef031c00080d91e6a03d40348f390c8202cc10b845317a503d6063800100e23ccc73080f5005e18c4014878b087a34dc2a9808e81eb020406380011cc20ed403d40cb8002036427c8d36818b00d409180f48103003c0008f2f018a003c040803500e2232c7b74081801e3dd40408f5101ee00bc00780711ede00047978f6d01fe241c6558189019503fe007836d0b8e159207bc00f01023d441c48123048e03dc0288caa81ef003c0388f6f00023cbc1c48189026201a4373844e818b031c6554081801e3dc40008f2f02460d1403e80690712091c1e88f7480fb003c038807d1ede031409b800f0712048c123881b1956003c04080cd06a101f600780c502460e2407b80ff00fa091a07fc0711a8503de1c4812301ea276a062c071001e3d547a88e6500fb131c09b842680e3031403e80ff00e2018c3398d3a80fb01f401a80ff060603dc33980ff040a3164172806881ef031407b407d818a03fc0c58123003e3d2c03e806900f205ba065c00f0195031606280ff800203fc65180d90e8e2f4a07fc00100e20144795407180e200040814071818a048c07b867304f601c207bc56701fd014e029800101ee3ccc79581039e6a03643ea8bd281ef014c08180f71ef22f7c7aa83770eae350a07bc053020603dc40a8d410dba2dba081c00f00a6000479786a11edd03de07b8e6481ff000479481131e8903ee0078023005e02dc03440f98dce0232076c00f186103ae0118bbf00be3032040c12d010205ba074cbe5007a01345fc40d980023cc2061c4490055024664089b31cd9020610b8295011901ee4a38d3680f30a9c1558e62805b01e403d802d121901d673986ef1cd5018e01e8f3c80bb31343208c48809b02440004037806e2dec021c013000100de00080230732053400a812b042e00dc009812903022da4019894b02f6106406b40378002008c1cc805f029a04a40c0800f0026010c01b883d11d6071414a804d1ae235ac6b787dd041501360a6805f00ea22646d48d931b5a1fb4105843d096609fa021cb73003e2dda012c05b0c1900760068018802f257401a40018002010c0128247006a059c00e8017098e276c031800100860094123803502ce007400b873f004300bc6a0850316dd0076031800100860094123805d009200d4263800f0066030c03480a9003a0134001802f076a09ec35180808007000c19383370462008414381fd0ba10136021871501a60134637401d804a057c0008063008600d412384c701b22d446588cad195e054c2cf87c310ba00740fb872681b300940af8063008600d412380d905a6009402180350002091c2638d4301cb038c06dc2ef0f55036613d906317be054c7bc4063804a0af2000c025001e047c0008e69001e3dd40248cab008600d401980c31ee201a42b580a91a7e0bbc320806301c6200414a837d098500060218025001e3b5c0b38001002d00c62b5838e804b036400781670246009469f8167024600c406c80248063010c00786c7195603640b3801701b6050c73480e300610366006809880ff03643164007801a001a026c0d90005010e007804d01ca3d440218cab0d8e3b5c03f8f6f1eda3dc43ea8bda81cb013402180491955010e02680431a7d000e001811c81a3000c28040678006019a03bc00300ed01560018054818f000c1c0402180060082062c003020d030e001849a8167000c305401980060062056c0030ff5029e0018696814b000c82f40a180061ba204cc0032115024e0018214811f000c108408d8006084a021c04d00fe3dbc0218ed71ee202340478f510ab206043e48f6c811f01340218ed7011a0b340a1403180620d32046c04d00fe3dbc1d083b90a923d42021c04d1cd2038c026807f1ede065402189e500362f6a03fc04d001e01fc76b808d00023d42046c003009a003c0468f41006e14dc063408d809a) (ReplayFast.packedGroup 6 0x85c3fa8551011d005600780231ea63d6c2f48f571ea217fc32088e50dea11c423b82491bca000c0334013801e02dc105821d022a1382008c0090016004402c80231eaa0004011806d194e0644009802f002a3cf40b78019854a399200ac001046e03e2009c00f00463d440738d3a8023002c004800100463d547ab8f530a46029c65340098016004400a801f004601640098019001220546a18b6f18b20ee44a98d40803f003c011804b00b2004c011809e802b003c00580230022012c00f80150026008c0418025044a341a012c0230892206c01280a7194900962248427024e131c023401f8016004c011802b01861b641128e6c802b00540098023003e00bc06880c300ca0d4200fc73f0e7639b200ac00f0026008c025856701f602dc408873f00ea085c05e80908027004c00a800f004600d400f80a71955007e007802305ad005600781428027003c0118bdb001e008c1ff83a1059900460058015001e008c009805917b600446f485ff003d008611b808c803f003c1058135043a138200cc08b00b10056005801300720162009c00f0002008c00981cb0af23164004895d0ffe006406a8d38802700040078023002a3d0406a8009002500560078023071217fc00a846b102239a4054856b0de60e3c6558147036a03344434015801e008c0688013995613b4734400b81460af2001c1670003008400080230006007c005804f0026131c36f839111ce19ec11283fb09e2146424683ed128a29ec3274013804200040118003013a013401040038006002c00980210f6a00da009c0210002017c0018013062d000e00180210002008c1d680150006010401087490001005600780210066000402f800b003e000c011804d0b6202a4009804916e600545aa814d01c6057c06d401f801e000c0108001111a0144010400b8006002c74a800b00420004011801f009e3c9a00fc021009a002c000801f1b12216c614400b8042013401080010016000c0118278802b000c601400b8042000401180950042000412c8013009a007c3678b768007003c001804100160084321800080170084026800b0082000c01089130001002e010800300020224020802303de00dc005822913de04ac262820c8017008401b80410006000401181ef0112002c23880152036408c4ae814d098a04ac04d81d30d46037200ac01512ba10f4010803300060104000802303a61a7c1f2836b0fb218840128295004d005600180210002022402081728017003c01080410006000404488930851000e010805b000601241f881af08e2002c04782170002008c026808900260bcc0e08bd100c204aa005c0b504c201cc3a280d70119000e010805b0132002c0008023006e0134044805702c2005404e8087098a27bc001806e802b0004011815f00aa01ac0a6803f008600040a680890256236c00a8217189e2e7c03f808c807f000404480530986131446d801300062d8c02e81290b6e00fc394406b800201ac262801313de000c61e406b800202240218c3e80ab00040448013184230946158c29029a190446d812b00aa309a02bc02100b602640058001009a01ac02b80010132002c01b804d0112008c03880850736418c2eb407180020264005807112ba16dc021843d07421db45ae8b5f029a28741ad407183ae00dc26289ef12ba16dc021843d074231146218c4106b61c3c31087d880d7016c0108001009a0224011809d010e013c79081d7193d015e0218c2116b20b446114027811a0004011817d02fe015c056802680b70084000804d00460f7c010800f0132002c0198001006e008c04480a902be078c0218c3716b6104c26580e480a700cc15c837c80830084020805300e1015610b80b280a7003c02d80010046022461b8bad009a307c02a84ed00a62d6c0358c35052a20e4076405b800202241388001011200dc4ed805b1772131c6154071801e0104010800100e203ac600807917fe15e401b4079801e00e4600407180420004011804100e2013c5e54071800221b401b4055801e0f7c61b8693183d014e0078c2f0752307a028c001004605a2020c0430043008402080230d0501061b1804101b234dc4e78bd28083003c1ab804100423b940118f2a80830084341800d0046022c01a872d1cc100860108017008201440a680530d2a2332020c04100a326bc00b4041802e0534020805100be04ac10b805518b6357c6ac8d5d13ca19046ab832b016635446ad84c515a6182202ac017029a017c095821703f2010411480551f9a3f24009808f011a0fe414a862101d2009202ac01700a2053402f812b0452085c02a8071197a0ac44f28fc480e3005c02f80f3002602cc3208bf480ab005c02f814d025608a410b808f011a0a54184805507f20b9c16340558082005c02f8fc71f9612ec7d74041801e0102028c0510043003c010804180e22fba010c04100aa0082038c013002d015640a8053928e005a020c4df002d008603d8449002e017c0108fb31f6210943ab847106da0dac7d68fa907ca19043338593028a155c2f04021802e017c174807a802f003c00b8123023201c4091802100a601540208247065639b202ac053004217fc00b80710002048c7a28f291cc601e426480550cfa329202ac00f000209140648bd50152057c323884e80a7008400b80710002014c79e8f291cc6)) (q (ReplayFast.packedGroup 4 0x1592001c009000e0e8402c82fb001e000400483a1004600bc02c800308e200447ba8f6d071a17a42ef8f710b22162c0b681ab0ac1004602c84710cf6008c01782f91a0d000e00483a106d60db4001800f0002008c017800d014a034c0088f410d4a39a2008c001004601641c7800d0e5a12d47398a291cd6398c5d1826f0aca1ae40aa801b02ae0a7414b80ab0089000e004800f06d60e141d08059001a008c05280770f0e033c00181010176142c04b803080070004007800d00ee1e1c10b8023005e016400188f703020e3c0b7801109661cd42b540038006008c00680770f0e08cc10b836b070a033c1c1802f00b2058c19481e70e0a00b4049810f0cc60b1c30b86210023008c2df80111ce617a47354011801e0034011872d02210026005802300120044732800f0002008c009801900c6034469d82eb006a3d4426380148033008c00989b3042e00641004015801e00ec7a84013802a003c0008023052a00640318021005e004c01a8f511a7615f473240198032000200ac00f0046004c01a8ca71ea239940f28d3a8027003c0118f5100263cf47a983f507fe082c10e83c3096604541658f5b1a7616341378de5005e11fc1b58347094e00a2009c00f0046004c0178f53194e3d6c2f480151eba028473280f11a7604dc235908701c6) (q (ReplayFast.packedGroup 3 0x1c00280010012212c0058125117e080a005c003000a001c000884b028a07ec0b84009800a000c0588000800f001401e8000800b005c001c00b001200340458009001a008c02c8003000a001c007870b00d1003e0008023003a3d2c00680bf01823d12003c00f000a008c006872f076e012c0038295025e39b40078023076e012c3978e73001e05440004007827e0002002c001001e0074011800d1e8234fc00385a51cd20a94002825101823dba001c00900b2008c01780030fa61d4c1b6843d002600443978e6a8023008c017800d0fa60db43a9843d00260164008872d1ce5004e00780231eea3db4008c6ef0e02) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32704 : (runProg 6 (evenMask 217) (s32704,get4 s32704 0) p32704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h71 h74 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := (R u71 Z300 71)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32704 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5186,(R Z7742 u116 116),(R u65 Z20 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6228 u74 74) u123 123),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),(R Z6832 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,Z7340,Z3108,Z3108⟩⟩,⟨⟨(R Z377 u7 7),Z5477,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1440 96),(R Z6396 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2226 99),(R (R Z6933 u77 77) u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3433,(R Z7429 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨(R u32 Z1578 32),(R Z6608 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R (R Z7186 u74 74) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3876,(R Z7527 u119 119),Z3876,Z3876⟩⟩,⟨⟨Z1095,(R (R Z5961 u68 68) u74 74),Z1095,Z1095⟩,⟨Z1844,(R (R Z6761 u68 68) u74 74),Z1844,Z1844⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7265 u74 74),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z5039,(R (R Z7623 u83 83) u119 119),Z5039,Z5039⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5259,(R Z7763 u119 119),(R u3 Z150 3)⟩,⟨Z1316,(R Z6294 u77 77),Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R (R Z6857 u68 68) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3158,Z7370,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5557,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1480,(R Z6423 u83 83),Z1480,Z1480⟩,⟨(R u112 Z2273 112),(R Z6957 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3528,(R (R Z7449 u77 77) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5780,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z6652,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),(R Z7203 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4773,(R Z7557 u119 119),Z4773,Z4773⟩⟩,⟨⟨Z1125,(R Z6003 u68 68),Z1125,Z1125⟩,⟨Z1924,(R (R Z6779 u68 68) u77 77),Z1924,Z1924⟩,⟨Z2844,(R Z7284 u74 74),Z2844,Z2844⟩,⟨Z5072,Z7649,Z5072,Z5072⟩⟩⟩,⟨⟨⟨Z267,Z5323,(R (R Z7821 u116 116) u123 123),Z267⟩,⟨(R Z1356 u74 74),(R Z6319 u77 77),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2140,(R (R Z6874 u68 68) u119 119),Z2140,Z2140⟩,⟨Z3222,Z7389,Z3222,Z3222⟩⟩,⟨⟨Z565,Z5603,Z565,Z565⟩,⟨(R Z1513 u77 77),Z6464,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨Z2307,Z6984,Z2307,Z2307⟩,⟨Z3656,(R (R (R Z7477 u77 77) u116 116) u123 123),Z3656,Z3656⟩⟩,⟨⟨(R u3 Z942 3),Z5834,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1657 96),(R Z6704 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4871,(R Z7581 u83 83),Z4871,Z4871⟩⟩,⟨⟨Z1146,Z6060,Z1146,Z1146⟩,⟨Z1951,(R Z6796 u68 68),Z1951,Z1951⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7303 u77 77) u119 119),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5112,(R Z7675 u116 116),Z5112,Z5112⟩⟩⟩,⟨⟨⟨Z298,Z5410,Z298,Z298⟩,⟨Z1389,(R (R Z6344 u77 77) u123 123),Z1389,Z1389⟩,⟨Z2176,(R Z6909 u74 74),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7411 u77 77) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z671,Z5671,Z671,Z671⟩,⟨(R u96 Z1546 96),(R Z6517 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2344 u77 77),(R Z7024 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3763,(R (R Z7499 u83 83) u123 123),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z5863,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6727 u68 68) u119 119),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7238 u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4915,(R (R Z7606 u83 83) u116 116),Z4915,Z4915⟩⟩,⟨⟨(R u32 Z1219 32),(R (R Z6183 u74 74) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1975,(R (R (R Z6814 u68 68) u83 83) u119 119),Z1975,Z1975⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7320 u83 83),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨Z5146,Z7707,Z5146,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5192,(R Z7746 u123 123),(R u65 Z67 65)⟩,⟨Z1286,(R Z6243 u83 83),Z1286,Z1286⟩,⟨(R u48 Z2047 48),(R Z6836 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7346,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u71 Z383 71),Z5497,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u96 Z1450 96),(R Z6404 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u123 123),(R Z6939 u77 77),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3439,(R Z7436 u77 77),Z3439,Z3439⟩⟩,⟨⟨(R Z749 u7 7),Z5741,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1599 96),(R Z6621 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R (R Z7190 u74 74) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3880,(R Z7540 u116 116),Z3880,Z3880⟩⟩,⟨⟨Z1101,(R Z5966 u68 68),Z1101,Z1101⟩,⟨Z1871,(R Z6765 u68 68),Z1871,Z1871⟩,⟨(R Z2786 u114 114),(R (R Z7270 u74 74) u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z5056,(R (R (R Z7628 u83 83) u119 119) u123 123),Z5056,Z5056⟩⟩⟩,⟨⟨⟨Z160,Z5265,Z7800,Z160⟩,⟨Z1327,(R (R Z6299 u77 77) u83 83),Z1327,Z1327⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6861 u68 68) u123 123),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3179,Z7374,Z3179,Z3179⟩⟩,⟨⟨Z518,Z5580,Z518,Z518⟩,⟨Z1485,(R (R Z6428 u83 83) u116 116),Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R Z6963 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3589,(R (R Z7462 u77 77) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5791,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),(R (R Z6668 u116 116) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z7208 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4798,(R Z7567 u83 83),Z4798,Z4798⟩⟩,⟨⟨Z1131,(R Z6020 u68 68),Z1131,Z1131⟩,⟨Z1930,(R (R Z6783 u68 68) u77 77),Z1930,Z1930⟩,⟨Z2866,(R (R Z7290 u74 74) u123 123),Z2866,Z2866⟩,⟨Z5082,(R Z7661 u116 116),Z5082,Z5082⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5359,Z7831,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1360,(R Z6324 u77 77),Z1360,Z1360⟩,⟨Z2145,(R (R Z6878 u68 68) u119 119),Z2145,Z2145⟩,⟨Z3235,(R (R Z7398 u77 77) u83 83),Z3235,Z3235⟩⟩,⟨⟨Z591,Z5646,Z591,Z591⟩,⟨(R Z1517 u77 77),Z6476,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨Z2314,(R Z6997 u119 119),Z2314,Z2314⟩,⟨Z3680,(R (R (R Z7484 u77 77) u119 119) u123 123),Z3680,Z3680⟩⟩,⟨⟨Z989,Z5842,Z989,Z989⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6714 u68 68) u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2480 112),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4888,(R Z7585 u83 83),Z4888,Z4888⟩⟩,⟨⟨Z1161,Z6076,Z1161,Z1161⟩,⟨Z1956,(R Z6801 u68 68),Z1956,Z1956⟩,⟨Z2991,(R Z7307 u83 83),Z2991,Z2991⟩,⟨Z5126,(R Z7685 u123 123),Z5126,Z5126⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5416,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R Z1409 u123 123),(R Z6350 u83 83),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2185 u74 74),(R Z6914 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3335,(R (R Z7416 u77 77) u83 83),Z3335,Z3335⟩⟩,⟨⟨Z680,Z5693,Z680,Z680⟩,⟨(R u96 Z1556 96),(R Z6528 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R Z7173 u74 74) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3829,Z7505,Z3829,Z3829⟩⟩,⟨⟨Z1044,Z5867,Z1044,Z1044⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R Z6748 u68 68) u74 74),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨Z2748,(R Z7243 u74 74),Z2748,Z2748⟩,⟨Z4932,(R (R Z7610 u83 83) u123 123),Z4932,Z4932⟩⟩,⟨⟨(R u96 Z1235 96),(R Z6192 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1991,(R Z6818 u68 68),Z1991,Z1991⟩,⟨Z3054,(R Z7325 u83 83),Z3054,Z3054⟩,⟨Z5163,Z7711,Z5163,Z5163⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5211,(R Z7750 u119 119),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1304 u81 81) u121 121),Z6266,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R Z6841 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3134,Z7354,Z3134,Z3134⟩⟩,⟨⟨(R u65 Z452 65),Z5506,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),(R Z6411 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6945 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3455,(R (R Z7440 u77 77) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z777,Z5745,Z777,Z777⟩,⟨(R u96 Z1603 96),Z6627,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R (R Z7195 u74 74) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4745,Z7545,Z4745,Z4745⟩⟩,⟨⟨Z1105,(R (R Z5977 u68 68) u83 83),Z1105,Z1105⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6769 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2807,(R (R Z7274 u74 74) u119 119),Z2807,Z2807⟩,⟨Z5063,Z7633,Z5063,Z5063⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5293,(R Z7807 u116 116),(R u65 Z227 65)⟩,⟨Z1337,(R Z6305 u77 77),Z1337,Z1337⟩,⟨Z2122,(R (R Z6865 u68 68) u119 119),Z2122,Z2122⟩,⟨Z3189,Z7378,Z3189,Z3189⟩⟩,⟨⟨Z550,Z5584,Z550,Z550⟩,⟨Z1490,(R (R Z6436 u83 83) u119 119),Z1490,Z1490⟩,⟨(R u112 Z2287 112),(R (R Z6967 u83 83) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3614,(R (R Z7468 u77 77) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z923,Z5809,Z923,Z923⟩,⟨(R u96 Z1649 96),Z6680,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R Z7212 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4827,(R (R Z7572 u83 83) u116 116),Z4827,Z4827⟩⟩,⟨⟨Z1138,(R Z6044 u77 77),Z1138,Z1138⟩,⟨Z1936,(R (R Z6788 u68 68) u77 77),Z1936,Z1936⟩,⟨(R Z2892 u116 116),(R (R Z7294 u77 77) u83 83),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z5088,(R Z7665 u123 123),Z5088,Z5088⟩⟩⟩,⟨⟨⟨Z287,Z5372,(R (R Z7851 u119 119) u123 123),Z287⟩,⟨Z1370,(R Z6332 u77 77),Z1370,Z1370⟩,⟨Z2156,(R (R Z6883 u68 68) u123 123),Z2156,Z2156⟩,⟨(R (R Z3262 u119 119) u123 123),(R Z7403 u77 77),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z621,Z5654,Z621,Z621⟩,⟨(R u32 Z1522 32),Z6492,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z7015,Z2327,Z2327⟩,⟨Z3716,(R Z7490 u83 83),Z3716,Z3716⟩⟩,⟨⟨Z1002,Z5848,Z1002,Z1002⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6718 u68 68) u83 83),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2484 112),(R Z7230 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4900,(R Z7590 u83 83),Z4900,Z4900⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z6092,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1960,(R Z6805 u68 68),Z1960,Z1960⟩,⟨(R (R Z2996 u114 114) u121 121),Z7312,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z5134,Z7690,Z5134,Z5134⟩⟩⟩,⟨⟨⟨(R u71 Z342 71),Z5453,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨(R u32 Z1414 32),Z6361,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6921,Z2189,Z2189⟩,⟨Z3341,(R (R Z7420 u77 77) u83 83),Z3341,Z3341⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5702,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z6543,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R Z7177 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3860,Z7514,Z3860,Z3860⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5871,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1831,(R (R Z6752 u68 68) u74 74),Z1831,Z1831⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7247 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4978,(R (R Z7614 u83 83) u119 119),Z4978,Z4978⟩⟩,⟨⟨(R u96 Z1242 96),(R Z6205 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6823 u68 68) u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3075,(R Z7329 u83 83),Z3075,Z3075⟩,⟨Z5171,Z7715,Z5171,Z5171⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5231,(R (R Z7755 u116 116) u119 119),(R u3 Z146 3)⟩,⟨Z1310,(R Z6280 u119 119),Z1310,Z1310⟩,⟨(R u112 Z2070 112),(R Z6845 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7358 u119 119),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z475,Z5538,Z475,Z475⟩,⟨Z1474,(R Z6419 u83 83),Z1474,Z1474⟩,⟨(R u48 Z2255 48),Z6951,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3467,(R Z7445 u77 77),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5752,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),(R Z6640 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R (R Z7199 u74 74) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4757,Z7549,Z4757,Z4757⟩⟩,⟨⟨Z1116,(R Z5986 u68 68),Z1116,Z1116⟩,⟨(R Z1919 u97 97),(R Z6774 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2811 u53 53) u183 183),(R (R (R Z7279 u74 74) u116 116) u119 119),(R (R Z2811 u53 53) u183 183),(R (R Z2811 u53 53) u183 183)⟩,⟨Z5068,Z7645,Z5068,Z5068⟩⟩⟩,⟨⟨⟨Z247,Z5306,(R Z7817 u123 123),Z247⟩,⟨Z1348,(R Z6310 u77 77),Z1348,Z1348⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6869 u68 68) u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3207,Z7382,Z3207,Z3207⟩⟩,⟨⟨(R Z560 u67 67),Z5593,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1503,(R Z6448 u83 83),Z1503,Z1503⟩,⟨Z2302,Z6972,Z2302,Z2302⟩,⟨Z3618,(R (R Z7472 u77 77) u123 123),Z3618,Z3618⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5815,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),(R Z6692 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R (R Z7216 u74 74) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4852,(R (R Z7576 u83 83) u123 123),Z4852,Z4852⟩⟩,⟨⟨Z1142,(R Z6051 u83 83),Z1142,Z1142⟩,⟨Z1943,(R (R Z6792 u68 68) u77 77),Z1943,Z1943⟩,⟨Z2962,(R Z7299 u77 77),Z2962,Z2962⟩,⟨Z5101,(R Z7669 u119 119),Z5101,Z5101⟩⟩⟩,⟨⟨⟨Z294,Z5397,Z294,Z294⟩,⟨Z1375,(R Z6340 u77 77),Z1375,Z1375⟩,⟨Z2165,(R (R Z6904 u74 74) u83 83),Z2165,Z2165⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7407 u77 77) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5662,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1532 32),Z6506,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z7019,Z2335,Z2335⟩,⟨Z3759,(R (R Z7495 u83 83) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z1015,Z5854,Z1015,Z1015⟩,⟨Z1756,(R Z6723 u68 68),Z1756,Z1756⟩,⟨Z2646,(R (R Z7234 u74 74) u119 119),Z2646,Z2646⟩,⟨Z4904,(R Z7594 u83 83),Z4904,Z4904⟩⟩,⟨⟨(R u32 Z1212 32),(R (R Z6174 u74 74) u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,(R (R Z6810 u68 68) u83 83),Z1971,Z1971⟩,⟨Z3006,(R Z7316 u119 119),Z3006,Z3006⟩,⟨Z5141,Z7694,Z5141,Z5141⟩⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),Z5462,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u32 Z1426 32),Z6384,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,Z6927,Z2208,Z2208⟩,⟨Z3395,(R Z7424 u77 77),Z3395,Z3395⟩⟩,⟨⟨(R Z723 u74 74),Z5720,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z6560,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R (R Z7182 u74 74) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3864,Z7523,Z3864,Z3864⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z5953 u68 68),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1837,(R (R Z6757 u68 68) u74 74),Z1837,Z1837⟩,⟨Z2774,(R Z7252 u74 74),Z2774,Z2774⟩,⟨Z5015,(R (R Z7618 u83 83) u116 116),Z5015,Z5015⟩⟩,⟨⟨Z1254,(R (R Z6220 u74 74) u119 119),Z1254,Z1254⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z6827 u68 68) u123 123),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7335,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,⟨Z5182,(R Z7723 u119 119),Z5182,Z5182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5189,Z7743,(R u65 Z21 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6236 u77 77),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2041 48),(R (R Z6833 u68 68) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R Z7341 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R Z378 u7 7),Z5480,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1444 96),Z6398,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,(R Z6934 u77 77),Z2228,Z2228⟩,⟨Z3434,(R Z7431 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z743,Z5731,Z743,Z743⟩,⟨(R u32 Z1580 32),Z6612,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z7187 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3877,Z7528,Z3877,Z3877⟩⟩,⟨⟨Z1096,(R (R Z5962 u68 68) u74 74),Z1096,Z1096⟩,⟨(R u99 Z1845 99),(R (R (R Z6762 u68 68) u74 74) u123 123),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7266 u74 74) u116 116),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z5045,(R Z7624 u83 83),Z5045,Z5045⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5260,Z7767,(R u3 Z151 3)⟩,⟨Z1317,(R Z6296 u77 77),Z1317,Z1317⟩,⟨Z2083,(R Z6858 u68 68),Z2083,Z2083⟩,⟨Z3163,(R Z7371 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5566,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1481,(R Z6424 u83 83),Z1481,Z1481⟩,⟨(R u112 Z2274 112),(R Z6959 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3531,(R Z7450 u77 77),Z3531,Z3531⟩⟩,⟨⟨Z883,Z5785,Z883,Z883⟩,⟨(R u32 Z1642 32),(R Z6656 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z7204 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4779,(R Z7559 u123 123),Z4779,Z4779⟩⟩,⟨⟨Z1126,(R Z6004 u68 68),Z1126,Z1126⟩,⟨Z1925,(R (R (R Z6780 u68 68) u77 77) u83 83),Z1925,Z1925⟩,⟨Z2852,(R (R Z7285 u74 74) u123 123),Z2852,Z2852⟩,⟨Z5073,(R Z7650 u123 123),Z5073,Z5073⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5339,Z7824,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1357 u74 74),(R Z6320 u77 77),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2141,(R Z6875 u68 68),Z2141,Z2141⟩,⟨Z3228,Z7391,Z3228,Z3228⟩⟩,⟨⟨Z567,Z5624,Z567,Z567⟩,⟨Z1514,Z6466,Z1514,Z1514⟩,⟨Z2308,Z6985,Z2308,Z2308⟩,⟨Z3660,(R (R Z7479 u77 77) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R u3 Z944 3),Z5835,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1658 96),Z6708,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R (R Z7222 u74 74) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4874,(R (R Z7582 u83 83) u116 116),Z4874,Z4874⟩⟩,⟨⟨Z1147,Z6064,Z1147,Z1147⟩,⟨Z1953,(R Z6798 u68 68),Z1953,Z1953⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7304 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5114,(R (R Z7676 u116 116) u123 123),Z5114,Z5114⟩⟩⟩,⟨⟨⟨Z299,Z5411,Z299,Z299⟩,⟨Z1398,(R Z6346 u77 77),Z1398,Z1398⟩,⟨Z2179,(R Z6910 u74 74),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7412 u77 77) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z676,Z5679,Z676,Z676⟩,⟨(R u96 Z1547 96),(R Z6519 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u77 77),(R (R Z7025 u116 116) u123 123),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3764,(R Z7500 u83 83),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z5864,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R u99 Z1796 99),(R Z6728 u68 68),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7240 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4916,(R Z7607 u83 83),Z4916,Z4916⟩⟩,⟨⟨(R u32 Z1221 32),(R (R Z6184 u74 74) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,(R (R Z6815 u68 68) u83 83),Z1976,Z1976⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7321 u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨Z5147,(R Z7708 u119 119),Z5147,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5193,Z7747,(R u65 Z68 65)⟩,⟨Z1292,(R Z6244 u83 83),Z1292,Z1292⟩,⟨(R u48 Z2048 48),(R (R Z6837 u68 68) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7347 u116 116),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z405 u68 68),Z5501,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1451 96),(R Z6408 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R (R Z6940 u77 77) u116 116),Z2242,Z2242⟩,⟨Z3451,(R Z7437 u77 77),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z767 71),Z5742,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R u96 Z1600 96),(R Z6623 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R (R Z7191 u74 74) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3881,Z7541,Z3881,Z3881⟩⟩,⟨⟨Z1102,(R Z5968 u68 68),Z1102,Z1102⟩,⟨Z1873,(R (R Z6766 u68 68) u83 83),Z1873,Z1873⟩,⟨Z2795,(R Z7271 u74 74),Z2795,Z2795⟩,⟨Z5058,(R (R Z7630 u83 83) u123 123),Z5058,Z5058⟩⟩⟩,⟨⟨⟨Z161,Z5266,Z7802,Z161⟩,⟨Z1329,(R (R Z6300 u77 77) u83 83),Z1329,Z1329⟩,⟨Z2110,(R Z6862 u68 68),Z2110,Z2110⟩,⟨Z3181,(R Z7375 u123 123),Z3181,Z3181⟩⟩,⟨⟨Z519,Z5581,Z519,Z519⟩,⟨Z1486,(R Z6429 u83 83),Z1486,Z1486⟩,⟨(R u112 Z2281 112),(R Z6964 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3591,(R (R Z7464 u77 77) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5792,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1646 96),(R Z6670 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R Z7209 u74 74) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4806,(R Z7568 u83 83),Z4806,Z4806⟩⟩,⟨⟨Z1133,(R (R Z6024 u68 68) u123 123),Z1133,Z1133⟩,⟨Z1931,(R (R Z6785 u68 68) u77 77),Z1931,Z1931⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7291 u74 74),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z5083,Z7662,Z5083,Z5083⟩⟩⟩,⟨⟨⟨Z283,Z5360,(R (R Z7833 u116 116) u119 119),Z283⟩,⟨Z1362,(R (R Z6326 u77 77) u116 116),Z1362,Z1362⟩,⟨Z2146,(R (R Z6880 u68 68) u119 119),Z2146,Z2146⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7399 u77 77),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z614 u74 74),Z5649,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1518 u77 77),(R Z6480 u119 119),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨Z2315,Z6998,Z2315,Z2315⟩,⟨Z3684,(R (R Z7485 u77 77) u119 119),Z3684,Z3684⟩⟩,⟨⟨Z992,Z5843,Z992,Z992⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6715 u68 68),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2481 112),(R (R Z7226 u74 74) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4892,(R (R Z7586 u83 83) u123 123),Z4892,Z4892⟩⟩,⟨⟨Z1163,(R Z6080 u116 116),Z1163,Z1163⟩,⟨Z1957,(R (R Z6802 u68 68) u119 119),Z1957,Z1957⟩,⟨(R (R Z2993 u114 114) u121 121),Z7308,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z5127,Z7686,Z5127,Z5127⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5417,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6351 u83 83),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R Z2186 u74 74),(R Z6916 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3337,(R (R (R Z7417 u77 77) u83 83) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z694,Z5698,Z694,Z694⟩,⟨(R u96 Z1557 96),Z6532,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7174 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3830,Z7507,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5868,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R (R Z6749 u68 68) u74 74) u77 77),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2749,(R (R Z7244 u74 74) u119 119),Z2749,Z2749⟩,⟨Z4946,(R Z7611 u83 83),Z4946,Z4946⟩⟩,⟨⟨(R u96 Z1236 96),(R Z6196 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1999 u7 7) u35 35),(R Z6819 u68 68),(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,⟨Z3056,(R (R Z7326 u83 83) u116 116),Z3056,Z3056⟩,⟨Z5164,(R Z7712 u116 116),Z5164,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5213,Z7751,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6272 u116 116),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R (R Z6842 u68 68) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,Z7355,Z3141,Z3141⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5508,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u96 Z1458 96),(R Z6412 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z6946 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3456,(R Z7441 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5746,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z6628,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7196 u74 74) u77 77) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4746,(R Z7546 u116 116),Z4746,Z4746⟩⟩,⟨⟨Z1111,(R (R Z5978 u68 68) u83 83),Z1111,Z1111⟩,⟨Z1899,(R Z6771 u68 68),Z1899,Z1899⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7276 u74 74) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z5064,Z7635,Z5064,Z5064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5303,(R Z7810 u123 123),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1338,(R Z6306 u77 77),Z1338,Z1338⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6866 u68 68),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3192,(R Z7379 u119 119),Z3192,Z3192⟩⟩,⟨⟨Z551,Z5585,Z551,Z551⟩,⟨Z1491,(R Z6440 u83 83),Z1491,Z1491⟩,⟨Z2295,(R Z6968 u83 83),Z2295,Z2295⟩,⟨Z3615,(R Z7469 u77 77),Z3615,Z3615⟩⟩,⟨⟨Z926,Z5810,Z926,Z926⟩,⟨(R u96 Z1650 96),(R Z6684 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R (R Z7213 u74 74) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4833,(R Z7573 u83 83),Z4833,Z4833⟩⟩,⟨⟨Z1139,Z6045,Z1139,Z1139⟩,⟨Z1937,(R (R (R Z6789 u68 68) u77 77) u119 119),Z1937,Z1937⟩,⟨Z2946,(R Z7295 u77 77),Z2946,Z2946⟩,⟨Z5091,Z7666,Z5091,Z5091⟩⟩⟩,⟨⟨⟨Z289,Z5381,Z289,Z289⟩,⟨Z1371,(R (R Z6334 u77 77) u119 119),Z1371,Z1371⟩,⟨Z2159,(R Z6901 u74 74),Z2159,Z2159⟩,⟨Z3264,(R Z7404 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z622,Z5656,Z622,Z622⟩,⟨(R u32 Z1523 32),Z6496,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R Z7016 u116 116),Z2329,Z2329⟩,⟨Z3719,(R Z7491 u83 83),Z3719,Z3719⟩⟩,⟨⟨Z1005,Z5849,Z1005,Z1005⟩,⟨Z1749,(R Z6719 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R Z7231 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4901,(R (R Z7591 u83 83) u116 116),Z4901,Z4901⟩⟩,⟨⟨Z1201,(R Z6096 u123 123),Z1201,Z1201⟩,⟨Z1962,(R (R Z6806 u68 68) u83 83),Z1962,Z1962⟩,⟨(R (R Z2997 u114 114) u121 121),Z7313,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z5137,(R Z7691 u116 116),Z5137,Z5137⟩⟩⟩,⟨⟨⟨(R u71 (R Z347 u67 67) 71),Z5455,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u32 Z1420 32),Z6363,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,Z6924,Z2192,Z2192⟩,⟨Z3343,(R (R (R Z7421 u77 77) u83 83) u123 123),Z3343,Z3343⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5704,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1561 96),(R Z6548 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7178 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3861,Z7515,Z3861,Z3861⟩⟩,⟨⟨Z1070,Z5872,Z1070,Z1070⟩,⟨Z1832,(R (R Z6753 u68 68) u74 74),Z1832,Z1832⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7249 u74 74),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z5001,(R Z7615 u83 83),Z5001,Z5001⟩⟩,⟨⟨(R u96 Z1244 96),(R Z6208 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2014 99),(R Z6824 u68 68),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3077,(R (R Z7330 u83 83) u123 123),Z3077,Z3077⟩,⟨Z5172,(R Z7716 u123 123),Z5172,Z5172⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5242,(R Z7756 u116 116),(R u3 Z147 3)⟩,⟨Z1313,(R Z6286 u123 123),Z1313,Z1313⟩,⟨(R u112 Z2071 112),(R (R Z6846 u68 68) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3155 u117 117),Z7359,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z478,Z5540,Z478,Z478⟩,⟨Z1475,(R Z6420 u83 83),Z1475,Z1475⟩,⟨(R u48 Z2259 48),(R Z6953 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3510,(R Z7446 u77 77),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5760,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z6644,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7200 u74 74) u77 77) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4761,(R Z7550 u123 123),Z4761,Z4761⟩⟩,⟨⟨Z1119,(R Z5999 u68 68),Z1119,Z1119⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6775 u68 68) u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7280 u74 74) u116 116),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z5069,(R Z7646 u116 116),Z5069,Z5069⟩⟩⟩,⟨⟨⟨Z261,Z5309,(R Z7818 u116 116),Z261⟩,⟨Z1351,(R Z6312 u77 77),Z1351,Z1351⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z6870 u68 68) u116 116) u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3208,(R (R Z7384 u116 116) u119 119),Z3208,Z3208⟩⟩,⟨⟨(R Z562 u67 67),Z5594,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1505,Z6452,Z1505,Z1505⟩,⟨Z2303,Z6975,Z2303,Z2303⟩,⟨Z3619,(R (R Z7474 u77 77) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5816,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),(R (R Z6696 u119 119) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R (R Z7217 u74 74) u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4854,(R Z7577 u83 83),Z4854,Z4854⟩⟩,⟨⟨Z1143,(R Z6052 u83 83),Z1143,Z1143⟩,⟨Z1946,(R (R Z6793 u68 68) u83 83),Z1946,Z1946⟩,⟨Z2965,(R Z7300 u77 77),Z2965,Z2965⟩,⟨Z5102,Z7670,Z5102,Z5102⟩⟩⟩,⟨⟨⟨Z295,Z5406,Z295,Z295⟩,⟨Z1376,(R (R Z6341 u77 77) u123 123),Z1376,Z1376⟩,⟨Z2167,(R Z6905 u74 74),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7408 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5667,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1533 32),Z6508,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,Z7021,Z2338,Z2338⟩,⟨Z3760,(R Z7496 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5855,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6724 u68 68),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2647,(R Z7235 u74 74),Z2647,Z2647⟩,⟨Z4905,(R (R Z7595 u83 83) u123 123),Z4905,Z4905⟩⟩,⟨⟨(R u32 Z1215 32),(R (R Z6176 u74 74) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,(R (R Z6811 u68 68) u83 83),Z1972,Z1972⟩,⟨Z3009,Z7317,Z3009,Z3009⟩,⟨Z5143,Z7696,Z5143,Z5143⟩⟩⟩,⟨⟨⟨(R u71 (R Z352 u67 67) 71),Z5463,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u32 Z1430 32),(R Z6387 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2214 u35 35),Z6929,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3397,(R Z7426 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z724,Z5721,Z724,Z724⟩,⟨(R u32 Z1575 32),(R Z6564 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7183 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3873,Z7524,Z3873,Z3873⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z5954 u68 68),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1838,(R (R (R Z6758 u68 68) u74 74) u116 116),Z1838,Z1838⟩,⟨Z2775,(R (R Z7253 u74 74) u119 119),Z2775,Z2775⟩,⟨Z5026,(R (R Z7620 u83 83) u116 116),Z5026,Z5026⟩⟩,⟨⟨Z1255,(R Z6224 u74 74),Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z6828 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3101 u123 123),Z7336,(R Z3101 u123 123),(R Z3101 u123 123)⟩,⟨Z5183,(R Z7727 u119 119),Z5183,Z5183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5190,(R Z7744 u119 119),(R u65 Z28 65)⟩,⟨Z1281,(R Z6241 u83 83),Z1281,Z1281⟩,⟨(R u48 Z2044 48),(R Z6834 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,Z7343,Z3115,Z3115⟩⟩,⟨⟨Z379,Z5488,Z379,Z379⟩,⟨(R u96 Z1445 96),Z6400,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u99 Z2230 99),(R Z6935 u77 77),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3436,(R (R Z7432 u77 77) u123 123),Z3436,Z3436⟩⟩,⟨⟨Z747,Z5733,Z747,Z747⟩,⟨(R u32 Z1581 32),(R Z6616 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),(R (R Z7188 u74 74) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3878,(R Z7529 u123 123),Z3878,Z3878⟩⟩,⟨⟨Z1099,(R (R Z5963 u68 68) u74 74),Z1099,Z1099⟩,⟨(R u99 Z1846 99),(R (R Z6763 u68 68) u74 74),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7267 u74 74),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z5047,(R Z7626 u83 83),Z5047,Z5047⟩⟩⟩,⟨⟨⟨Z158,Z5263,Z7798,Z158⟩,⟨Z1321,(R (R Z6297 u77 77) u83 83),Z1321,Z1321⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6859 u68 68) u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3175,Z7372,Z3175,Z3175⟩⟩,⟨⟨Z512,Z5573,Z512,Z512⟩,⟨Z1483,(R (R Z6425 u83 83) u116 116),Z1483,Z1483⟩,⟨(R u112 Z2275 112),(R Z6960 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3533,(R Z7452 u77 77),Z3533,Z3533⟩⟩,⟨⟨Z894,Z5787,Z894,Z894⟩,⟨(R u96 Z1643 96),(R (R Z6660 u116 116) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z7205 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4784,(R Z7561 u119 119),Z4784,Z4784⟩⟩,⟨⟨Z1127,(R (R Z6008 u68 68) u116 116),Z1127,Z1127⟩,⟨Z1927,(R (R Z6781 u68 68) u77 77),Z1927,Z1927⟩,⟨Z2853,(R Z7286 u74 74),Z2853,Z2853⟩,⟨Z5080,Z7651,Z5080,Z5080⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5353,(R Z7825 u123 123),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1358 u74 74),(R Z6321 u77 77),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2143,(R (R Z6876 u68 68) u123 123),Z2143,Z2143⟩,⟨Z3229,(R Z7392 u119 119),Z3229,Z3229⟩⟩,⟨⟨Z588,Z5643,Z588,Z588⟩,⟨(R Z1515 u77 77),Z6468,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2312,Z6987,Z2312,Z2312⟩,⟨Z3672,(R (R Z7481 u77 77) u123 123),Z3672,Z3672⟩⟩,⟨⟨(R u3 Z953 3),Z5837,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1712,(R Z6709 u123 123),Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4875,(R Z7583 u83 83),Z4875,Z4875⟩⟩,⟨⟨Z1148,Z6070,Z1148,Z1148⟩,⟨Z1954,(R Z6799 u68 68),Z1954,Z1954⟩,⟨Z2985,(R (R Z7305 u77 77) u123 123),Z2985,Z2985⟩,⟨Z5116,Z7679,Z5116,Z5116⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5413,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1407 u83 83),(R Z6348 u77 77),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2183,(R (R Z6911 u74 74) u116 116),Z2183,Z2183⟩,⟨Z3331,(R (R Z7413 u77 77) u83 83),Z3331,Z3331⟩⟩,⟨⟨Z677,Z5682,Z677,Z677⟩,⟨(R u96 Z1548 96),(R Z6520 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2346 u77 77),(R Z7031 u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3827,Z7502,Z3827,Z3827⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5865,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R Z6729 u68 68) u123 123),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7241 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4920,(R (R Z7608 u83 83) u119 119),Z4920,Z4920⟩⟩,⟨⟨(R u96 Z1229 96),(R Z6188 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,(R (R (R Z6816 u68 68) u83 83) u123 123),Z1977,Z1977⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7322 u83 83),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z5160,Z7709,Z5160,Z5160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5203,(R Z7748 u116 116),(R u65 Z71 65)⟩,⟨(R Z1301 u81 81),Z6252,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2050 48),(R Z6838 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7349 u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z446 65),Z5502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1452 96),(R Z6409 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z6941 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3452,(R (R Z7438 u77 77) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z768 71),Z5743,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u96 Z1601 96),(R Z6624 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R (R Z7192 u74 74) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3886,Z7543,Z3886,Z3886⟩⟩,⟨⟨Z1103,(R (R Z5970 u68 68) u77 77),Z1103,Z1103⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6767 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2796,(R (R Z7272 u74 74) u116 116),Z2796,Z2796⟩,⟨Z5061,(R Z7631 u83 83),Z5061,Z5061⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5267,(R (R Z7804 u116 116) u119 119),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1333,(R Z6302 u77 77),Z1333,Z1333⟩,⟨Z2113,(R (R Z6863 u68 68) u116 116),Z2113,Z2113⟩,⟨Z3182,Z7376,Z3182,Z3182⟩⟩,⟨⟨Z522,Z5582,Z522,Z522⟩,⟨Z1488,(R Z6431 u83 83),Z1488,Z1488⟩,⟨(R u112 Z2285 112),(R (R Z6965 u83 83) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3595,(R Z7465 u77 77),Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5794,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1647 96),(R Z6672 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R Z7210 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4812,(R Z7570 u83 83),Z4812,Z4812⟩⟩,⟨⟨Z1134,(R Z6036 u74 74),Z1134,Z1134⟩,⟨Z1932,(R (R Z6786 u68 68) u77 77),Z1932,Z1932⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7292 u74 74) u123 123),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z5085,(R Z7663 u119 119),Z5085,Z5085⟩⟩⟩,⟨⟨⟨Z285,Z5362,(R (R Z7837 u116 116) u119 119),Z285⟩,⟨Z1364,(R (R Z6328 u77 77) u116 116),Z1364,Z1364⟩,⟨Z2151,(R (R Z6881 u68 68) u123 123),Z2151,Z2151⟩,⟨(R (R Z3259 u119 119) u123 123),(R Z7400 u77 77),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R Z616 u68 68),Z5652,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1520 32),Z6484,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z7009,Z2319,Z2319⟩,⟨Z3708,(R (R Z7488 u77 77) u123 123),Z3708,Z3708⟩⟩,⟨⟨Z993,Z5844,Z993,Z993⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6716 u68 68) u77 77),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R Z7227 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4896,(R Z7587 u83 83),Z4896,Z4896⟩⟩,⟨⟨(R u71 Z1177 71),Z6084,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1958,(R Z6803 u68 68),Z1958,Z1958⟩,⟨(R (R Z2994 u114 114) u121 121),Z7309,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z5129,(R Z7687 u123 123),Z5129,Z5129⟩⟩⟩,⟨⟨⟨(R u71 Z340 71),Z5427,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6352 u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2187 u74 74),(R Z6917 u77 77),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3339,(R (R Z7418 u77 77) u83 83),Z3339,Z3339⟩⟩,⟨⟨Z695,Z5699,Z695,Z695⟩,⟨(R u96 Z1558 96),Z6538,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7175 u74 74) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3831,(R Z7510 u123 123),Z3831,Z3831⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5869,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R (R Z6750 u68 68) u74 74),Z1818,Z1818⟩,⟨Z2750,(R Z7245 u74 74),Z2750,Z2750⟩,⟨Z4948,(R (R Z7612 u83 83) u116 116),Z4948,Z4948⟩⟩,⟨⟨(R u96 Z1238 96),(R Z6202 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2002 u7 7) u35 35),(R Z6821 u68 68),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨Z3060,(R Z7327 u83 83),Z3060,Z3060⟩,⟨Z5167,Z7713,Z5167,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5217,(R Z7752 u123 123),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1306 u81 81) u121 121),Z6274,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6843 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3147,(R Z7356 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z471,Z5528,Z471,Z471⟩,⟨Z1466,(R Z6417 u83 83),Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6947,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3460,(R (R Z7442 u77 77) u123 123),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5749,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6632 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R Z7197 u74 74) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4751,Z7547,Z4751,Z4751⟩⟩,⟨⟨Z1114,(R (R Z5979 u68 68) u83 83),Z1114,Z1114⟩,⟨Z1906,(R Z6772 u68 68),Z1906,Z1906⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7277 u74 74),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z5065,Z7636,Z5065,Z5065⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5304,(R Z7815 u123 123),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1340,(R Z6307 u77 77),Z1340,Z1340⟩,⟨(R Z2131 u97 97),(R (R Z6867 u68 68) u123 123),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3202,Z7380,Z3202,Z3202⟩⟩,⟨⟨Z557,Z5586,Z557,Z557⟩,⟨Z1497,(R (R Z6442 u83 83) u123 123),Z1497,Z1497⟩,⟨Z2300,(R (R Z6969 u83 83) u123 123),Z2300,Z2300⟩,⟨Z3616,(R (R Z7470 u77 77) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R Z930 u81 81),Z5813,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1651 96),Z6686,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R Z7214 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4848,(R (R Z7574 u83 83) u119 119),Z4848,Z4848⟩⟩,⟨⟨Z1140,(R Z6049 u83 83),Z1140,Z1140⟩,⟨Z1941,(R (R Z6790 u68 68) u77 77),Z1941,Z1941⟩,⟨Z2958,(R Z7296 u77 77),Z2958,Z2958⟩,⟨Z5096,(R Z7667 u116 116),Z5096,Z5096⟩⟩⟩,⟨⟨⟨Z292,Z5386,Z292,Z292⟩,⟨Z1373,(R (R Z6336 u77 77) u119 119),Z1373,Z1373⟩,⟨Z2162,(R (R Z6902 u74 74) u77 77),Z2162,Z2162⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7405 u77 77) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z628,Z5658,Z628,Z628⟩,⟨(R u32 Z1530 32),Z6502,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,Z7017,Z2332,Z2332⟩,⟨Z3735,(R Z7493 u83 83),Z3735,Z3735⟩⟩,⟨⟨Z1008,Z5852,Z1008,Z1008⟩,⟨Z1751,(R Z6720 u68 68),Z1751,Z1751⟩,⟨(R u112 Z2487 112),(R (R Z7232 u74 74) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4902,(R Z7592 u83 83),Z4902,Z4902⟩⟩,⟨⟨(R u32 Z1209 32),Z6100,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,(R (R Z6807 u68 68) u83 83),Z1967,Z1967⟩,⟨(R Z2998 u114 114),(R Z7314 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z5138,Z7692,Z5138,Z5138⟩⟩⟩,⟨⟨⟨(R u71 (R Z348 u67 67) 71),Z5459,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨(R u32 Z1424 32),Z6372,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,Z6925,Z2201,Z2201⟩,⟨Z3393,(R (R Z7422 u77 77) u83 83),Z3393,Z3393⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5706,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1572,Z6552,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R Z7180 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3862,(R Z7516 u116 116),Z3862,Z3862⟩⟩,⟨⟨Z1076,Z5879,Z1076,Z1076⟩,⟨Z1833,(R (R Z6754 u68 68) u74 74),Z1833,Z1833⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7250 u74 74),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z5007,(R (R Z7616 u83 83) u123 123),Z5007,Z5007⟩⟩,⟨⟨(R u96 Z1245 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z6825 u68 68) u119 119),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3078,(R Z7331 u83 83),Z3078,Z3078⟩,⟨Z5175,Z7717,Z5175,Z5175⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5247,(R Z7758 u116 116),(R u3 Z148 3)⟩,⟨Z1314,(R Z6288 u123 123),Z1314,Z1314⟩,⟨(R u112 Z2073 112),(R Z6847 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7360 u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5541,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1477,(R Z6421 u83 83),Z1477,Z1477⟩,⟨(R u48 Z2261 48),Z6954,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3512,(R (R Z7447 u77 77) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5777,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6646 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),(R (R Z7201 u74 74) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4763,Z7551,Z4763,Z4763⟩⟩,⟨⟨Z1121,(R Z6001 u68 68),Z1121,Z1121⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6777 u68 68) u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2840,(R (R (R Z7281 u74 74) u116 116) u123 123),Z2840,Z2840⟩,⟨Z5070,Z7647,Z5070,Z5070⟩⟩⟩,⟨⟨⟨Z262,Z5312,(R (R Z7819 u116 116) u119 119),Z262⟩,⟨(R Z1354 u74 74),(R Z6317 u77 77),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2136,(R (R Z6871 u68 68) u116 116),Z2136,Z2136⟩,⟨Z3210,(R (R Z7386 u116 116) u123 123),Z3210,Z3210⟩⟩,⟨⟨(R Z563 u67 67),Z5596,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1507,Z6456,Z1507,Z1507⟩,⟨Z2304,Z6979,Z2304,Z2304⟩,⟨Z3620,(R (R (R Z7475 u77 77) u116 116) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5831,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),(R Z6698 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R (R Z7219 u74 74) u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4857,(R Z7578 u83 83),Z4857,Z4857⟩⟩,⟨⟨Z1144,Z6056,Z1144,Z1144⟩,⟨Z1948,(R Z6794 u68 68),Z1948,Z1948⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7301 u77 77) u116 116),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5109,(R Z7671 u123 123),Z5109,Z5109⟩⟩⟩,⟨⟨⟨Z296,Z5408,Z296,Z296⟩,⟨Z1378,(R (R Z6342 u77 77) u123 123),Z1378,Z1378⟩,⟨Z2168,(R Z6906 u74 74),Z2168,Z2168⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7409 u77 77) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5668,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1534 32),(R Z6512 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,(R Z7022 u116 116),Z2342,Z2342⟩,⟨Z3761,(R (R Z7497 u83 83) u119 119),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5856,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6725 u68 68) u116 116),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2648,(R (R Z7236 u74 74) u123 123),Z2648,Z2648⟩,⟨Z4906,(R Z7596 u83 83),Z4906,Z4906⟩⟩,⟨⟨(R u32 Z1216 32),(R Z6180 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1973,(R (R (R Z6812 u68 68) u83 83) u116 116),Z1973,Z1973⟩,⟨Z3018,(R Z7318 u123 123),Z3018,Z3018⟩,⟨Z5144,Z7705,Z5144,Z5144⟩⟩⟩,⟨⟨⟨Z365,Z5473,Z365,Z365⟩,⟨(R u32 Z1431 32),(R Z6388 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2217 99),(R Z6930 u123 123),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3399,(R Z7427 u77 77),Z3399,Z3399⟩⟩,⟨⟨Z736,Z5723,Z736,Z736⟩,⟨(R u32 Z1576 32),Z6602,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z7184 u74 74) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3874,(R Z7525 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z5955 u68 68),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1840 u35 35),(R (R Z6759 u68 68) u74 74),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2776,(R (R Z7255 u74 74) u123 123),Z2776,Z2776⟩,⟨Z5028,(R (R (R Z7621 u83 83) u116 116) u123 123),Z5028,Z5028⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6225 u74 74) u123 123),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2035 48),(R Z6829 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7337 u116 116),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨Z5184,(R Z7730 u123 123),Z5184,Z5184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5191,Z7745,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1283,(R Z6242 u83 83),Z1283,Z1283⟩,⟨(R u48 Z2045 48),(R (R Z6835 u68 68) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,Z7345,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z382 71),Z5489,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u96 Z1446 96),(R Z6402 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2233 99),(R Z6936 u77 77),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3437,(R Z7434 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R Z748 u7 7),Z5738,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1582 32),Z6620,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7189 u74 74) u77 77) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3879,Z7539,Z3879,Z3879⟩⟩,⟨⟨Z1100,(R (R Z5964 u68 68) u74 74),Z1100,Z1100⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z6764 u68 68) u77 77),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7269 u74 74),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z5053,(R (R Z7627 u83 83) u119 119),Z5053,Z5053⟩⟩⟩,⟨⟨⟨Z159,Z5264,(R Z7799 u119 119),Z159⟩,⟨Z1326,(R (R Z6298 u77 77) u83 83),Z1326,Z1326⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6860 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3176,(R Z7373 u119 119),Z3176,Z3176⟩⟩,⟨⟨(R u3 Z517 3),Z5577,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1484,(R (R Z6426 u83 83) u116 116),Z1484,Z1484⟩,⟨(R u112 Z2279 112),(R Z6961 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3566,(R Z7461 u77 77),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5788,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),(R Z6664 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R Z7207 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4794,(R (R Z7562 u119 119) u123 123),Z4794,Z4794⟩⟩,⟨⟨Z1128,(R Z6012 u68 68),Z1128,Z1128⟩,⟨Z1929,(R (R Z6782 u68 68) u77 77),Z1929,Z1929⟩,⟨Z2865,(R (R (R Z7288 u74 74) u119 119) u123 123),Z2865,Z2865⟩,⟨Z5081,Z7660,Z5081,Z5081⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5358,(R (R Z7828 u119 119) u123 123),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1359 u74 74),(R Z6322 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,(R Z6877 u68 68),Z2144,Z2144⟩,⟨Z3234,(R (R Z7393 u119 119) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z590,Z5644,Z590,Z590⟩,⟨(R Z1516 u77 77),(R Z6472 u116 116),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2313,Z6994,Z2313,Z2313⟩,⟨Z3677,(R (R Z7483 u77 77) u119 119),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5841,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1723,(R Z6712 u123 123),Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4884,(R (R Z7584 u83 83) u119 119),Z4884,Z4884⟩⟩,⟨⟨Z1152,Z6072,Z1152,Z1152⟩,⟨Z1955,(R (R Z6800 u68 68) u116 116),Z1955,Z1955⟩,⟨Z2988,(R Z7306 u77 77),Z2988,Z2988⟩,⟨Z5123,(R Z7682 u119 119),Z5123,Z5123⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5414,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6349 u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2184 u74 74),(R Z6912 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3333,(R (R Z7415 u77 77) u83 83),Z3333,Z3333⟩⟩,⟨⟨Z679,Z5692,Z679,Z679⟩,⟨(R u96 Z1549 96),Z6524,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2347 u77 77),Z7035,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3828,Z7504,Z3828,Z3828⟩⟩,⟨⟨Z1042,Z5866,Z1042,Z1042⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z6730 u68 68),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨Z2734,(R (R Z7242 u74 74) u116 116),Z2734,Z2734⟩,⟨Z4926,(R Z7609 u83 83),Z4926,Z4926⟩⟩,⟨⟨(R u96 Z1232 96),(R Z6190 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1980,(R (R Z6817 u68 68) u83 83),Z1980,Z1980⟩,⟨Z3052,(R Z7324 u83 83),Z3052,Z3052⟩,⟨Z5161,(R Z7710 u123 123),Z5161,Z5161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u74 74),Z5204,Z7749,(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1302 u81 81) u121 121),Z6262,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),(R Z6840 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7350,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z447 65),Z5505,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),(R Z6410 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6943 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3454,(R Z7439 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R Z773 u77 77),Z5744,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1602 96),Z6625,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R (R Z7194 u74 74) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z4740,(R Z7544 u123 123),Z4740,Z4740⟩⟩,⟨⟨Z1104,(R Z5974 u68 68),Z1104,Z1104⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6768 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2797,(R Z7273 u74 74),Z2797,Z2797⟩,⟨Z5062,(R (R Z7632 u83 83) u123 123),Z5062,Z5062⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5280,(R (R Z7806 u116 116) u123 123),(R u65 Z226 65)⟩,⟨Z1335,(R Z6304 u77 77),Z1335,Z1335⟩,⟨Z2116,(R Z6864 u68 68),Z2116,Z2116⟩,⟨Z3184,(R Z7377 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u3 Z530 3),Z5583,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1489,(R Z6432 u83 83),Z1489,Z1489⟩,⟨(R u112 Z2286 112),(R Z6966 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3596,(R (R Z7466 u77 77) u123 123),Z3596,Z3596⟩⟩,⟨⟨Z920,Z5807,Z920,Z920⟩,⟨(R u96 Z1648 96),(R Z6676 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z7211 u74 74) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4825,(R Z7571 u83 83),Z4825,Z4825⟩⟩,⟨⟨Z1137,(R Z6042 u77 77),Z1137,Z1137⟩,⟨Z1934,(R (R (R Z6787 u68 68) u77 77) u116 116),Z1934,Z1934⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7293 u77 77),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z5087,Z7664,Z5087,Z5087⟩⟩⟩,⟨⟨⟨Z286,Z5368,(R (R (R Z7838 u116 116) u119 119) u123 123),Z286⟩,⟨Z1369,(R Z6330 u77 77),Z1369,Z1369⟩,⟨Z2154,(R Z6882 u68 68),Z2154,Z2154⟩,⟨(R Z3260 u123 123),(R Z7401 u77 77),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5653,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1521 32),(R Z6488 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R Z7010 u116 116),Z2326,Z2326⟩,⟨Z3710,(R Z7489 u83 83),Z3710,Z3710⟩⟩,⟨⟨Z999,Z5846,Z999,Z999⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6717 u68 68),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2483 112),(R Z7228 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4897,(R Z7589 u83 83),Z4897,Z4897⟩⟩,⟨⟨(R u71 Z1188 71),(R Z6088 u119 119),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1959,(R (R Z6804 u68 68) u123 123),Z1959,Z1959⟩,⟨(R Z2995 u121 121),Z7310,(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z5133,Z7689,Z5133,Z5133⟩⟩⟩,⟨⟨⟨(R u71 Z341 71),Z5429,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R (R Z1412 u83 83) u123 123),Z6356,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R Z2188 u74 74),(R Z6919 u83 83),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3340,(R (R (R Z7419 u77 77) u83 83) u119 119),Z3340,Z3340⟩⟩,⟨⟨Z697,Z5700,Z697,Z697⟩,⟨(R u96 Z1559 96),Z6541,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z7176 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3859,Z7512,Z3859,Z3859⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5870,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1830,(R (R (R Z6751 u68 68) u74 74) u83 83),Z1830,Z1830⟩,⟨Z2754,(R (R Z7246 u74 74) u123 123),Z2754,Z2754⟩,⟨Z4960,(R Z7613 u83 83),Z4960,Z4960⟩⟩,⟨⟨(R u96 Z1241 96),(R Z6204 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u99 Z2004 99),(R Z6822 u68 68),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3061,(R (R Z7328 u83 83) u119 119),Z3061,Z3061⟩,⟨Z5168,(R Z7714 u119 119),Z5168,Z5168⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u7 7) u35 35),Z5224,Z7753,(R (R (R u3 Z113 3) u7 7) u35 35)⟩,⟨Z1307,Z6276,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R (R Z6844 u68 68) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7357,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z472,Z5537,Z472,Z472⟩,⟨Z1471,(R Z6418 u83 83),Z1471,Z1471⟩,⟨(R u48 Z2254 48),Z6949,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3465,(R Z7443 u77 77),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5751,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z6636,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7198 u74 74) u77 77) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4753,(R Z7548 u119 119),Z4753,Z4753⟩⟩,⟨⟨Z1115,(R Z5982 u68 68),Z1115,Z1115⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6773 u68 68) u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7278 u74 74) u116 116),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z5067,Z7644,Z5067,Z5067⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5305,Z7816,(R u65 Z239 65)⟩,⟨Z1342,(R Z6308 u77 77),Z1342,Z1342⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6868 u68 68),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3206,(R Z7381 u123 123),Z3206,Z3206⟩⟩,⟨⟨(R Z559 u67 67),Z5589,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1499,(R (R Z6444 u83 83) u123 123),Z1499,Z1499⟩,⟨Z2301,(R Z6970 u83 83),Z2301,Z2301⟩,⟨Z3617,(R Z7471 u77 77),Z3617,Z3617⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5814,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z6688,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R Z7215 u74 74) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4850,(R Z7575 u83 83),Z4850,Z4850⟩⟩,⟨⟨Z1141,(R Z6050 u83 83),Z1141,Z1141⟩,⟨Z1942,(R (R (R Z6791 u68 68) u77 77) u123 123),Z1942,Z1942⟩,⟨Z2959,(R Z7297 u77 77),Z2959,Z2959⟩,⟨Z5100,Z7668,Z5100,Z5100⟩⟩⟩,⟨⟨⟨Z293,Z5389,Z293,Z293⟩,⟨Z1374,(R Z6338 u77 77),Z1374,Z1374⟩,⟨Z2164,(R Z6903 u74 74),Z2164,Z2164⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7406 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,Z5661,Z634,Z634⟩,⟨(R u32 Z1531 32),Z6504,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,(R Z7018 u119 119),Z2333,Z2333⟩,⟨Z3758,(R Z7494 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z1009,Z5853,Z1009,Z1009⟩,⟨Z1753,(R Z6721 u68 68),Z1753,Z1753⟩,⟨Z2645,(R Z7233 u74 74),Z2645,Z2645⟩,⟨Z4903,(R (R Z7593 u83 83) u119 119),Z4903,Z4903⟩⟩,⟨⟨(R u32 Z1210 32),(R Z6170 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1969,(R (R Z6808 u68 68) u83 83),Z1969,Z1969⟩,⟨Z3005,Z7315,Z3005,Z3005⟩,⟨Z5139,(R Z7693 u119 119),Z5139,Z5139⟩⟩⟩,⟨⟨⟨(R u71 (R Z349 u67 67) 71),Z5460,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨(R u32 Z1425 32),(R Z6380 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,(R Z6926 u116 116),Z2205,Z2205⟩,⟨Z3394,(R Z7423 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z721 u77 77),Z5707,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1573 32),(R Z6556 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z7181 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3863,(R Z7518 u119 119),Z3863,Z3863⟩⟩,⟨⟨(R Z1089 u81 81),(R Z5895 u77 77),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1834,(R (R Z6756 u68 68) u74 74),Z1834,Z1834⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7251 u74 74) u116 116),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z5011,(R Z7617 u83 83),Z5011,Z5011⟩⟩,⟨⟨(R u96 Z1247 96),(R Z6216 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u71 Z2018 71),(R Z6826 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3099 u116 116) u123 123),Z7333,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,⟨Z5181,(R (R Z7719 u116 116) u119 119),Z5181,Z5181⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5257,Z7760,(R u3 Z149 3)⟩,⟨Z1315,Z6292,Z1315,Z1315⟩,⟨(R u112 Z2074 112),(R Z6856 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7361,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5555,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1478,(R Z6422 u83 83),Z1478,Z1478⟩,⟨(R u112 Z2269 112),(R Z6955 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3515,(R Z7448 u77 77),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5779,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1633 32),(R Z6648 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),(R (R Z7202 u74 74) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4767,(R (R Z7555 u116 116) u123 123),Z4767,Z4767⟩⟩,⟨⟨Z1122,(R Z6002 u68 68),Z1122,Z1122⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6778 u68 68),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2841,(R (R Z7282 u74 74) u116 116),Z2841,Z2841⟩,⟨Z5071,(R Z7648 u119 119),Z5071,Z5071⟩⟩⟩,⟨⟨⟨Z263,Z5322,(R Z7820 u116 116),Z263⟩,⟨Z1355,(R Z6318 u77 77),Z1355,Z1355⟩,⟨Z2138,(R (R Z6873 u68 68) u116 116),Z2138,Z2138⟩,⟨Z3211,(R Z7388 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z564 u67 67),Z5597,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1510,Z6462,Z1510,Z1510⟩,⟨Z2306,Z6982,Z2306,Z2306⟩,⟨Z3654,(R (R Z7476 u77 77) u116 116),Z3654,Z3654⟩⟩,⟨⟨Z941,Z5833,Z941,Z941⟩,⟨(R u96 Z1656 96),(R Z6700 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4858,(R Z7580 u83 83),Z4858,Z4858⟩⟩,⟨⟨Z1145,Z6058,Z1145,Z1145⟩,⟨Z1950,(R Z6795 u68 68),Z1950,Z1950⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7302 u77 77),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5111,(R Z7673 u116 116),Z5111,Z5111⟩⟩⟩,⟨⟨⟨Z297,Z5409,Z297,Z297⟩,⟨Z1380,(R (R Z6343 u77 77) u123 123),Z1380,Z1380⟩,⟨Z2170,(R Z6907 u74 74),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7410 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5669,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1535 32),Z6516,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u77 77),(R (R Z7023 u116 116) u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3762,(R Z7498 u83 83),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z5859,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6726 u68 68),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7237 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4910,(R Z7605 u83 83),Z4910,Z4910⟩⟩,⟨⟨(R u32 Z1218 32),(R (R Z6182 u74 74) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1974,(R (R Z6813 u68 68) u83 83),Z1974,Z1974⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7319,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨Z5145,(R Z7706 u116 116),Z5145,Z5145⟩⟩⟩,⟨⟨⟨Z366,Z5476,Z366,Z366⟩,⟨(R u32 Z1432 32),Z6392,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2224 99),(R Z6932 u77 77),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3432,(R (R Z7428 u77 77) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z737,Z5724,Z737,Z737⟩,⟨(R u32 Z1577 32),Z6604,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z7185 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3875,Z7526,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z5956 u68 68),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1843 u35 35),(R (R (R Z6760 u68 68) u74 74) u119 119),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2780,(R Z7256 u74 74),Z2780,Z2780⟩,⟨Z5036,(R (R Z7622 u83 83) u116 116),Z5036,Z5036⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6227 u74 74) u123 123),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),(R Z6831 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,(R Z7339 u119 119),Z3105,Z3105⟩,⟨Z5185,Z7741,Z5185,Z5185⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32704 ok32704)

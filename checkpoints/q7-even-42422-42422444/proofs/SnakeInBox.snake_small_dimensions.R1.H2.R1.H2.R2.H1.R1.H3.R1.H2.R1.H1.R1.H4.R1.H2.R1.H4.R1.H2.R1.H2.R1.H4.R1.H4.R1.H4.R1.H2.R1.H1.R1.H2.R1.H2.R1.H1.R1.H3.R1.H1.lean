import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s15752 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 115460666966066) (lf 90119) (lf 90119)) (lf 135802102669479) (lf 14832803997) (lf 7305793433487435923464)) (node (lf 96216999387275) (lf 1564861) (lf 16846348531) (lf 135249326424076)) (node (lf 120958896808076) (lf 44535388872717) (lf 1148555360443547838) (lf 7453367392674450538516)) (node (lf 11745419407) (lf 134704470319301) (lf 3318163) (lf 129754318340146))) (node (node (node (lf 11074183301) (lf 9002956972751445442630) (lf 11074183301) (lf 11074183301)) (lf 8120639541) (lf 1585318752055656528) (lf 135249057988616)) (node (lf 936845489248256140) (lf 125907840344261) (lf 139104664461493) (lf 107761669537806)) (node (lf 3691323431) (lf 8707854107422429315212) (lf 3293461) (lf 111060741341206)) (node (lf 11879653521) (lf 135804250415303) (lf 3506553) (lf 135253218738246))) (node (node (node (lf 9740205152083657170950) (lf 135255768875116) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16845873339) (lf 15369543845) (lf 97865930522636)) (node (lf 7822230220957683957892) (lf 117661167575234) (lf 1144050661371592886) (lf 9224173755661961019406)) (node (lf 101716168319113) (lf 14027448521) (lf 3277107) (lf 107762206408726)) (node (lf 1482805) (lf 8120901657) (lf 9298140890235679752232) (lf 135256305746036))) (node (node (lf 1171595) (lf 16980091053) (lf 1080994217999302828) (lf 97865930522636)) (node (lf 13745439023113) (lf 50032947060747) (lf 2072701) (lf 111060607123476)) (node (lf 12684992677) (lf 120410953375891) (lf 3162439) (lf 137449960325156)) (node (lf 101716973625493) (lf 138003542139091) (lf 7305550239107557474312) (lf 7748524314949199642662)))) (node (node (node (node (lf 1597573) (lf 137450899849266) (lf 1597573) (lf 1597573)) (lf 100617327796375) (lf 1826911) (lf 8707745983091911983112)) (node (lf 113811198828687) (lf 1548465) (lf 16846315699) (lf 9224434963340837355532)) (node (lf 1351717) (lf 100344827939109294114947084) (lf 3260675) (lf 9002920916466635718676)) (node (lf 1433743) (lf 121510330671253) (lf 3514795) (lf 108864805060676))) (node (node (node (lf 1543577607) (lf 137452242026566) (lf 1543577607) (lf 1543577607)) (lf 12416639129) (lf 1810649) (lf 7748272099076415275020)) (node (lf 14161191059) (lf 8412634141899923931268) (lf 9150688575524852891828) (lf 1163278)) (node (lf 100617059377319) (lf 14027448519) (lf 3490073) (lf 134150485868566)) (node (lf 168228903354419) (lf 135804116164759) (lf 3277179) (lf 129755928952906))) (node (node (node (lf 110512261243017) (lf 137455463252086) (lf 110512261243017) (lf 110512261243017)) (lf 16845856947) (lf 581671) (lf 115458116829196)) (node (lf 47832447000599) (lf 12101460473106039095304) (lf 136905708208312) (lf 9002902898769591320590)) (node (lf 828759099802157192) (lf 16174948557) (lf 3506491) (lf 9002920917566147346454)) (node (lf 64324987412517) (lf 14564384921) (lf 9371900851529957670964) (lf 7748380198661611896868))) (node (node (lf 42333143932939) (lf 12819325111) (lf 17114456239) (lf 107761535320076)) (node (lf 101715094462613) (lf 1486237360156401674) (lf 139105067245805) (lf 134150351650836)) (node (lf 15906218125) (lf 8929188018558074372242) (lf 3260747) (lf 111061815083046)) (node (lf 134702322458773) (lf 1126021967399051466) (lf 9224011622776840503304) (lf 8707809049979369701414)))) (node (node (node (node (lf 106662426919044) (lf 115461874925636) (lf 106662426919044) (lf 106662426919044)) (lf 135802505322663) (lf 17114587355) (lf 108860778528776)) (node (lf 927837191354318991) (lf 1630403) (lf 68727329169461) (lf 7453151216593801478158)) (node (lf 99517413531813) (lf 130305886871749) (lf 3350935) (lf 135249863294996)) (node (lf 7583703087) (lf 9003002018649834406036) (lf 3482023) (lf 129755526299716))) (node (node (node (lf 2617368583) (lf 9076743951245441122378) (lf 2617368583) (lf 2617368583)) (lf 16711622837) (lf 1990885) (lf 7453151215494289850380)) (node (lf 945853788350218387) (lf 5302198343) (lf 8121147479) (lf 137448483930126)) (node (lf 1384489) (lf 13893197967) (lf 3260709) (lf 7231862349700968775702)) (node (lf 133602810945683) (lf 8191327264458147414166) (lf 3383707) (lf 129756465823826))) (node (node (lf 900812294652502148) (lf 8389107741) (lf 68726792233005) (lf 137448349712396)) (node (lf 118209782161559) (lf 114912455614601) (lf 69827377979451) (lf 129751902421006)) (node (lf 11678351498) (lf 16174948497) (lf 3408193) (lf 91270471270436)) (node (lf 101716973740181) (lf 16711885001) (lf 9371864826031473524794) (lf 7748524313849688014884))) (node (node (lf 95117487743109) (lf 12819292335) (lf 17047339182) (lf 108861046964236)) (node (lf 828746454143238280) (lf 981896882577490058) (lf 1139548161054703836) (lf 90169885884436)) (node (lf 130304812884133) (lf 64327135158341) (lf 3162451) (lf 134151559610406)) (node (lf 9002857885867424645268) (lf 6241755165) (lf 7453160220494521352200) (lf 107764085456946)))) (node (node (node (node (lf 13221568645) (lf 137452107808836) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651925142) (lf 14967038111) (lf 115457848393736)) (node (lf 79724190736521) (lf 1459212463857270853) (lf 1675407238955171892) (lf 82472901722126)) (node (lf 1026915284316102788) (lf 130306960629957) (lf 3244301) (lf 91269531746326)) (node (lf 16174686383) (lf 47834326425623) (lf 3342709) (lf 115462009143366))) (node (node (node (lf 4765048839) (lf 129756465823826) (lf 4765048839) (lf 4765048839)) (lf 1531963) (lf 15906676933) (lf 7748308127873434304524)) (node (lf 6641530511650192507012) (lf 12027664488512367419398) (lf 140204310192311) (lf 91268994875406)) (node (lf 92919941079177) (lf 8191291231262545068174) (lf 3211559) (lf 9002749780780306956310)) (node (lf 1089973376620331187) (lf 1777753) (lf 7822230214356251344912) (lf 1998964))) (node (node (lf 5033287691) (lf 16980091067) (lf 139104396091621) (lf 7231925394598193938444)) (node (lf 963870386017198226) (lf 972891882211819716) (lf 1144052860663513306) (lf 9003074035555431710734)) (node (lf 59926403915789) (lf 185823505580115) (lf 3227973) (lf 111061680865316)) (node (lf 134702859460787) (lf 51133398278219) (lf 76974940848136) (lf 129753378816036))) (node (node (lf 7527046280383705464964) (lf 17114325167) (lf 16577896691) (lf 9002956940865608237068)) (node (lf 972878684850651272) (lf 51132458688581) (lf 17114816759) (lf 7231925398996240449556)) (node (lf 11879702671) (lf 119311307530437) (lf 3342675) (lf 108863597101106)) (node (lf 65424633258007) (lf 16980353243) (lf 90169080578056) (lf 9002902918560800620594))))) (node (node (node (node (node (lf 17314168838) (lf 9002956961756329164850) (lf 17314168838) (lf 17314168838)) (lf 135802102669463) (lf 16980353229) (lf 7453367386077380771848)) (node (lf 113811198713999) (lf 1564857) (lf 16577880275) (lf 137448349712396)) (node (lf 122056462221454) (lf 51132458639373) (lf 3162371) (lf 107762072190996)) (node (lf 1433767) (lf 117112149942421) (lf 3375457) (lf 134152364916786))) (node (node (node (lf 13221666949) (lf 129755660517446) (lf 13221666949) (lf 13221666949)) (lf 8120639513) (lf 1827037) (lf 137448081276936)) (node (lf 936845489248239752) (lf 125908377215173) (lf 139104664330421) (lf 108861181181966)) (node (lf 3691372583) (lf 1695823) (lf 3326229) (lf 115458787917846)) (node (lf 16174686377) (lf 122609976631495) (lf 3187075) (lf 137452242026566))) (node (node (node (lf 110510650499205) (lf 137454792163436) (lf 110510650499205) (lf 110510650499205)) (lf 12819325107) (lf 1099008066820014244) (lf 107761535320076)) (node (lf 7822230220957885309060) (lf 117661570228418) (lf 1144050111280234678) (lf 7305793436785970806798)) (node (lf 792726454291169416) (lf 16174948559) (lf 3309875) (lf 7453376400973216923670)) (node (lf 31339638579221) (lf 14564384981) (lf 8855256909476329340980) (lf 137455329034356))) (node (node (lf 13624270987) (lf 16980091037) (lf 1135039063399170220) (lf 9002812825677532119052)) (node (lf 10330573028832560988180) (lf 1486237360290627659) (lf 68727732084845) (lf 115458653700116)) (node (lf 11611185293) (lf 133605092909203) (lf 3457353) (lf 97867675353126)) (node (lf 134702591025301) (lf 138003676356819) (lf 7453124191697502322696) (lf 108862791794726)))) (node (node (node (node (lf 1204363) (lf 108864805060676) (lf 1204363) (lf 1204363)) (lf 135801968418983) (lf 6376087639) (lf 9002893888271801679880)) (node (lf 783713206245908618) (lf 1515697) (lf 16309182643) (lf 9224470992137856385036)) (node (lf 160531650773029) (lf 114912724082885) (lf 3293443) (lf 115458653700116)) (node (lf 105015105872015) (lf 134704470204565) (lf 3244397) (lf 111063828348996))) (node (node (node (lf 2617319431) (lf 9003074066341757288518) (lf 2617319431) (lf 2617319431)) (lf 16711622839) (lf 1810641) (lf 78074720927756)) (node (lf 12013723795) (lf 8412670170696942895236) (lf 9298262528114529304756) (lf 129751902421006)) (node (lf 11678318759) (lf 13893198023) (lf 3490077) (lf 135249997512726)) (node (lf 168229171789875) (lf 135804653068487) (lf 3391869) (lf 134153975529546))) (node (node (lf 756688309946753156) (lf 1126004373065261234) (lf 1941613) (lf 1146892)) (node (lf 10256777044238889312262) (lf 114912455614661) (lf 136905573990584) (lf 111060204470286)) (node (lf 12550791341) (lf 14027432081) (lf 3522875) (lf 115458787917846)) (node (lf 64324987412501) (lf 14564368585) (lf 8043699250522946633782) (lf 91270471270436))) (node (node (lf 42334217805837) (lf 12819325103) (lf 17047617742) (lf 9224254819355742208012)) (node (lf 119307280507029) (lf 1486237360290619402) (lf 139105067245789) (lf 135249863294996)) (node (lf 97318390243469) (lf 8929206032956583854226) (lf 3293515) (lf 115459861659686)) (node (lf 9002857885867424759956) (lf 1126020867820241098) (lf 7231790284410349322248) (lf 129753513033766)))) (node (node (node (node (lf 9463472261) (lf 129755526299716) (lf 9463472261) (lf 9463472261)) (lf 135802505322647) (lf 14967070879) (lf 9002902895471056437256)) (node (lf 927837191354310794) (lf 1663171) (lf 1675407239156768852) (lf 7748299121773691174926)) (node (lf 125905692598437) (lf 112713566560397) (lf 3449251) (lf 137448886583316)) (node (lf 11879702701) (lf 9002984002601856041108) (lf 3178869) (lf 134153572876356))) (node (node (node (lf 4764852231) (lf 129755928952906) (lf 4764852231) (lf 4764852231)) (lf 12416524441) (lf 1876163) (lf 81373255860236)) (node (lf 1220629) (lf 5839069255) (lf 140204444672215) (lf 6567779558648170446862)) (node (lf 22542605918217) (lf 14966972615) (lf 3309861) (lf 7453223278585886048278)) (node (lf 133602945163411) (lf 9076798002144061571222) (lf 981891932828155950) (lf 134154512400466))) (node (node (lf 1138699) (lf 12685107381) (lf 1639378441600868396) (lf 7453232280287582666764)) (node (lf 118208171532435) (lf 119310502125705) (lf 68727731871803) (lf 134149948997646)) (node (lf 12483657866) (lf 1728595) (lf 3547567) (lf 97867541135396)) (node (lf 134702591025331) (lf 14564270233) (lf 9298140910026889052236) (lf 108862657576996))) (node (node (lf 112711552966797) (lf 12819292319) (lf 16175177937) (lf 9224263826554996965388)) (node (lf 972861642219094152) (lf 981897982089117834) (lf 1139548161054703804) (lf 8707601874500905631764)) (node (lf 8707709976289488437388) (lf 46734814781461) (lf 3227987) (lf 135251071254566)) (node (lf 1499191) (lf 8389369885) (lf 1114120) (lf 7453376416366379712562)))) (node (node (node (node (lf 10000375941) (lf 111063962566726) (lf 10000375941) (lf 10000375941)) (lf 9076626847213796245654) (lf 17114587343) (lf 9002956938666584981512)) (node (lf 97316510998665) (lf 178125984563269) (lf 139104933028069) (lf 90169483231246)) (node (lf 1026919682362613892) (lf 8707854109071898132676) (lf 3244303) (lf 97866601611286)) (node (lf 11879686313) (lf 65426781003799) (lf 3252619) (lf 1622086))) (node (node (node (lf 9740061028098951421958) (lf 134154512400466) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1414197357364871227) (lf 15906676901) (lf 82472767504396)) (node (lf 7822122132367603810436) (lf 118211393167559) (lf 1144050661371822294) (lf 97866064740366)) (node (lf 97318121824393) (lf 5436448841) (lf 3162419) (lf 9076536757075279380502)) (node (lf 1089971177462849682) (lf 5973401673) (lf 9298275985030361579536) (lf 2015350))) (node (node (lf 9597722763) (lf 12685058221) (lf 132507057823917) (lf 7305712370893166362636)) (node (lf 963870386419859607) (lf 972891882211819656) (lf 1144052860663513274) (lf 82473304375316)) (node (lf 11879686309) (lf 185823505596499) (lf 3260741) (lf 115459727441956)) (node (lf 99517816152213) (lf 52232909905995) (lf 9002641686692668473352) (lf 135250937036836))) (node (node (lf 7527046286980775231620) (lf 17114325151) (lf 16846332147) (lf 9076743917160580661260)) (node (lf 1286173) (lf 59928551710789) (lf 17114816735) (lf 7748434233061047418900)) (node (lf 1450159) (lf 121510330785989) (lf 3359063) (lf 111062620389426)) (node (lf 101717107957927) (lf 14832853149) (lf 7748380183268449107976) (lf 111062620389426))))) (node (node (node (node (node (lf 1138821) (lf 134152364916786) (lf 1138821) (lf 1138821)) (lf 105015642841255) (lf 14832738461) (lf 7748515291257270468616)) (node (lf 113810124955787) (lf 1564849) (lf 16577880243) (lf 9003074034455920082956)) (node (lf 122058542669974) (lf 59928551661581) (lf 3195139) (lf 108861583835156)) (node (lf 12819226767) (lf 134704470319253) (lf 3408225) (lf 135251876560946))) (node (node (node (lf 13221798021) (lf 134153707094086) (lf 13221798021) (lf 13221798021)) (lf 12416639157) (lf 1827033) (lf 78074720927756)) (node (lf 10134659219) (lf 8412670172896167502018) (lf 9298276040563618513108) (lf 111060204470286)) (node (lf 3691307015) (lf 43435743043599) (lf 3211543) (lf 1228822)) (node (lf 16174686353) (lf 135804116164807) (lf 3219847) (lf 115462277578826))) (node (node (node (lf 110512261111941) (lf 135256305746036) (lf 110512261111941) (lf 110512261111941)) (lf 138001528610995) (lf 974919) (lf 108861046964236)) (node (lf 1237015) (lf 1646665) (lf 1693419988264353848) (lf 7453376396575170412558)) (node (lf 828755251310133384) (lf 14027448465) (lf 3326259) (lf 108861718052886)) (node (lf 33538661834773) (lf 14564384969) (lf 8043735278220454035508) (lf 137455463252086))) (node (node (lf 1663115) (lf 4228341815) (lf 1135037413527748780) (lf 9224173754562449391628)) (node (lf 10330573028832560988168) (lf 12175256455500821782538) (lf 14020088513050675216444) (lf 1212436)) (node (lf 15906218149) (lf 8929206034056162730178) (lf 3162443) (lf 107763280150566)) (node (lf 103915996881045) (lf 999920078253867210) (lf 7748272096877392019464) (lf 7748542329347709157414)))) (node (node (node (node (lf 1597579) (lf 111063828348996) (lf 1597579) (lf 1597579)) (lf 135801968418967) (lf 14967070935) (lf 9076680864566774104072)) (node (lf 927828394321764490) (lf 104466222612656) (lf 9224480056519836713138) (lf 81373390077966)) (node (lf 160532187643941) (lf 114912724082829) (lf 3318163) (lf 129752305074196)) (node (lf 12819226791) (lf 9003002018649834406084) (lf 3260781) (lf 115461874925636))) (node (node (node (lf 4764803079) (lf 9076897071433748742214) (lf 4764803079) (lf 4764803079)) (lf 12416622761) (lf 1777873) (lf 8707502790911056789516)) (node (lf 14161207443) (lf 8412670172895966150788) (lf 9298276040562678857908) (lf 134149948997646)) (node (lf 12215189671) (lf 113813078204559) (lf 3522845) (lf 137449020801046)) (node (lf 168229171806259) (lf 135804116066455) (lf 3416479) (lf 135253487173706))) (node (node (lf 900803498022609028) (lf 8389107771) (lf 68727060930637) (lf 129751768203276)) (node (lf 100615582834835) (lf 119310502125765) (lf 2056315) (lf 115458251046926)) (node (lf 11745468555) (lf 16174948553) (lf 3350935) (lf 129752439291926)) (node (lf 64324987297813) (lf 16711885013) (lf 8855392018564662329398) (lf 107763145932836))) (node (node (lf 9887797121270329483274) (lf 12819325087) (lf 17047617710) (lf 7453376395475658784780)) (node (lf 101715094446217) (lf 120410416455883) (lf 139105067180253) (lf 137448886583316)) (node (lf 130304007577765) (lf 8929206034056095482002) (lf 3342667) (lf 1359910)) (node (lf 9002839869819446395028) (lf 1126021967331868874) (lf 81372987424776) (lf 134151559610406)))) (node (node (node (node (lf 10000343173) (lf 134153572876356) (lf 10000343173) (lf 10000343173)) (lf 135801968320663) (lf 14967038159) (lf 111059801817096)) (node (lf 9346855575561) (lf 1728707) (lf 1675407239156768820) (lf 82472901722126)) (node (lf 125906229502117) (lf 130305886871693) (lf 3178761) (lf 9003074038853966594068)) (node (lf 11879702697) (lf 9003002017000365523092) (lf 3277173) (lf 137452107808836))) (node (node (node (lf 2617434119) (lf 134153975529546) (lf 2617434119) (lf 2617434119)) (lf 16711622825) (lf 16242213058) (lf 9224038646573628030988)) (node (lf 1243039680132481045) (lf 4899528711) (lf 140204444672183) (lf 7748371179367729233934)) (node (lf 97318121824421) (lf 122609439662223) (lf 3326245) (lf 7748371183765775745046)) (node (lf 133603213598867) (lf 9076770979996205891734) (lf 981891933365026870) (lf 135254024044626))) (node (node (lf 1006739467) (lf 12685107373) (lf 1639371844329504812) (lf 7748380185467472363532)) (node (lf 118209782210711) (lf 114912455598217) (lf 69827243499579) (lf 135249460641806)) (node (lf 12483674250) (lf 1522266157846528083) (lf 3178821) (lf 107763145932836)) (node (lf 103915996995749) (lf 16711884953) (lf 9371927886321861476428) (lf 7748542328248197529636))) (node (node (lf 6346382602072256233604) (lf 17114325175) (lf 16175177905) (lf 111060070252556)) (node (lf 972878684850667668) (lf 1679437) (lf 1139548161054572732) (lf 7748380189865518874644)) (node (lf 1433647) (lf 64327135158293) (lf 3277139) (lf 137450094542886)) (node (lf 34638307680295) (lf 14832853205) (lf 129751499767816) (lf 7748524321546269409330)))) (node (node (node (node (lf 11074117765) (lf 9002920943954426413126) (lf 11074117765) (lf 11074117765)) (lf 9076653869361651826838) (lf 14966972575) (lf 129751499767816)) (node (lf 792713258540826760) (lf 178126521434181) (lf 136905641205973) (lf 91268994875406)) (node (lf 1026919682631049348) (lf 8117504253868195217548) (lf 3178773) (lf 107762206408726)) (node (lf 11879686289) (lf 103367511432038939215052822) (lf 3424633) (lf 129755660517446))) (node (node (node (lf 9740205143287027277830) (lf 135254024044626) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12685107379) (lf 16443547845) (lf 90169349013516)) (node (lf 7822230220957885309074) (lf 963883583378350274) (lf 1144050661371822262) (lf 9002812826777043746830)) (node (lf 101716168335497) (lf 7583965261) (lf 3195187) (lf 91269531746326)) (node (lf 1089973376486105234) (lf 5973401625) (lf 8043537104443686584344) (lf 2048122))) (node (node (lf 1155211) (lf 16980091061) (lf 139104127393965) (lf 7453286323483111211020)) (node (lf 963870386419851410) (lf 972891882211803272) (lf 1135045111048782010) (lf 6051207677487115059220)) (node (lf 11879686285) (lf 120410953392339) (lf 3293509) (lf 1343524)) (node (lf 134702322573477) (lf 67626072694859) (lf 9224002615577585745928) (lf 7305712385186817523750))) (node (node (lf 1171471) (lf 499769) (lf 16443662547) (lf 129751768203276)) (node (lf 1279072875734867980) (lf 42336231399437) (lf 17114783967) (lf 97866467393556)) (node (lf 11879702695) (lf 134705007206611) (lf 3408215) (lf 115460666966066)) (node (lf 135802102669491) (lf 14832804045) (lf 7748434226463977652232) (lf 9002920932959310135346))))) (node (node (node (node (node (lf 1204357) (lf 135251876560946) (lf 1204357) (lf 1204357)) (lf 105015642841239) (lf 16980353181) (lf 107761266884616)) (node (lf 113811198697611) (lf 1548473) (lf 16846315731) (lf 9076861010750892507148)) (node (lf 122058542669966) (lf 59929625468941) (lf 3227907) (lf 111060607123476)) (node (lf 1564847) (lf 119311307415701) (lf 3440993) (lf 137450899849266))) (node (node (node (lf 1006706695) (lf 135253218738246) (lf 1006706695) (lf 1006706695)) (lf 12416639145) (lf 1827025) (lf 6567680478356856487948)) (node (lf 12013707411) (lf 7822338331541218279556) (lf 9298276040563618382004) (lf 115458251046926)) (node (lf 10846928735012546469894) (lf 114912858300615) (lf 3277079) (lf 129752439291926)) (node (lf 1466419) (lf 118211661586583) (lf 3244411) (lf 1654858))) (node (node (node (lf 110512261177481) (lf 137455329034356) (lf 110512261177481) (lf 110512261177481)) (lf 16845889723) (lf 974887) (lf 111060070252556)) (node (lf 30238247673863) (lf 40136939708425) (lf 136905775554777) (lf 108861181181966)) (node (lf 828759099802173576) (lf 14027432137) (lf 3359035) (lf 111060741341206)) (node (lf 29140480991253) (lf 16711885015) (lf 9298113875234985246772) (lf 7231871364596804927524))) (node (node (lf 1155085) (lf 4228341807) (lf 16174932143) (lf 7305793435686459179020)) (node (lf 84122774184073) (lf 1486230763086635018) (lf 14020088513050138345532) (lf 129752305074196)) (node (lf 12684992653) (lf 8043744303020015894674) (lf 3244363) (lf 108862791794726)) (node (lf 134702859460773) (lf 1126021967399051474) (lf 78074452492296) (lf 115459861659686)))) (node (node (node (node (lf 1597587) (lf 9002920942854914785348) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 14967070927) (lf 9224254817156718952456)) (node (lf 927837190414786698) (lf 1614019) (lf 2007157) (lf 6124985643284297842702)) (node (lf 160532187676709) (lf 121509793849541) (lf 3326211) (lf 134150351650836)) (node (lf 11745419407) (lf 8117540287063797563540) (lf 3285391) (lf 1605700))) (node (node (node (lf 1543626759) (lf 115462277578826) (lf 1543626759) (lf 1543626759)) (lf 12416622745) (lf 122060556402896) (lf 9002650696090946486284)) (node (lf 14161436819) (lf 1630279) (lf 2023543) (lf 135249460641806)) (node (lf 12215238823) (lf 14966972619) (lf 3178789) (lf 6125057705276382412822)) (node (lf 102816619602099) (lf 9076798002144061571270) (lf 3539325) (lf 1720402))) (node (node (lf 900812294115631236) (lf 8389107765) (lf 62129722466349) (lf 135249326424076)) (node (lf 100615985504407) (lf 110514274869385) (lf 69827377979483) (lf 8707809036785230168078)) (node (lf 12483674284) (lf 14027399313) (lf 3375425) (lf 137449020801046)) (node (lf 101716973740197) (lf 14564368537) (lf 8043699252721969889338) (lf 9076680879959936892964))) (node (node (lf 112710479093899) (lf 17114325179) (lf 16107815086) (lf 7748524300655548481548)) (node (lf 119307280490633) (lf 927853687049044106) (lf 139105067180221) (lf 7453223277486374420500)) (node (lf 103915460010125) (lf 1744981) (lf 3539277) (lf 129753513033766)) (node (lf 9002857884217955877012) (lf 8389369947) (lf 82472499068936) (lf 7748515314347014651954)))) (node (node (node (node (lf 11074084997) (lf 135253084520516) (lf 11074084997) (lf 11074084997)) (lf 7010591510958326464662) (lf 17114587351) (lf 9076707886164538376200)) (node (lf 26939175837705) (lf 1613893) (lf 1675405039931916340) (lf 7305586271203111387150)) (node (lf 810742502202318980) (lf 130306155323589) (lf 3211529) (lf 90170020102166)) (node (lf 11879702673) (lf 1761367) (lf 3309941) (lf 111063962566726))) (node (node (node (lf 4764917767) (lf 137452510462026) (lf 4764917767) (lf 4764917767)) (lf 16711622809) (lf 16443613413) (lf 6051207673089068548108)) (node (lf 1243039680132513813) (lf 5839052807) (lf 140204310421687) (lf 7748380186566983991310)) (node (lf 101716168335525) (lf 13893165199) (lf 3162407) (lf 90170020102166)) (node (lf 837769598330101906) (lf 9076798001593970114710) (lf 981901280086278228) (lf 1933420))) (node (node (lf 5033271307) (lf 12685107357) (lf 1639378441399271468) (lf 91268860657676)) (node (lf 963857191877664914) (lf 119310502109321) (lf 1702428837122097210) (lf 137448483930126)) (node (lf 1417261) (lf 185823237144659) (lf 3195205) (lf 108862657576996)) (node (lf 103915996995733) (lf 1794139) (lf 9372081008709192351820) (lf 111061680865316))) (node (node (lf 7526974222789667537028) (lf 12819226783) (lf 132506990543024) (lf 115458116829196)) (node (lf 972878684850667656) (lf 44535388921925) (lf 1139548160517701820) (lf 91269397528596)) (node (lf 11879702695) (lf 64327135043605) (lf 3293523) (lf 107764085456946)) (node (lf 30239992635415) (lf 14832853197) (lf 7748371176069194350600) (lf 108863597101106)))) (node (node (node (node (lf 13221601413) (lf 115462009143366) (lf 13221601413) (lf 13221601413)) (lf 9076653868811560468630) (lf 17114587295) (lf 134149546344456)) (node (lf 936828446616682632) (lf 178126521466949) (lf 136905641205941) (lf 97866064740366)) (node (lf 1368103) (lf 8707800064226900869260) (lf 3277077) (lf 108861718052886)) (node (lf 16174686381) (lf 119311441748167) (lf 3473785) (lf 134153707094086))) (node (node (node (lf 9740205152083120300038) (lf 134156257230956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 138001394393267) (lf 16443547813) (lf 91268860657676)) (node (lf 7822230218758660702340) (lf 113263121064130) (lf 1117028513516011702) (lf 9076599803072016171022)) (node (lf 97318121808009) (lf 14027448525) (lf 3227955) (lf 97866601611286)) (node (lf 1089973376620322962) (lf 8120901705) (lf 7822230227550390878248) (lf 137454792163436))) (node (node (lf 13624254603) (lf 12684992669) (lf 1135039063399366828) (lf 7748434228663000907788)) (node (lf 1253401) (lf 1663051) (lf 1144052310303523002) (lf 91269397528596)) (node (lf 15906250925) (lf 118211795902611) (lf 3342661) (lf 134151425392676)) (node (lf 134702322573461) (lf 12765696389844770185290) (lf 7231763262812585050120) (lf 107763280150566))) (node (node (lf 81605370723237347941498886) (lf 1441185969646010416) (lf 16443662515) (lf 134149814779916)) (node (lf 120958896808084) (lf 59928551710733) (lf 17114783935) (lf 9002812830075578630164)) (node (lf 12819226791) (lf 121510330785941) (lf 3391835) (lf 1458226)) (node (lf 101717107859607) (lf 16980353237) (lf 97865662087176) (lf 9224281861844227407922))))))
set_option maxRecDepth 524288 in
private def p15752 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c1544997802e04e40284995802e04e408c4993839a04324c8c0231111263e21b8434931b214c14e498b852610d2450c1691141262621d8434930f0f741ad48f180aa23c24c2c32305c5260e09c812a862b017c18a82ee930308ac264497f87ea0fa24bec489014e076c0de497b804a0aa24bcc277020d25de024823301f125d6049808d12e7065c0514971858a0b022a8c5ab0aa125be17d829f05d20dbc1eb836a92db07cc096496b868611da4b4c13703f604b24b3c41d020d259601788f492c70414049496184b6064c146495f86e212624aec34908ed24be17d837105330a642ac855505ce0c8c49782c2922712240ea891292b70d0c15f49598056143a4abc22d028d25560ee81ba92332464481495386ee252214cc299058a0b04497c397125d25461ab894f858a0e5c160494d815e06fa4a5c55d053d252617d829e91eb141c496855511e9251e29a81aa928b06b44a1c5410a112506243836b06d20e7c1f1493f8652247a49ec0af0379249e15f89270581087e16782c08437087c141821a9277246414f437f81520dfc1b54939853623d647a82e6926324c41b543e387c20f8c2174937888a1f8a49ac52f123924ce1c083691263001c156492f86ae15cc2b8855510a60b9c47a8298925b246414d492b80521422494c2eb10fe0d62493c333076524961ba8356923707e448d492385860b0419182c512432154173491f85960afa48ec1330215246e0e481a89233214c00149178272045a293c0e10052032c2938508922b142c2a181a8922708fc0de4911844e0862487c1cb0351166e220859a921b079408e490b826e0862484c17d026a04aa483c5850a7524161a181a308ed240e17d8373053d240617588ff872e0c8c16148fd857e15cc191855505d523ee433853291f30cdc15f48f7838e217247ac2c506460afa275c47b09d61372479c3730b2923c601380950a0e146403648dd839221760d4885d021d2366104812e911f12240558209037d21c6147847b11b1163e148858e8b5b0dc41ab45a588820ab22d1c441004a0ab22cdc025023916561ab859390d20a7a2c7c47b10e116061c5843d11810f9e1fb83e68aa7006446e454d845a223a2a5c5530a9514b62a9852c8a1f153428745458a9a1512291c54d0a4514862c085208aff16b42bf458b8b1e165228fc58f0a3d161e2cd858a8a33166c28c45178b4a145a2c2c5a30b2510862c384208b07161421045038b061082001c5030005143e28780028a0b141400142ab804a0aaa471c28f11c51626010858891830a3c46048cb852a232a443c021110d0aa614782a885df0a4c17742a7851e0a9a156c28f05590da614a836886cf0a541b34365852a0d92152c28f05490b0614882c0857f0a4415f436b852a0daa1b6c29506d90bc614982f091d70174475407384be01ca2a7c06505e509fe2a7827e91df0cdc16148ed80b6026403c489b80c2226a475c16902a51426284800291d3060409748e780c2024a03fc09500fd16a62c785a8875f105c1d7426384c613da472c34707ee10ba251c34f0141030e25183ff09e902f606180070179238e21c82ac91c30d04217489b83020552436c01b1135162621f886c8a57162429548df88f210d246ec2cf00a1236e23f843491b310f421a48d7852210d246ac0150021234e0d7824a91a3019400848cf80c20042155c441055516862d085298b1214a2466c0630021034606880f6919702a41b448c9886e117a460c0230559175621f811a8ba30a7c2cfc8c1021916460c0812a8ac7174426985d4895b167c2c88562894f12b421884a6918f004c00848c5802e0042461c183025d16ae2d685aa918314cc2aec5810ab922fe02c82e6917b0d6c2bac0030aea163c28445158b46145245dc3a7058522e60e6810e916f0f741ac48b58016054a459c1950252051a458c25701fd22be12b88ad84d20a32453c8a707c922ae220811a914711ec21a42ed851e0d0420788ab114610bc17683cb055922ae1fa83f7055922a61e884ca8aa3154413f48a38682228c21748a786ce0da424383e8914b0a3c15548a3859a0ce22cec4850379144e289859c80e710140398100914301740a848938336224a292c5a50a49227e134889d84d604ba44dc05d002122661a68476912f09141028489037d22561348154912704440a44891890210d2447c25b111b066c146488b88260f92444c2910021221e0f08137023521f602e887c910b0f3c07b4883887210d2440c3d301ed21fe2aa857290fb0a4c008451b8b36146a43dc48510ed0bce14982f28b63122421a45478b62151a43cc24902a921de220843490eb067c23b487389f2130a15ec2910579169e2b9859b0b4d21c621f843490df121421a457b8b6215ea161c291058515de1ac850d8aee1264286859690db07a408e45278b1e149a435c85705d5141e28380028a17000c286850a8acf008400845558b36159a29ac5550b4614ea288c5110a6921a64298570909b000c426810e8a3b168c28e485f8356217c1ac48678b0215da432c58f0ae9218e052801090c30d6c0d6885f8aee16042a1485d8a7614be2d1852e90b707240d545418b1e150242cc2e910af000c2b3859b0a0d215642a829a8ad716042b548558aca214e2d1855490a3016c04c808e909f0434001884d8a5e168c281484b80b6004229cc5a50a71) (q (ReplayFast.packedGroup 6 0x7242864907920e126225ec4f909792a1611c885a950714cc4b6c5430a1b25b408644518ab62194511435783920d5c28685710a5e214c0878451053d25b6098896d03512a062b885790a5e15145204a7f841606ea1f6c20907d9169e27185a6856715e42af835705660a72168c2d1057d0ff61fa83fd05e129f617d82e294f709242034a0782ae281a53cc3f5085d25c62af897094ef0b142eb497192e20a7253ac2e106b126be09081a8872b07244d74393872a10a41c948af814e03040dd859d03fa22ba539c297088529c622486b891ef055c47b42bd81ee22041e482bc862b0c542214a6f86e21b4a442c0b9110a0302536c3d714d927fe19582ef13fe0bca534ca690d7129b617a82f094d702dc45c80fb02ae01ea534c54f08921b1a0aec15d02f605422a7c32b0a9d15d62ba8358876f01641db44cf8472133a4adc05f12b5265e09c8996947b10fc51e499b84d6266a4f0c9e1025d0e4619f839094730c4451c4a67814a235204fc19d013d004e00989b2926710f44994a49878229220a2c43d00460e2c4524143828a0a2c0a14171800e05c24d5c0ad135527ae4f588e890e7120443949a9890226a2532c18308e1293e0308a4e94070f444e449c1846e27024e7c28f140525ee05789ce92ef0f4c4bb494d8916253249ec44112f5101e245893c84c7101c1314a19825a04bc09b81351431298e11980f4885b01941784391885610b41a082a9054e10f41c843ed815606ea1f5c3ed08460faa530c17d025d297e10a812e94bb11fc2544a5b879a132a524c2230989175e1d682c08ba7237c28045cf82ca053a286c1c90a1a0d5a2d7c4f91491152e2a585ae8ac7120c1d2836c89ab0cc417943df87de134c1ef44cf899e174c26a85d6899f158c26784d10b9d29660c1812a90ff21fc1744a5782ae054a4d3c2230782269c262495b8626007c4ce82f112b60bb41544a55836210ba275c3f709d50a0e15f82c3058a0e5c51441b9814e02ac20e810505020a0c139826d03e206e21a3c2dd069a0d1c23148b5847a22d40de4a1b949a286a1d8c40d0761294e0a18149044e23a2528c419020906760ce80a2949f06240aa4a4d85820d041614a4b88f2263a524c48109bd28ae51582b88ae711ec27484dc8a7f14fc2b981ab06b207041b780c0948f0a742ad88651475291600b88ce948706140bc828c9483071c51fc10f0356055c11c8152947b09a408e89dd0ba928ee1b9835885570a3c15545a786b2169c26b4a3988ba103c1784a3788f6263a085c159021528d61b989d08aef138c2bb4a3385ba0afa518c47708dd28be0c4808a945b11fc0dd4a2b931a1582508c34514212796116822502590ede019832513ca141a1dac3b7084a0ed2210c2f705f21082459c227116506c61e583c3058105c621881b1023905be0b8816d051905ae0b5816f051928a61ab88690539030e12e80c280b7016c0c5808b04e604ba4adc063065a0bba44cc89912b611da513c33105dd2896107812e94470e641ab4997802e265c510c2290259287e02e8a1d82c6054a4cbc04b0946265a50dc2dd058128660bf828c9427058c5094a178686119c0a8815b02ca11da50ac43f11bd284e0a88153137a266a130c40304c128460cb80830141283e1b889d0941b09e4137899e94070f441e682aa89ef0094220806513fa047408c815304a6280a130c26109ee09640a94a0b883609d42804a0984de14022d2c0650b4a0c82470c46b08e2066423b45a5804a11042d282f112f60f2c20783f511c1153e190854f13ff0afc16183c5881a0f124fcc165087611924cdc01d02c6266c4fc89ff0239281e0ba8150940b054c0a88119140304744fe8253140127fe12989fe940726840a88a0184d627fe0ca828c93fb0474116811893f7005c0a0811a93f3058c00e899b045a04724f9c017027227ca4fbc7f7058e1fc24fac3fd085d27ce08c825b023527c61d680d886430194177431f864210ac18f4917802e245a4f7c2c705350106070804093db0f744f349eb80c206044f1c9e3113509560aa825502a127a60bb81a3025523960c18150878b0f1447249e785d621fe43f835a93cb155445f49e1825627840aa49e3825627860a889df84d2277611389d693b705544eb815093b3060c4ec88c304e6041a4ecc41d083e11c24ebc19b04aa0a324eac3770539274e291857893a30a7c49ac86906b114de49a8536939f122c1b4446188be118412e840309e926a627c84ba920b11b42388905025523b624481bc882709b4209810484bf12240dd407780b6026400988ed00ee097c07f409f8146027c0cb89a8845708ac26549cd878e13221d9c25b04aa0a1c1408219127a0eca4e5c0ad0752120c1b449c9846a132a25cc4170971024604880d5883203541398104897309d425c850088bb0c44177426184c2117427b49c787aa08dc07c49c5878a0f4c06c49c3875a0b0a4e0c3d5099526fe0c188a0937b01740a8826b02a507be1fb83fd06d507b60f7828703d926ee0a8812b025e057c4dcc2270519167e2cf829c936f0dc42ca49b5890e10d24d9c099009926c624488d691ff009408c435591fe0d524d7c1f7035126b62ae829c93570e9c1b648ed802623b24d4c06102a1269e2898420934b0dc414e49a38a8206a24d0c06502a5267e0328154933b017c18982ee9337058c00e81189333) (ReplayFast.packedGroup 6 0x72c58b42e785ce10fc5848ae306a60dc436c84511056031452842e7852e0b9c5834b19866e1aaa58bc0b5018e06a2584cb050f8e0164017850f16122ba258ac50f15d12c4e1d5833305852c4621d879c88b310c427c845909b20ccc19484ed085d2c3e1b88090961b0dc45748b0b83921b523e3c7a715d62c2419587c696130dc4583cae315892c16571845110452b9657282c696071e7421b879e86ab0d541714b0180b2246257fc4a109b52bf6182805512752bee01a893a95f310fc3cf4af7814e1dfa57ac32b0dc12bce06a877081230cdc141404791de0cdc0c788e90b22024402382be95e30bec4b24ae395c60bec575896515df031452886a892cb01644b249e38896278a064c8f3053e157c291854501912bb601485e695d711443cd4ae98af2157c4a84ab386e62aca573c0c5034e274a572c00b0aba219c536c29f14da0d6206ac00b11de063c474833701aa024a528c00b066e293c4778189012609b4528441380160cc42094ae395c61e9a1d0c3a105812b8e005845113fe1e6a570c45115521c1254bc3a1152d131e1d084c695bf11043c74add86ea0d6256dc2fb0efb0ddc49d471b8efa02b4057871a8e8f02ac3a349b7873226da370c77b014e1b8256cc82f015e1dea56bc75b015a1c5a4b5c19f12d52b5638c80a50dbd290636f80a90ed5278e4f18a408faf1f5c21f883495a31d7421f87b88f4b1ebc05687248e431e9405687208dc72b4405486e28fb31b8405287208dcf1ec405486e68ebf1f6421d84370ebd1d3641c80ad0e991f6656a87d8935b0ddc4d64ad5887e20fa2a5c54b04752b4e419843b0fad2b4637180ad0db52b3e38380a9105d29ce2258a72959b1b9405487ae95971a94377876885cf123c22142b18abe15b417d82e705620a6a564c50b058d1df639180ab0ef91b8e37180a50e451b3e3f486ef0d9d05660ac884c958f1aac377876e958b1ee421b87b68deb0734034c377016e01a414f46938d261bbc37a4ac38c8202bc3244ac181521a9c377876a957f1a3437786de94470dc45114a298ec61bbc34f42b78a3a14ea15ac2b7056a28a255cc00b157129060058a408e2b0dcc1b88714957b060c4c145618ac210ec2208812957703140584ab983060544089812a9533230c31f47ed89f2060c48246d38da61fb2228c4450892002c3b687bb030605440aa812f025609a422846d393d61b4a4d6c9ad058d2a060058a8094c701542854a538306297a520c18315160544095819b02e5250e4a1839492970bd44a542c783920b1a086c1c70219131e21884c709750b1e2998543058d28fe0e386d48ddf002c3774a2b838e2a0a4f7c5430a6629024f1ca9903061cde09782270255104e20982f2828305040f081168de31bc4052873693a702cc05847cf86e224ea3e6c0df01951cfe05286e88e770804097472f8e5e1c92398c0df01691cbe05286e48dbb1b743a646f38e7e029437e46ef8302278c47446dd814a1c3236ac5110a8a0b1a209ca4f0312104c04945f9825604bc11381488ac31f3421c87d888a308044eb435786e20d5a163c00b147d0a860e580b480ef01dc3cd41b991f6264a03bc315014e02ac36a81b900ee0b1c16c80a70be61b9421e82a10f1d0b1e053875d058e0b660558724858f1b942b085f285430b1c1b98451053901de3e78423084e109403b85f905420b622fcc099000e298a0dcc1b9062b02bc3d742b98492054a0dcc3230156029c0dc843d157217cc2fc86e507321e3c01682c706e628aa0dcc2b90156029c21881b9062a17cc39286e50ac315843dc45f9889227ac38c456181c20dd40e68a2313a602d2186c37106e61ba215cc323061a02ac0538a53087a10dc55c85f905721cc436e83730e5d0ae61cc873b005a1cbc163837305721bcc377856105f6214c4f74ab980160c5420e810504da02240aa4a53886206e418a800b02ba294c2c884490f95298e0098a63009d28be0538007001605a447588a1047a020c03a472f805a0b1c5158449088a0e64397431580160264517430d862a002c198830c9463065c146430d85de0c3451847cf80161f3a518c437031205745184a6b800e002c0e68a6a862b0cc44ce8314956f06240a847cf81322144046827784ee04123e3c00b05e60bbc1eb82f513a11cee22484450f8e2adc3e7472f8e5e1cec55bc20b11d11b5653886d502cf082c46140f581e203d41e9804e81ff0f0c1c740798862059c45a407580ea01e420280fe956b103c4bf49398aba15ac49c4ab38aba219c4a8c95105392ac61d382c0955f0bec47a4aad8862090c0df827102a92aae11e825b02a52aa600589fe954f08c42654aa5814a21b22bbc3dd0aed268612d825313412a8e05780a903d912f621884bc94e329c43634aa18a8a26ba54fc27112c12a764a181aa925b0b1c49646d98d9e0dc436c4a9b8422063409748b18016278218dc153153622c418d807a9537054c458807b069601d254cc00b1516060c0ae812f115a055254ac43115292a5e16982c0952b0e7c0d88368819306a406480b4952713e426c4459886211ac22c84d8952311d40be846e951f08a407a4473865211cc23749a3821a14c64d18530951b03ec03d4a8b8306095236ac6c7088a1b5253fc0af14fd143628885450a1927860c189e0951314bc2c2810d021e1264098815709c204ac2338462950f))) (q (q (ReplayFast.packedGroup 6 0x2c448858f142601dc3e0864f0d5e07161b88afc83871e1c05386ec83231e9c17d80350026003c1b989031602155c2ac855f0ab614e42aa85870a8a21941aa83dd07b20a0c22381910a560b1c2d883370d7d06461b980350026001c0fb8527019206b40e081c50386046c08e813102ae049c22b845504ce13940c885508a5701dc3584529890212143ff452783ee016c2a2890e89a3058c08e444d835a21842a183970ad62614161408994560a62014c0290f49011e02c803111e90106223883c805301040238aa9000e004c256808900521132256c035089b20bc17d88f50857016419dc0770d9902263f383f30c31011e062804115521f5417d842b11ea022419d8029008e17da215c05900ee1ad21f9c9f3130604e44ca812d0236064c138833593ca0a32020c0411599035622387108083004c17380af0efe01043d2404f888e1caa020c3350eba1e9c3dd82fb03f2111c3b68a590082035409c83970d5217cc02c8526808302b41608923058a016402b829b0d52192c2ab8591009e145c09880410be50fc64f28960808300a4020418f866e063c237436180b223d203bc07714a10d7e25584a50462273219dc735006a1f22044c735005e1ad2035c06b14be02244e1841d12f10b9e007843506c60b9a19ac013001e0c6e24184348613004c163c00f112109fe39581f70ee5004e0098aea84cb00c457e425195f21f4a033c6f30156029c36d401380ce02ac009872480cf019c3bf4089938601ac0448a5e84770eb447741698ea602ac38b410585fa18da07ec32b0ff5019e009872f0016019c4f7810481cb0bd421640678016004c0d380b3020a0dcc1418ad1091e072c559859712be0d4c14b839300b6148c05b80b50a8a06ac24b8223121e09941e08066812f10c41d684be80cf08e41f9824d02aa054c0b480670476134423485c880cf15242a385290a5609fc07280fd012e019c50885b882d304540f6410580261e92069c007001623ac0b482390356150c290855d016e1bdc14f406b842a0eb403585d681070d6c434829a80ef0cdc0c488ef01a6239a035c12d12ee036a034c545024a243a02dc37315d1004e575801300b61d72009c077002610ec55c876e802701dc21d806b01521c34034803500ee10ec02d808303ee1d7c1bb81cb121e150c290855d0a1602d414e805700b2037c07082c50c9a17d400986aa818f07dc48a406980ee10ec03580a90e1a00d403b805b010607dc3af83770396243c2a1853b0a4215742858585016e0a7c14e806909320fc419d8251061215bc29680fc810701dc21d806b015e1e0203bc07700d6020c05480c5018e2ae434740c780ee2bc4082408380ee041417d8965010610fc3694083863601dc08282fb00160b1c04180c7047207cc02b8a1d15310c6e03b810505f601ac0578965145101de03b8acd0636016c19a81f701062b4219ac06b015e1dfa18dc07706362b3c03580a915c20c6e062806b023e0c6c0fb833500b62aa43eb4335815e002c1bb81cb121e150c29d855d0b0a0a7c14e8499058a113415f82c1142e0d7c1d2821b0b990c6e03b8aa915b101ae03b806b15990b8600589ff159d01ae573806a81070ddc4878535129101ae02d80770eb601dc21d87b100d600d403b829715522b64557805700b22b0c16488010876058c04142d383ee2512164c6a7015e1a7a063c37711ea031c14f404f815204e4027812c818f157c29180c6858f0ddc0e589471291041608282c715521da2163c10508a21d9a082c105058e2aa402d8ad2858f04142288b1100b629d2094c4c5095a0b22082cab913c5031e2a286d880d704144588077018e0314035807700b61f2421d87e905f625940634105818e01dc082805b00ee2ae400589ff0fa9041655487e4818f01dc22887e100ee114402d8ab90fa1016e03b831500b5026607087dd1255020e05380070016054c0a8831b047a10a421580750132020c519405b80b61dfa048c5110a8a2a1a035ca510d6d016e5758b0700b600d45648aef00b22aa43d3405b95d62c1c16385211616157c02d81c9091e042403b800b020a2b040f68091158e2afc4d68377058a0a7c16082bf05ea0d841af806b05e2171456482e1159502465758b07058e1484585855f00b6072403b80070d9e1a4c4d68377058a02d414f82bf01be03840358ac90dea1aa437785fb13661952035c2f503920ddc05a80b7162e031c29d88dd0a5e2a240358090820b00bc564805500b22aa43b48647137e1ea202dcb07091e0424539404f800e026402d81050252013c02582d3151d041604c800b10a2022c19a81048fbb147c05a47c785f624e2347ca510d1d1bde17a8a8c85cf0cac161407780ee0b9c21d875c80ef2c1417387c7160e0dc403b80570dee1aa4228879b0c9628bc14146f78f8e01dc58383711456150c45886f7072a1dfa37bc3710dee2ba458587628def114416387dc8123195c53586f680ef1f8c5838371160a22c4173843b0f8e11440488035162a24ec03b82fd0c890246228869d01221d9a3f1c7e3006a2c223f1cb0706e222c4228850b162a150c3f14b0991621db24f7cab313dd2c163e38059005e11442878b0506e22ba43cd47e38fee0e543f14b0585ce10dc3dc4ae387f20f9253ac4510ead28ae2ae886714ea0a7a415cab314550b9e1738b0516122b8c58c82828db3) (ReplayFast.packedGroup 6 0x70c3c1837105062bd4035805905c1148e009800f10de020e033808286b70dc4035408380021e02033c08300cd0b9e01780d380b2142a033c35b00ce034c3f3800b1186060c0f988f702a1020e03380830081034e566806785ce034c03342e785ce111c009808300ce2c34291852700ee2aa435785290f59019e17384470106019c3ed42e785ce034c1adc8b100ce1d42173c00f002622c41ad808300ce1d443b982e700ee1dc4451877515521da4294869c8a471f0429187c485cf0dc4173891a8a5300bc02c827e8a47003c451409186e2024457444b186e60bbc17982f507ae12c2255c4e90955143622a88870519139617e86848963164c51d44ad80ee1aaa233c0c90edd019e0418067089f1db4164c4470f75019e005842b00cd020e04180c5034e274c164442b82ca23921b1c50f00b50b2600589ff05910cee0b2811c86570bf447a42c98592004c00086e7159e020c0078a4b0f6603243ad842b001601dc4f086a7148200bc4a142e78a8a2ba2169c03505a50b26041800b13fe004c007843508f20004164807705cd0b26009800f086a11e424082c9005e0cac35886a514de01aa195c013001e10d42408479059200d45878013001e10d423c8af285cf0b9c18f8ae90a8a0cac35287a900aa191c06488eb150a1d62195c05700b2189435580c911d62a1434d431f8f56016435642e786e229bc02c87aa85930b9c28782c90f8501ae035828285cf09fc28787ab05930dc4574429b85fa0a6213fc3dd0437143c45e856d120104361b889508107020c3d241058af60e72041c013001e10d423c848101061ef455480d301f71f6414e83dd06e207241ac80e58daa15e2069c1c70daa016a041c0010106004c56b80c90e99020e04185d7058a270c009800f086a120423c832b00020294069801301f6041407280c90eb1041600980c90de103ee00980c90ec1034e38a87a90f7e034c36e40e586e6034e1ee8a468107020c3a540c9800e002c0b28a0481070c24009800f086a11e4554874f0e5e016c2a280670192002c39987490396020a064c37307ba28ec2b8885301921ce40e5829f01a60412064ca3b0ae2214c1b980130016284c14f82fd0c750226162898c810706ac11c816502a501ae1ee83231251019e00087b6809f0294035404786b2039414f40018026000417380828003011c056835300022b6438d8af114a20b22000c047015e02b40338001038e22c4064821b009e022442e81a90a8615740ab80010212004c007800b086a05441b1847d05860b045518467058a170c227829a809f013c38c40c9801e004c18d8046811307e413f40839552011a03dc5310219011e03d8047116212b43b5407b808e22c403d8013001e10d404187690112121405bc4470f590226000806706e6011c03d88b101061da401a80770d4a2bf4009805b0a22148c14b865d001e10d405981090896002c22387ad1122237c29483930ffa07b40e684e314d609842e3408380ee019c009800f05f62bc404188f30a560e6c2d888910d7d01ee03383730002071c04480c905ea0c1417d805b038e001c00585230a22151405b810f035203ec0ab81f700f6194a023c31f06761c8417d80770ed6011c353433b863e1c8417d800100ce1c6c0e3850d0ada157c14d82c5057e0c8c45f833a863f019c0008013001e0dcc272831f05f6240c479855b0106162c13385b1112210d4296847b09621e0c0e6849689cb019c02d8001147e019a044c0011056019e554808900ce1b8457882e180ee0b82171c4e50ec50b8634f80a70d190226009800f086a0b8c044800100160b84054848308fa14d437481f911ba055c223815103062902170c08905c20b8c0448af1067514d63da80a90dd50d5e19682c285c71b8c044c089088e0224000853505c60e6c1ab88b10ee10b8e29a8ad505c60a7229ac013001e10d423d8535001622c44ff87688a6b020c458877486b722c456a429d8e7e1ca2044c08906b60a7404482fb008e01dc357429d81120a741adcaa90f590a763b9852705f61bbc4b286ae8113004c007843508f21204000835b011214d41b881c906ae0e5c16082c5053a167c550855e8a6b2aa43d5408980020bec04187c306e2072404485d10a8626ba1adc013001e10d423c848106b6020c55487690f560b8e1b882e286b71f0c1b882e30ee9020e1ee808285c700040e483570a1a0e5c4b8408385f6020c19182e30aca15a442988650536253c1ad4083857e0b0c1628397010514b639580ab0f09149e39580a50dd5139605386de899f1bac053878481cb0f5c072445582c22432226cafd0c7d00060008b0887b300bc1cd88bc80032aa4000435586e60a0a133c72d01561e1a058c3d7085900a619189c2800302c4014875d0e5e0dcc1ec82fb1206011c2ac855b0aaa21941aa83dd05060a64223800104ce0cdc35843d986e6004c0058283066e1a940188afd1426191a18fc7470ef5064653b829c81630c7c014875d018a1e9c0c882fb088e0d4c009800f00ee10d405880a7008e1a7a058c6eb090a02c218fc75d0052031401a87a7088e07dc13381a705f6047c1a9844b0026002c14b83eb07b2086c3e28a1307ba0c7c2e543d986a60fac17d844b0026003c005829700ee284c21a831f08f20f641ee844d0b9608e425b8153099e058427943d9808e1ac2133c013001e)) (q (ReplayFast.packedGroup 6 0x10ba06cc0d9020d1b063d587b307ba1f0a234c1b30ca107ae144828b03d503c611780f0878b02a401183830789011610a83ad05220b0c160812f025a00440228a1b07a211a426046bf819212b209ec0a501ce035a09dc13b027a0a3235ec41505520cfc28d46b786d22ad41b646b5850e08b41e446b380b20c944f643c5878a0da2357c1bf0376227c129828c8d4b10c44d583a7093b0b0c2078a4d06d22a5453c4235842a04b425f8235093a296a34dc00505dd156e1ee887e82db05b40d1855a81f3035c11480f88d2f0b3c5584693851e10f446f468f888223fa342c01904cd197621b88da8cab0f7451a41b5886e06d203fc07f0a0d194e14788828c8f0084256463f814e12b231ec063144d15be0b2856e8c77122412481be8beb17d401f407b838e01ea31bc133109d184617e877c8bf700c458045f7890226222fac5170a09175600484348ba3120454945cd802600422e5c02d12590e1e1c38389085d172624281ba8b8f08d42e2c19b028d170e4e78a03154e14e22dcc47f12a9167e1e780f28b2f0e2c21e8a5c878705f409581a308dd09ce23683330a0106860d080a282070f0c1ff842e81b309cc06c810289eb097427a4593847e23b22c7c7970f3215ee1ee87a28adf10ec08c456984e228c22adc44102311566138889486a304ac10b40a186a20282066c0cd002114c60ad813f0231077623f81dd0a61155e0188a628a5b0df429640d18452034215cc225115907f611282b9153e21e203cc05d155601e20e8c1fd03a206ea2a8c18d14490f2605c80bf0802040203bc06100ee00420c3c47f037903461e480d082f7061c0bd45498f2a1e341ee878a8a8f27a42364539804a22aa29bc48b015e0daa29ac06502a106960b08152814306940504531947a06f2296c47d06d506661388199051902d607080b4881b103421743c5878a22921f4c3f907d114a602b82fd05d10f1615683c506d5149e09889a28a37229415483c313e90a0e18982a880ff146c03f412786e20a0a058c1e90ba9011e2248527088e049c0fb8035023e14a41b880470162150c0d68239143e293c538852b80aa19c2294c12702120a4c128882511be209a293c52909a9049e224812709aa14a43e9412789aa00d429481f7000a149c0938611002a1c12294c00513fd149e0e383730352151414145238516265a22ac02108a9032621d80c88a230a544da414180420502170c48314fd057602e815c82eb11f4499404790ce1574023412782660b840d68239133e054c0ba81570a6e049a26ac05b095912c603084b0831701840c544cf80c6135225bc291109512c647485911136062c1348910895b0a4c468417b82f60a32233cae309b511360d18898885711ec21b88d68853060c46184b912090d8e27484d88317060439d818a86ab05942c443318526237a184c23914ae2132171c05d14250b86099853d0a7614e42978127140e247216cc29111a90ad607b84290201031e01a80c68567005c08d429d80c2054a0c5c5910302062c4ed42838af2157c53642678526233202dc05b01fa0a0a0e1c4470f4106d6274846482e30b643bf416980621a5a07ec4450f7503ee57b86e480b70c243de80fd0efe05a402d817101f60dcc07e8013036a06cc3d341b58892070a0b8c0fb038e06d402d416980b605a407d800b09620dcc07e801308920ad40e1833102e21d4434e8a130899070e0b884670ea105a60e180fa80b703ec02d816904ce1e5a0b4c05b06e6004c1ee81b314762a040b4426786e603f402d8013001612c40e181690662099c351826502e21d9a133c00b0eae284c32241c386e6071c0e1418b8422062c09741b387ba099a07dc72f050603f407d8449056503ee1708013001e03ec21a88c3030612dc48240fb86aa03ec17082830026003c00588df053a1dc43a8876f136e284c182863e81f70a0c009800f036603ec46f82e283670a0c07e81b3053a0ace0b882b283670a0c07e8013001e10d423c829d02e206cc3b842e185c2004c14e8363001610ac3ae436381921d42170c2e106ab03f43bf42e18506003c17080fb14960b8e222852685c303f40b88283001e0a740d9877114960ace2228772853b1124141c05b0f3503ee07d829d06e22b920e1c6d50385099e49a89488387157c2bc800b14d906d61b986d5056506ce51180e5839203920b8c00b11862a2c0c1815504d2092a0b4c79d01921d5a07ec013001e21bc07e8013001e230c0d9843481fb05a422380fc82d31dcc02d893681fb016c22487a080b70d4c00589ff01fa003c00985b102d205c40e1843508fe06d4475805b0016054c0ab80770a220dcc13388b90c7a1d843ac805700d5099e3d5831f00d61f0a0b8c00b13fe004c07e8171038605a20b8c00f02ca05c421a41c386e6003c00985b100021efc3d4806b00b212b207ec16901662aec03380fd0a5a002c22389e10ec502c6287893b0af20bd4058835882d303f403384cf1162111c17140fd8a46019c0b48013001e10d424281c301fa0d520b4c013001e148c21a84851496019c0e180c906e622440b4826707ba28ec2b8851d0a5e01ac02c80570506283c17a80770d6629ac313428380ee1af2133c28300fa14aa0b4c2df016607b414b839306e6019c133878302d20f740e683eb0b890a0e360802f00b20d8a0e1c013001e10d42428a4b1122) (ReplayFast.packedGroup 6 0x116c237422185ee10842c185130b56093c262827d0442139c24c424f892e124c12784e6873708240e643158a0e143c2aa855f12dd0ade20681ba84bf053c2a681bc84bb2c443e941d18486074414641ed84160736530801308621abc4f281ba837f081c15b41718b26097c0fd828c81f712240df84dd037a0974112828c8197004c4ad4099859a0e7c16040138132004c220875c81332bac04c80cb0efd026605787af08ce07b400589ff000e003c03b80cb01f61aa43d381710be607341ba8059013103960728031054700bc39e41ed862a004c10f83970546119c1ba81cd124a07b42b881310a3a1cc42a942a3819603ea0f6c99311f62492079c2cd07410396576869881bf08cc51040cb9162032a06dc12f0e6e17e41428218812f10c41d68b13012e08ec26189c109fe036a065c76d08ce07240d38013087a110422880cb0f361cbc3d280b306ea07b406f8925072e0b0410f82a3028616fc09985f281bf039423340cb88a21e6c23383950a7a14940fb803500260e6c56680b300f604c409984ab018a004c06f80cb072e0b0410f82cd01e50e6e23383950a7a14940fb8035018a004c21e8431094a037c4e080cb072e0e6c160821f110208a425f87ba8957154c2f944a58016119c00989ff03ee07240078007018e268c09881330aa6185403b80590bcd119e009843d0f71119610f8553072e1f3222fc1f30a4d10de001850b0a5e25b20dcc1b915b9107e12480bd88622c4c27c84670b5d004e009878e80e701cc05e426b84d6054a09ec3ad138604f4073841d01b1103619a81be810b02144b3440189a6152c27341938326065c03a41a9837a06a42e442b78032087c1678391056e0afa1c8c391123d0a4e14985d2835f123c0d743f380ae1b7a1f8c1610dd50fb600e85cc87cb121445740c38186166a103c2cf040d013600c804c879f00343734245891209121e3ca8b07e10116027804484f7008413d422d845a224a1e0c0a70b390ed61c086d282db00940b641d1814e07420bbc1770a8d0ec60ef85968507007c14143af802e14c20d2c23d03490d8e00b83f286a3029c38a434f87ee1bb21a5c0ad0d490d264f589d884f72424286425381920042061c0250882238c061846482bf100421883ec811b001c0058093011a094c0af897284f31dfc0fb876c84a7002c1a78974848f0bfc02b83dd10b105260a48143044e04ba118c4470c4106d61a18470835f1be41ba83770fdd06662bf857c81c7088c071415f86960aa2082c1050a05035e23d8437086a11ec27484ab086e129411880d7001a096c0af828d048e136c0aa827912c1035e23d84e9036a28dc149829501ae066420f81af09ba13ac1f241af81ae06d451b8293052a066413d843709d2117c23d84a5095608c41e0419986c60fdc44540d788f610dc27484a5036a117c1a48a3705220a541d7800f095608c406b83b10332136c13a84b509f608620ccc25304d206bc0cc86d906a1035e274847b01ba035c1ea83b509b611d415c43b5896a26021d7c3c7076a0d8c25983ae876b0fdc20643b188f610dc27484a5146e0f3c14a8291076a0f1c1d884b306c50f3e2648a37052a0a4c0da83cf07ee0f921e7c43709d2117c23d84a5095608c41e744fb88ea074a264c43709d211ec25284ab0462109427d84c309910f3e1b1857304de0f0612986fe81c729241e085a101c50aae48381aa809b0b5c15583cf00990b86170820b0e2d1176148886e84030844100828c83a7074c0ec828c862310e4188845d147223044cc8341070d1cee146816b027f04fc08b4739887623ac4cd88a08e6b0bf45074733848e0a3237dc4270df5100601084008e5713a44644277811a09dc0474107852a0c6a06dc10701b51c86224880a8dff11d414646fb865e238237cc6fb0dfe0dc437c471b8e2e06ea38cc30b085d12ae23d843709550d8e23d83628e2f0cd44a64327864e247a2e3c1e90b1202c42e384a8866b094c44f8a6106691c560eb859286db0db41b5837b87460dec217471185f6215417446cf814e008c22081db035206ea1a7c341069e023224fc431097e127c0dd44d786160e1a200c887014a08240ed84d686670ccc3674207843e081c15f438d88020e3237bc1df145916760ed859c84e310c4096811b025609c408c45678866159a1f6c1db07d906360c6890504ea04ba37ac91312120a322e6c05d05c610cc2e646f3874a1bc61b686ef86d20b0c526840f07ea295215cc25305711bb6207833f085d1bae0ad828d04de09e40aa42b7882a146a0d4c269023a277408d40b583520adc05a46df85fa248225bc001096d081e20a86de836f02ac1038243036d1ba601084550236223408e40b1804202c2373c43302a628040a846e38466051a370c9fd02f6054236fc0230552229419f83868dbb0b0409e80d701d60b721d4c21514be25e406e41a181160684049423588620ea411a89ca893726a424d85d0893b10c424e836c8db710c40d78afe8db3068c4dc46d584a609a446944df89f211b2122c24509be09d40df426b849609ac0a846d3887a11f449845b984f214020eec1dd0b7108de23e8385119503de11b83d501ed16a6129826b0519135e08e811b036e22744eb44918a8221942d481ab06b2124426b43f1830605544618269137509c613883f083430d140d04417882a105c23846cf8652)))) (q (q (ReplayFast.packedGroup 6 0x3ac06c40f1805e1c7a075c295146e121c4f580ad0eba03863dc87250efe1aa40e482e7150503762438295086a004c1248a7b112e060c095854d029d0366222879a80df121c14a843500261bc41d18a95015a04bc06d84730e6e0aec1f1821909da01ba066c1f9005e2452037c89f09b9006e19a8013086900663b6844f0f4e006c14780cd06a60d9c3ae80d907d61ef403780190efe1ef41ee875d0be600ac09986930f7207240dc81f70c6e1b943978053132101be3de83dd051e1214329806f0033006412d821f059e004c1cb82bf00220c8c02989ec80df1edc3de875d028617cc099806f0f7206e427186e50b8213cc27883ff0806098c0eb822a81b30d4c147887111221ee404b8725006a03643bf827903920e540fb853d0be6149454b8465017a272407c84bc81b30a3c4488353083d01be2f98485087a057403787250dca03842de89c701e2167c25440cd8036113c1b3875d0f5e120c1d280ad02ea087c39287b90be6033407b877e819b05d41d280cd015e05d41d284830ac60da41bc897f08220372066c485055a25ea044c06110c5006e0448225019a006c3c787a70eba1ef43dc877f07ba0dc40e48a0f10be06cc17e82390f6e23ac325401b8f1e113c11280890f4e1ef41b3805b08f20a444c787b705f606cc1b986e501b21c9401a82470c96006c25b86a900b2088206cc3ad047604f45268b1301d6036436e40cd819a1e3a0aec0ab040503362278225011205743de83670f4e033439287b9006a0dc445b85710af2214c28789a500b20b1447c86a882bb089422780890f4e1ef41b3805b0522080c392865d006a1edc0d9824706de0dcc32586e503be006c0ae83e485ab08e4475864484fb07241b8885e844b113c1b387af041b09f408340898f1e0d9c04482d5089e1e9c148889108860a44448805b0f6e0bec10683730dca13e4263813d0e4a088402b886d0c95088601a88f4827b0eb411d813d1435083617d89d10b2a0f5c1cb849a84070eb4106849f08b9022622782d50f4e0d9c2408291149610d43dc80970e4a022402c82250d51025e1d685d7012e26a410188a881130dc422584cd095e00d457d80890a120be41eb83db0b1611641dc8220874f00ac48c42d58f5e0b541b3c4490f350b56227827d0a21067e0cf863a84eb0e644c34007800e0a3c1d383671175096e00c821f059e1af415f417585aa05d2127c4490f31089619b824e821f043c0cfc3a9001e16c2087c01308f609240fe81bd00ba070411284a10db6076426e827502f60a341eb814f033e055c237810f064614cc2b5825a875312240fe800d0b6107f612481fd03790b5e16b88a2815b0e9c4d580ad0ddd0e4617e893a837f18ec00985b08153173c00286d50239021e21c8183037e114409581770291013e097804f13860eb40548011010e10741d44383851e0e0a028c89700a10e0e0f6886e8417121410582b687030a4452540e781ce03bc024892686d707a42c48145009201ca1b2c44108f20e2c2e341b7890a1b3c1e0418780320b3c16083910756146a07bc1c903ed0336206845c8183076c0db86e880e70e2c03985a280df029c011828f087a0ec437b81df030e0e2c05f80c104ae230407b806f01990d7e1d689f114360f5425f423589060a5411a8434869f11f41af836b01ae0fa20bac36502ea02641a782c285ab0e941d1839f087a0e041da82d5085d097e057848b04bd0db6245871a83ef04cc0fb89a286bb10fc171433589061bca190c1e113f50b5e2478ad085a30f8429642bb885e0ccc168427785ae09da156c4f913520f3406e42a7866a06ea037c40500de040207fc35d01fd08ae46080230026030210bc87508d903e61348227042d030e0b280c281bb12ec11584c281770e9c05680f881530eb406e400780460e0c19082a7059e008c003838301520e8c1d382a7055a0b2c15d843106da10bc1fd80ba8643008c1c180a9055a10c41b442cd891602bc37842a586420bb4216400786f20b340038a95054903e607c80dc86cf0d9c1c180a907ee103c4534293941a0a4a1b3c38301520d9a1b2c38108fa0d9205ac1cb03ee02d2065c0cb0797007c43e43b5887a11f41af840307f20ed219fc8371066138c41a42d585960a9419f891e84ef0b542174007800e004c45240a384ee028c4b9828512c50f16187871887370a9415683410d350e360b2859a8697120c1e242e580e6047209bc71d005e1a8205dc0c1026e02ea15ec4110df5010602087e6845f23842dc850108de0a144ae4137845e0af209ac135026e0a320c3c1df030d0a761488a1484bf0d2c1d388bb0a22262c35b425b8c960bf402b82e483a70ff41e5842e82f305e40c289610b520a720e6c0590c4904fe11e813e829711b4237841b0a0104fe12d814e81eb005c0ad813e8103004c218823d04bd012e0e681fb0736004c21880b9130604e400b804b0102076c0ea856901e9020648b814b0379005600a80e7010106c64ef8462832f004c24e4081802602020b8c05313c102261b880888173004c21988c48097260c09c804a810302fc05c81b1071901460e9817080970014028804b0102065c251445189721142139c28d078605f409586d904e5114650582c28843195c2238680881b083404b408986b215c404488fc84fb004c13e43a180ca278213ec3a50939093e030818902a2) (q (ReplayFast.packedGroup 6 0x72602b861082cf0a5c0b340fd815e03f20e3c2a50551070e01082e4837f08f40e840fb848a03ea0c9c28903250236009808c835312140d441b584661ad2038c42300e101ce0398588835f061c1b2419d86160e6a0c7c37906f5062e22481c281ff0fd407f418786d602c20c0c0570399002600483ce82ef004c54a417180262ab2081c1090285023e05286dc8003000418a408185be001a03bc48b015e0a5419a808080e30fe4081853680870a4403b833711f201840c4846f011e05441a6804300e206720b3c6f9035e0dcc40141598056015c1954149805600d42f841438176001a09fc449103504f602a866c827700ac2f241378e061c1412d85ec8267004c163410f879a12ea085c4f9036a137a07ec9b1152a12741d182ba81f3121c0a140f7912220f2078c447100d039e223881681c3081c0c3403f858a00fa06dc17b029d03661b983710e11007e00f82ed050502ee22480ba817b153c3bc40bb8a9e1e6a056c50b0a860724184885a815700ac01885de8133111c42240878056178203dc02b0c0100de0308ab68067015c435401980ae190a003c019006e001c03d875d0316059c0c18a5f0d261dfc35480ad006603c203dc007015600dc00c838303062964461821100f60524144819b0496053a03dc25b043e10e4214400780f6001c0558037010e0062003c7bb01b2036c0d380ab006e006400380bd02e9001e04c80070d2e0d2405d40db8f7603643bf8019006e02ac06d808782ea021c46140db803200dc05582cd0916194c21440ad8f4e1ee43548059039202b205fc591096223a40c0806103fe083c4ed40ad838e230a055c019006e1d7405580ac817b060c21c825b01b502b63d3887113d602b40d380e0815b27ac3bf828f091209240df85b10ca6004c47681fd0382014c02e87250d521edc325802f02b102ae0558019006e21c43ae80f70f7102ae00c80ab0efd024600289e080f703643dd404f927e0dec4a04045890e02b201bc0190f4e013c1a9807b006e02442a48795008a1e24529871d073227ac35986a0808b05c405e80450436042c09b40bd808a039c3508137017d024601b807b009e00643d3818b0d4201640488789064a294c38e839913ce0f5c27c81830b5e29940bb84df04820d0c19c8201082a21ca048c18b09021d54148804511ae04dc0f68777086e07243c98a4b0fd900de03d804f00321e9c04880bd01f2059c4f5818314be00dc07e80531516055454d824a81fb1424287886505621efc13a872681f3013c05e809100f600643d380e701f2015c4df81cc81f3060c52f80370a1221943de82750e4903361ee886a817b0244157807b003212040c584f9030629940bb84df06860ce420a840f10e613642d7825904010246027807b00321e9c05e8091019a1e742bd82fb03161a8c02c82e90ada143c0178a530e3d03363d380bd01220064027810b052203344f0805d08520b0c1608323058a0fcc328864d07ba1c42066c05b021d024600c804f00f6016c05e875d0f4e039c048857b04161de407c879f019a292a07cca0f04fa0bf416a40cd801a0f1a048c05b06a61e9c14880451496082c09980cd01221ca436086ad005e086a066c78706b61e0a05ec07b00321fb403d875d009e016c00c820b017a03343bc40bd803201ec240804f06a6235c27c8183118602f40bb873704220904146407b81fa01ea073c18100c223a412a8559137501ee3ae807b0f35033646183c714b207cc0068131134628dc0e4879e80f701ec3c740bf80b2086a03dc019019a05d402780cd00321e9c07c835300b61ef41ee89e1069226fc0c188c314b20014029847303e611440988a6506460bac2b2877f0c96214c03d89a305fa0a7c37281c106de039c05f40f9809e033414880190f4e197407c87c50f820f7450782fd137e193a07cc2910cba27ac3d387bd13c2060c02988d906b603e2087c05900ae1aac35881cd036621b41b9868c8217063c226859081f30d4c36086ad07b21ca2066c291009e00643d380f9021e042c06641338f4e016418f80910d3d042e14888a302e2123c56287c713c22964299805d0262042c325410f837e16c4087844281f3013c00c842b00b603e406640e781ce036c06886dc81f3092444b88ed030604ac0a7813f027608b2066c7b901221dfa027c0cd0f5d01161488215008a001402740cd8f1e006406682350f4e075c3ae80f91162120c09989eb027904ce0c589bf0d52192c17e83b681f322c411a8483052a1e9c19a80f9086a27ac09940f9889603e421a41d785c20062099c0130e3e1e7409986a281f303e458140dd81ba0cd201bc03700661a520e3c1f3122903760098890819b03343d740ab8156122410482a7111d03363dd80d900320374066817594b2230c0c1844d08a211b2066c78f01b205d400c875d0f4e1dfc0e389eb0d5201640eb80cd0e49075e45d8ab106460b141f989bf0c95071e22581c9038e1ee45628acd0dca08dc1c283a3069d05d60ba80d8837301744634175815e122c00c80dd052a02061b68435040a07ec0c18a59010209ca06ec0dd0f75050e1f0837e81bb00643d380dd01b227ac0a1878e82bb060c15d80da8287121c0568511002604f63db87250d5204ce02c802f062903ae19983c281bb00643d380dd01d503e63bc80f78392296422f88c280df03740c1806e81d7) (ReplayFast.packedGroup 6 0x40c00581f680771104147889101e1002e164828f00161104448402382f611c2005c023001611041a580010315008e08f800b00da008c005810900760a3c026806104a6010c031404d8016042401d811f009a01f441c404d88821154011828f0ade077c1c680c90e7205940618317036a076c230816d014205ec14681470b9e013436a826f099610bc04e848d1311027620b84c080fb002c084803b0da21124005807d021200ec018883300b2210c13f882280fb002c16f80230d7e027405b4035832e1a9a005c00700160194188858104c2051421e838b033a153c01a82db084a0f4414984a71342078c0bd82170a6900d62c0830f028a01941888277087a0cbc19881d680170a3c01180070016022403e400b800e002c147800700ca038c533854f015a00e401a8168815b001c2a7806501c207dc22486710fee1b1c056882481c7001c00580e103ee153c224806500e6047c53487f7104a02b433840e1800e008c31f40cb80c22222051c8df016d021e018802b0bc501fe0798b13127e10ba039c031010d018e22488228053188c3418849005201fa01dc11f007607dc03680730146018c225818b099e18f40ec83e68147047c0368a6900e501b60c3806c80e701cc05180b38892010c40f40b1836a0142051c6cd00e7110422a802300e6028c03080b10892010c3fb882510360b8c52786e109c60f74338823902ae0bfc248858d08ad02c6021803c8147110408f86d714e21b2c12d85e703fe00ac123862a80e7047c0db80730315021e01c8086811b00ac123407d8826233a031c023065a099c0be80cb00c6023420c835680c70a3c011806310c6028a01dc03b031600ec0fb8441023e096c46b806d091a01ce2208023014e076c29c80a9036a096c028406d8b1202c4039819b0dc500ee03e81f7089600ec03684491036027622084550046169403284f703b20c2c0e383c503a621d41e981c303c205ec1f8846c80db1104018803d0892207c17182470ce100f62248828807707dc08f81af036e12bc220844b01c2038c22a81ff09e6153c41a833f088200c403e802301661fec30a8675012a015428485070a0a162c28c85870a2e00ec0ab815b00da114c04e82f5067a0c1c49e88c1058a170c1658387007a16ec20489a681c707dc08f81af0f7a038c41d81ff0882016407081b7095e00c401180b309c6200433b861905fe23c404a81570a1214142c5851700750806123867e81c700c4123844105c6192a01dc11d0232070409880c7092a038c01d41ff88820b8a05bc0b70a9e062a06ec54f105d028e19380a2800b001406e41cd849a07320fec001124d01c600e8070837f12140df407383d201ca041c0010105038600080e083f7148c02f41f985be03aa033c00100cd0056000801483ef050c02f87ca83bf10e40ef41f185222a920f7c9590af22b720f6c2fd0f9d077e18c83891181071e0e384d71149076627e86fa83af0bcc17782bd061608ba0e8c183029d06e602a8642815b0154056417380aa190202fc05f000d04f6013850b01a604f202fc17300be060c47288c314b2277c4cf400b80160f2a0b9c06511ca2a2c1e381730336296200fc02700aa02542fa400b8026002c4ce8313003e0bc20d8c81d01a6184a0cbc0550c91063e2a780ea80ef01dc07540a3865a018c0be80cb014505f612d80130d0901fe013805500fd034e01380d281d703ac3bf417580b2015c31340eb8f4e03ac0ef800682230a442fb40eb82ea00043c7806702220a440be8007002e004402987bd07ba06e4522864b0d5203ac294417d80021eba0bac78f02ea04420bbc0310ef905d6081800100ce0a4400387af002e01c452286a9030200c428785790abe0b5c08687b882231db40888363000d057602b808187ba0bf4040894f0ab50446021811102ba001c0eb8765087e10ec3b8892f0edd057655e80068223001c0008abd0ed503f602c80570c5103ee088814e81f3154414640eb8062215a06ec43b067502be02e89e08003010c00040a9803a1342040c2fd10aa14a2000c54f00021e9a03bc06505b101c6171805d00260042037c4471091014608d85c50239013e0b183c8800308341648000808b111c420401b85f60bf4343400180360004166839f015e0114027805105a203aa027c2910cba02bc19a848b056e0b341cf898103f60814228804f0512076444c840704b2129c1be81d0809f0cd413940458002006c24580af056e07ec10282cd07460e7c12f83350522013c2d8806f0dea110c03b8071051208fc1d984ef01f60f8407e804480e3122c05782b703f60814166839f051a07c4548847502fa101c1948333025601c40f781b080ef122c05782b703f60814166839f06a203e414683331521013e0008077003501161a380448003006c12f804f0036122c1488001010221dc3ef400183ae006c245829100020202027c2a30d71011616082bf073e0cca00dc291003603743b6801b009e0a442438989008a0634461890b14b101be288893f0026065c0c78940809f1db400d804f008a0a444518013032e05dc16883a302b9013e00d876d052226d4009819702ee013c037844280370a440548483003502a63b6808102ea10ec0b289e1030602a44614001800226243f541df8882096a0ebc0590d390746199846a839b0fbc200408f949a023a094c3bf0251))) (q (q (ReplayFast.packedGroup 6 0x4e00087f68023197c332866306b61962007c01109120074124800f002606f40e7811501b5003e2448435001e067a00ec1d502c222d2008c011087e11fc21a85d5001e0772008c0bb002210ec1b3829100f10046002801d0046016c008810b000a027c0278063061a0194419867504ca1b2a032c0f10531018e41c86cd0e1620bc41d82fb02ed013e224811f103e29c440d88230bf6013a011c02305c5016e00e807715be0a4412d886f01cd004600e810b002e00140318297072601841f5844901660c3402d80430022163c2db4063808601da00ec10b000a00740398065013e01d41868063010e0272031c36700d6018a03ac0dd10721c2c4178adb1075019603b8291023e00140858449003a01cc03a809f00f602ac2a4881900ca204c123866880f7110403cc86f059101de224880b03160a3c43d4075903e0a44408887b008101ce22480430f350196301870103de203a011c013002e058c02e8079143e019403a8151039e026c2d4401d803a058c02e81a505c6004c0b8815100ca064c0114067800a013a01cc03900f5018e31180e30d05013e2248704809300ac0e4403587ba07ba019c4410015008e0e7828c802b041c00a401b87ba2b7200ac5d109f20fd407f810f071d001608580048017000414a831b03150016010800b023e00140ed80a703ba0d9c03e804901ea013c00a8431037a024c0dd400580420014009802300ee032c00d40238892002c40f80231015006e002801308661124042800b021221b400d80ab1016158440888190cd2153c123880c80370014219801310da10ec00d80330d9a037441c86770a9e015418288f5105d00ce00d8005010a10cc009886d087610fc323809f0101006e224801a800b001402180630042001403080090892022400dc023103d001600580331022001404780770192020a002c03300162044019880105c6023c033803308aa00840028035008e01340e080c70e450016019808f00ce0a4406e8455088e0214010800b023e022c0088053000a011c050813b00e6006a050c83100e604ea047c24f006700cc0c7803300c6016c03b80228067023c01982e3010a002c031854f0a92047c07280b704361e9a019c2e30142023c011805b023e039422a8021008e01340f4854f013e00ca050c2e3011e008402d8455008e01340f481c10046047c072808509aa027c3d388d7027605ec24684ff08e20c8c06380cd0e59023e04280210016047c05080ab00c607c4045808f000b02941488021002207c400240a1814a0214010811f00460a440f8808b002202a4002c16506aa15bc002846103460282054c0a5008e0a44010801100a6021408f808103d20142040c7a701020384018802b0bd1020604083dd04360d6c01585da8127090c0df821c811f1e543218791048e1e9a045c0a50959020e04180768113020c065404983b6013c01080650352115408d80c1079203bc02481fc80fb00840ed806500fa10c40de81bb047a0f2411480d1009a033c047407d8042076c0328455008e030402640739386175c1098341138a0b72032c0a902c6017403c8431022e26f40a881bb044e1cec45940238046062a026c10d0791011e01081e1036a046a019c0ad0ff5008e0428021021211240118033086609741288089007a1fdc1b881b3008d00ce030844900b60214010803300fa233c133818502aa163c1f582690b66048c2da403388aa0084030805b05c600cc08d81b50dd2290c04981548067021422a806104d6056c17181e102f20a340aa826d0115008e224805b0212047c011825d04a229c41b882650ce201742b3402380421154019807d0642008c08e81650265008e190807d075e1154042800b038207a4171817b09fe008c2368343009a019419c842309ea0c744fc8476809b0c8c0428449004200240aa823909aa163c19c8423020201343f987f90e6a196a026c05b0f3a14fc42f855506e229f440e403380b6008408f8033015202c408d4033889201cc22a8085038207a40f082e302f604ec27f8023064600cc02980650b1e21ac40e87f30cda03140638742806711240398155047201342c780bd0fe600cc32d40bd8356217c2a1837103621b22026c449017a06ac2a185450a160134093852b0c5d013e010828701da013c0a0409f83021e9a049c26d0341022e030809301160d1404f413b82f6092c146815b029d04ce0bd84ff004625ac2364105962a19ca062c0c506e224ec2878301060615e42af84470b5a0d644d2840b07760412086c2b511090216042810b80020d9a081c001101503ce000813e810b0214124897c810b02143bf40e380560e42056c80503da1982004c1650ade00241294085823e02b4042804081bb00c409d4085815a0d9c0d380210016047c0888133019601dc04280dd1072204436682fb06c102b61b380ad0592008407180670196069c0fc82910016047c50a808501e607c450f82390d521c9402c82d281e704440c080e081e30bf4325408581960a4407280850021038e005878e803723d4223801a81c3143c2af857911ea043417d84e4816f06e435040ad86ce153c3d34085814a12044e183ad06be023c1098084814306d40a3409d906620d433a81c50d9501f622a83af06420a32023c745008e206a031c44900c501b626f810b10e9018e005880a809b049c2ab86ac8017) (ReplayFast.packedGroup 6 0x1db44848737025e04ac089814f04d20a3400e823903e627ac018800f0a1215040d687fa801300d414640058eda02bc3b6800d000a02fc0044005804600843b6896902be00440028013047a0092004c76d004600340108015005200ac14081610012294c017c76d004624240c18905029e002c504814b084e11da015c0230042003400a80290eda242407c4029850e03a401540158eda008c0068021002a0a1c06f802a802b008c3b68029006e0052014c76d004600340108029000a095c0b081d08027008c010876d0862004c017845506c60012006c76d004624240f081e5051a05fc5128033001a262401a400d801a278201bc02300421db448481fb0272260c0bf814d051a079408b4035831a1db2009c0230eda10c40094033804600843b6843104e200bc22a827b06c62864002817f04d203ea018c05313c21db2002c005009900be0028046805700141e44029800a2212012c0050379000e1d080030047017c3b6400591621db4575854f0009006e1ba85a68033009c01785ee802f059c0b9893a8007000c3b64011827225a4008812d122e012c102816a8013008421d888702de002408c401581720d8a009c45504f6083c50c401182720aca007c02d004e1b12004c43b0011002e1208732801304d40b7890c800f000c0a14005800e000e002854f000a000c21f83310315001600582910012000c21f800511be0352005c0670013002c0048291000610fc051400b801e0024075800b0e720a4400980010006003c08f838100221084020802502ba039a009c003146e10fc46f806e8023059421f856f023a255c0d181e7050a0654395824b0b9d002e0058009001e03ac00082910022000c21f811f088e08c421080450082228c015824710910046004829d00050026004800b86ba000a004c13f0012000c21f8005002211ec00584e901ae00540c5400b802600440028003087e002c0c5804f006e0624036401380121c82008c0090892202c33882fd000610fc005803d0caa207a004c003087e0a3c46f818a800700242a78003000a00440ff83ed0e0500460048003000a004438380170025004600c80050012000c007811f00221c3200cc0050012000c00c801b005218c438080d904ca008a014c0090006001400bc70f0e0618cc1b880168047010c348401b8032002414882af0006001414b844100ea04dc3838713011a18ca00cc0050012000c009c0010e1500460b2843b01d600941c680510d1d002603380038176000c004844910360a440384009800620d40018009088e003c224881b01d601941ba87fb0cea185402180b50d96015403d4009802620bc001c00907da000a004c00300320dcc0088009002e19fa004c0090023000c00c8373023e006c14880170022010c01185f70841008e001801906e6006c00b800f03f20a5c0098022802f015c14d4011801e006c0fc800300320dcc14b8449002600440e580290062059400b823902a6014c1ad806280631a24021835b00b218b2014c37308d1008e33e818100b50046008804302e9006e001801906e61124007867100ae0bf41c8829f024a157c2a2890f0ef1006600184490026003c00c86791042056403c40198892111c0078377003207e400d81cb008603f406e80c70a1e072431c855f032219ea00dc65f009201da00cc377089219bc3fa82fd053e0724034855e8007000c0ff88150006003c009801903fe1c8439c837503f21fc44098031039615dc40c401983fe2042001c013000620ec40a828f08820064448809880331124009800f0052003c00481f9108e187c41f802b0401002622488248007111c007800306ea008c0e5801b089600d401c8019001200cc0fc81110056183201cc28f0bee0b2201ac01b0046072c00183750892004c0078029001207e4334881900d6181a004c44b0892199c0048057006500a632980c3091a0c6403f879a8037008c0018375001e006c014872103f200c6148807301ce181c04b80b50e8100a6223828f088222443dd401b8046000c0e58375001e00c40fc8029003615dc2bc861d0cfa015c4ac40298396111c34186230086015c01580b50dae24543a78123005100c6224882303960dd42bb803c8047004c011800f0fe2003c01d40238892003c01181f9006a010c0c040038026003c40081cb088e000c408828f088203da001c00f10022044007828f088210d4246824f03f2010c07e80dd0d9a19dc30c80c70006245404a874b0a2a048401f85d6802f0aac0d584e10a86252c4fc4009806200e43618061002e002203dc3750396142454e84470aea147c432858b0542249424c83bd08160f7c0cc839c80f320840fc861a806724542878a9d0aea07d42cc803280ef1fd40fc85fc8067073424c4013801e042400084470892004c03d81cb01e600cc0ff807905c6097450f89530472251a019c0f30212111c224807b006601da03dc001052a20b4128831a80ef01e4224800f088e004c0e580770056049448785430a7614842ae858506ee2754150829f092e088c17b812880f3112408140778892000440581c90ce101460288956806b003c00286fd101220042ff8035100901d644880d480e722440734051851607ac028406b80ae00d2032c02b0292021c11d861680c7001431a866b0d1617741ba802b0209016e2ec8677074e19a2011c00f0fed)) (q (ReplayFast.packedGroup 3 0x53a002c76d03061cdc011890902c20594004400381221db2000c76d13c21db40c180030f4e001421880230eda242439b812f0256044c0a78269051a00740068001087e002c4f586a9047207cc02e8441130610ec0188003001e004407888f50032297c01740118bd6183c30586090a92006c302400f8002009c0698543035a003c2a4821b0fdd003e0788016801b10c4011876d12121cdc097812b0226053c134828d003a08e40f9813100ba11044c189eb0062000c00685f3001e03c42e580110a8606b435d865b13ee007a008c13d0d51003e3c4802d0a1215040d687f0801b008c3b689830006185400180230862) (ReplayFast.packedGroup 0 0x3800300021db401189090306230c002811d0572)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15752 : (runProg 6 (evenMask 217) (s15752,get4 s15752 0) p15752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h13 h50 h51 h52 h57 h67 h77 h85 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u16 := (R (R (R (R Z6325 u13 13) u52 52) u77 77) u116 116)
  have u80 := (R (R (R (R Z6326 u13 13) u52 52) u77 77) u116 116)
  have u64 := (R (R (R (R Z6327 u13 13) u52 52) u77 77) u116 116)
  have u128 := (R (R (R (R Z6328 u13 13) u52 52) u77 77) u116 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s15752 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7712 u52 52) u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1395,(R u112 Z2387 112),Z6839⟩,⟨Z329,(R u96 Z1643 96),(R u113 Z2930 113),(R (R Z7025 u52 52) u116 116)⟩,⟨(R (R Z721 u77 77) u80 80),Z1937,(R Z3260 u128 128),Z7249⟩,⟨(R u85 Z1186 85),Z2170,Z3756,(R (R Z7439 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7779,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1426 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6872 u52 52) u116 116)⟩,⟨(R Z403 u80 80),Z1750,Z2990,(R (R Z7072 u13 13) u77 77)⟩,⟨(R u51 Z945 51),Z1975,Z3418,(R (R Z7299 u13 13) u77 77)⟩,⟨(R u96 Z1244 96),Z2223,Z3863,(R (R Z7459 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z7835 u52 52) u116 116),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u85 Z1501 85),(R u113 Z2558 113),(R (R Z6935 u13 13) u77 77)⟩,⟨Z510,(R (R Z1815 u67 67) u115 115),(R Z3050 u115 115),Z7127⟩,⟨Z1029,(R u112 Z2061 112),Z3559,(R (R Z7356 u52 52) u116 116)⟩,⟨Z1307,(R u48 Z2261 48),Z5410,(R (R Z7486 u13 13) u77 77)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u96 Z1560 96),(R Z2783 u117 117),(R (R Z6986 u52 52) u116 116)⟩,⟨Z567,Z1880,Z3158,(R (R Z7194 u13 13) u77 77)⟩,⟨(R u85 Z1126 85),Z2122,Z3642,(R (R Z7410 u13 13) u77 77)⟩,⟨Z1347,Z2327,Z6739,Z7598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7722 u52 52) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1400,Z2401,Z6843⟩,⟨Z346,(R u96 Z1649 96),(R u113 Z2937 113),Z7030⟩,⟨Z883,Z1948,Z3323,Z7269⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2180,Z3763,(R (R Z7444 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7786 u52 52) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1445 96),(R u112 Z2477 112),Z6894⟩,⟨(R u65 Z441 65),Z1761,Z2996,(R (R (R (R Z7076 u13 13) u52 52) u77 77) u116 116)⟩,⟨Z967,(R u119 Z2009 119),Z3437,(R (R Z7304 u13 13) u77 77)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2231,Z3870,(R (R Z7463 u13 13) u77 77)⟩⟩,⟨⟨⟨Z187,(R (R Z7842 u52 52) u116 116),Z187,Z187⟩,(R u85 Z1510 85),(R u51 (R u49 Z2591 49) 51),(R (R Z6939 u13 13) u77 77)⟩,⟨Z522,(R Z1843 u52 52),(R (R Z3103 u116 116) u128 128),Z7142⟩,⟨(R Z1041 u116 116),(R u112 Z2070 112),Z3595,Z7374⟩,⟨Z1316,(R u112 Z2275 112),Z5637,Z7494⟩⟩,⟨⟨Z256,(R u96 Z1599 96),(R u119 Z2833 119),(R (R Z6995 u52 52) u116 116)⟩,⟨Z594,(R (R Z1896 u33 33) u53 53),Z3189,(R (R Z7199 u13 13) u77 77)⟩,⟨(R u85 Z1131 85),Z2133,Z3666,(R (R Z7415 u13 13) u77 77)⟩,⟨Z1353,(R Z2345 u77 77),Z6747,Z7613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R (R Z7748 u52 52) u116 116),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,Z1404,(R u112 Z2430 112),(R (R Z6850 u52 52) u116 116)⟩,⟨(R Z351 u67 67),(R u113 (R u65 Z1701 65) 113),Z2965,Z7045⟩,⟨Z920,Z1956,Z3328,(R (R Z7281 u52 52) u116 116)⟩,⟨(R u32 Z1210 32),Z2185,Z3830,(R (R Z7448 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7801,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1452 96),(R u113 Z2508 113),Z6909⟩,⟨(R Z455 u77 77),(R u51 Z1771 51),(R u51 Z3007 51),(R (R Z7081 u13 13) u77 77)⟩,⟨Z989,(R u119 Z2019 119),Z3493,Z7310⟩,⟨Z1290,Z2237,Z3881,(R (R Z7469 u13 13) u77 77)⟩⟩,⟨⟨(R Z191 u67 67),(R u32 Z1535 32),Z2754,(R (R Z6945 u13 13) u77 77)⟩,⟨Z548,Z1851,Z3109,(R (R Z7158 u52 52) u116 116)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R u112 Z2076 112),Z3615,(R (R Z7398 u13 13) u77 77)⟩,⟨Z1336,(R u112 Z2285 112),Z5724,Z7532⟩⟩,⟨⟨Z285,(R u96 Z1603 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7003 u52 52) u116 116)⟩,⟨(R Z612 u80 80),(R Z1922 u117 117),(R Z3205 u128 128),(R (R Z7209 u52 52) u116 116)⟩,⟨Z1139,Z2144,Z3697,(R (R Z7420 u13 13) u77 77)⟩,⟨Z1359,(R u48 Z2363 48),Z6771,(R (R Z7691 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7758 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1409,(R u112 Z2434 112),(R (R Z6863 u52 52) u116 116)⟩,⟨Z380,(R (R Z1733 u33 33) u50 50),(R (R Z2971 u50 50) u57 57),(R (R Z7062 u52 52) u116 116)⟩,⟨(R Z932 u81 81),Z1967,Z3375,(R (R Z7294 u13 13) u77 77)⟩,⟨(R u96 Z1236 96),Z2204,Z3849,(R (R Z7454 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7818 u52 52) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1466,(R u113 Z2554 113),Z6925⟩,⟨Z506,(R Z1787 u33 33),Z3044,(R (R Z7101 u52 52) u116 116)⟩,⟨Z1018,Z2025,Z3500,Z7317⟩,⟨(R Z1302 u81 81),Z2242,Z4831,(R (R (R (R Z7476 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1549 96),Z2771,Z6982⟩,⟨(R Z562 u67 67),(R Z1865 u116 116),(R Z3152 u117 117),Z7164⟩,⟨Z1114,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3635,(R (R Z7403 u13 13) u77 77)⟩,⟨Z1340,Z2300,(R (R Z6725 u52 52) u116 116),(R (R Z7552 u52 52) u116 116)⟩⟩,⟨⟨Z296,(R u96 Z1607 96),(R u113 Z2921 113),Z7019⟩,⟨(R Z617 u80 80),Z1929,(R u119 Z3248 119),Z7238⟩,⟨(R u85 Z1177 85),Z2164,Z3706,(R (R Z7435 u13 13) u77 77)⟩,⟨Z1376,(R u112 Z2377 112),(R (R Z6800 u52 52) u116 116),Z7702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z7715,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,Z1396,(R u112 Z2388 112),Z6840⟩,⟨Z336,(R u96 Z1644 96),(R u113 Z2933 113),(R (R Z7026 u52 52) u116 116)⟩,⟨(R (R Z772 u77 77) u80 80),Z1942,Z3317,(R (R Z7251 u52 52) u116 116)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z2171,Z3758,(R (R Z7441 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7782 u52 52) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1432 32),(R u112 Z2472 112),(R (R Z6873 u52 52) u116 116)⟩,⟨(R Z405 u80 80),Z1752,Z2991,(R (R Z7073 u13 13) u77 77)⟩,⟨(R u51 Z954 51),Z1977,Z3420,(R (R Z7300 u13 13) u77 77)⟩,⟨(R u96 Z1245 96),Z2226,Z3866,(R (R Z7460 u13 13) u77 77)⟩⟩,⟨⟨⟨Z180,(R (R Z7836 u52 52) u116 116),Z180,Z180⟩,(R u85 Z1503 85),(R Z2574 u116 116),(R (R Z6936 u13 13) u77 77)⟩,⟨Z511,(R (R Z1817 u67 67) u115 115),(R Z3051 u115 115),Z7128⟩,⟨(R Z1038 u116 116),(R u112 Z2064 112),Z3560,Z7362⟩,⟨Z1310,(R u112 Z2269 112),Z5594,(R (R Z7487 u13 13) u77 77)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1561 96),(R Z2784 u117 117),Z6989⟩,⟨(R Z588 u16 16),(R (R Z1892 u33 33) u53 53),Z3163,(R (R Z7195 u13 13) u77 77)⟩,⟨(R u85 Z1127 85),Z2125,Z3656,(R (R Z7412 u13 13) u77 77)⟩,⟨Z1349,Z2333,Z6740,(R (R Z7599 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7735 u52 52) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1401,(R u48 Z2402 48),Z6845⟩,⟨(R Z347 u67 67),(R u96 Z1652 96),(R u113 Z2939 113),Z7035⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1951,Z3325,(R (R Z7272 u52 52) u116 116)⟩,⟨Z1191,Z2182,Z3813,(R (R Z7445 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7788,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1446 96),(R u112 Z2478 112),(R (R Z6895 u52 52) u116 116)⟩,⟨(R u65 Z446 65),Z1762,Z2997,(R (R Z7077 u13 13) u77 77)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u119 Z2015 119),Z3456,(R (R Z7305 u13 13) u77 77)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2232,Z3874,(R (R Z7465 u13 13) u77 77)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1515 u77 77),Z2734,(R (R (R (R Z6940 u13 13) u52 52) u77 77) u116 116)⟩,⟨(R Z536 u9 9),Z1845,(R (R Z3104 u116 116) u128 128),(R (R Z7146 u52 52) u116 116)⟩,⟨(R u85 Z1070 85),(R u112 Z2071 112),Z3596,(R (R Z7377 u52 52) u116 116)⟩,⟨Z1317,(R u112 Z2279 112),Z5675,(R (R Z7495 u52 52) u116 116)⟩⟩,⟨⟨Z267,(R u96 Z1600 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7000⟩,⟨Z595,(R (R Z1897 u33 33) u53 53),Z3190,(R (R Z7200 u13 13) u77 77)⟩,⟨Z1133,Z2134,Z3668,(R (R Z7416 u13 13) u77 77)⟩,⟨Z1356,(R Z2346 u77 77),Z6754,(R (R Z7618 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7754 u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1405,(R u112 Z2431 112),Z6853⟩,⟨(R Z352 u67 67),(R u113 (R u65 Z1704 65) 113),(R (R Z2967 u50 50) u57 57),Z7046⟩,⟨Z922,Z1957,Z3333,(R (R Z7282 u52 52) u116 116)⟩,⟨(R u96 Z1229 96),Z2186,Z3842,(R (R Z7450 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7803 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1456 96),(R u113 Z2509 113),(R (R Z6911 u52 52) u116 116)⟩,⟨Z459,(R u51 Z1773 51),Z3031,Z7084⟩,⟨Z992,(R u119 Z2020 119),Z3495,Z7312⟩,⟨Z1296,Z2238,Z4404,(R (R Z7471 u13 13) u77 77)⟩⟩,⟨⟨Z194,(R u96 Z1546 96),(R (R Z2756 u50 50) u53 53),Z6963⟩,⟨Z551,Z1853,Z3115,(R (R Z7160 u52 52) u116 116)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z2083,Z3620,(R (R Z7400 u13 13) u77 77)⟩,⟨Z1337,(R u112 Z2286 112),Z5809,(R (R Z7533 u52 52) u116 116)⟩⟩,⟨⟨Z293,(R u96 Z1604 96),(R u119 Z2869 119),Z7008⟩,⟨(R Z613 u80 80),(R Z1923 u117 117),(R Z3206 u128 128),Z7210⟩,⟨Z1147,Z2145,Z3701,(R (R Z7421 u13 13) u77 77)⟩,⟨Z1360,(R u48 Z2364 48),(R (R (R (R Z6787 u13 13) u52 52) u77 77) u116 116),Z7697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7770 u52 52) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1410,(R u112 Z2435 112),Z6866⟩,⟨Z391,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2983,(R (R Z7068 u13 13) u77 77)⟩,⟨(R Z933 u81 81),Z1971,Z3385,(R (R Z7296 u13 13) u77 77)⟩,⟨(R u96 Z1238 96),Z2205,Z3854,(R (R (R (R Z7455 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z7820 u52 52) u116 116),(R Z162 u2 2),(R Z162 u2 2)⟩,(R (R Z1490 u13 13) u21 21),(R u113 Z2555 113),(R (R Z6926 u52 52) u116 116)⟩,⟨Z507,Z1796,(R Z3046 u115 115),(R (R Z7122 u52 52) u116 116)⟩,⟨Z1021,(R u48 Z2041 48),Z3553,Z7318⟩,⟨(R Z1304 u81 81),(R u48 Z2247 48),Z4901,(R (R (R (R Z7477 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1556 96),Z2773,Z6983⟩,⟨(R Z563 u67 67),(R Z1869 u116 116),(R Z3153 u117 117),(R (R Z7173 u13 13) u77 77)⟩,⟨(R u85 Z1122 85),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3637,(R (R Z7404 u13 13) u77 77)⟩,⟨Z1341,Z2306,Z6728,(R (R Z7555 u52 52) u116 116)⟩⟩,⟨⟨Z298,(R u96 Z1608 96),(R u113 Z2924 113),Z7020⟩,⟨Z671,Z1930,(R u119 Z3251 119),Z7241⟩,⟨(R u119 (R u85 Z1178 85) 119),Z2167,Z3716,(R (R Z7436 u13 13) u77 77)⟩,⟨Z1388,(R u112 Z2378 112),Z6811,(R (R Z7706 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7720 u52 52) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1397,(R u112 Z2389 112),Z6841⟩,⟨Z341,(R u96 Z1645 96),(R u113 Z2934 113),Z7028⟩,⟨(R (R Z773 u77 77) u80 80),Z1943,Z3319,(R (R Z7259 u52 52) u116 116)⟩,⟨(R u85 Z1188 85),Z2172,Z3759,(R (R Z7442 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7784 u52 52) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1440 96),(R u112 Z2473 112),(R (R Z6886 u13 13) u77 77)⟩,⟨(R u65 Z434 65),Z1759,Z2993,(R (R Z7074 u13 13) u77 77)⟩,⟨(R u51 Z956 51),Z1990,Z3424,(R (R (R (R Z7301 u13 13) u52 52) u77 77) u116 116)⟩,⟨(R u96 Z1247 96),Z2229,Z3868,(R (R Z7461 u13 13) u77 77)⟩⟩,⟨⟨⟨Z183,(R (R Z7840 u52 52) u116 116),Z183,Z183⟩,Z1505,(R u51 (R u49 Z2589 49) 51),(R (R Z6937 u13 13) u77 77)⟩,⟨Z512,Z1818,(R (R Z3077 u52 52) u64 64),Z7137⟩,⟨(R Z1039 u116 116),(R u112 Z2065 112),Z3561,(R (R Z7364 u52 52) u116 116)⟩,⟨Z1313,(R u112 Z2273 112),Z5633,(R (R Z7488 u13 13) u77 77)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u32 Z1573 32),(R Z2785 u117 117),Z6991⟩,⟨(R Z590 u16 16),(R Z1893 u33 33),(R Z3181 u64 64),(R (R (R (R Z7196 u13 13) u52 52) u77 77) u116 116)⟩,⟨(R u85 Z1128 85),Z2130,Z3661,(R (R Z7413 u13 13) u77 77)⟩,⟨Z1350,(R Z2343 u77 77),Z6741,Z7605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7742 u52 52) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1402,(R u112 Z2428 112),Z6846⟩,⟨(R Z348 u67 67),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2942,(R (R Z7038 u13 13) u77 77)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1954,Z3326,(R (R Z7278 u52 52) u116 116)⟩,⟨(R u119 Z1192 119),Z2183,Z3814,(R (R Z7446 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7794,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1450 96),(R u112 Z2481 112),Z6896⟩,⟨(R u65 Z447 65),Z1763,Z2998,(R (R Z7079 u13 13) u77 77)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2016,Z3458,(R (R Z7306 u13 13) u77 77)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2235,Z3875,(R (R Z7466 u13 13) u77 77)⟩⟩,⟨⟨(R Z189 u67 67),(R u32 Z1523 32),Z2748,(R (R Z6941 u13 13) u77 77)⟩,⟨Z541,Z1846,Z3105,(R (R Z7152 u52 52) u116 116)⟩,⟨(R u85 Z1071 85),(R u112 Z2073 112),Z3613,(R (R Z7383 u52 52) u116 116)⟩,⟨Z1327,(R u112 Z2280 112),Z5689,(R (R Z7525 u52 52) u116 116)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1601 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7001⟩,⟨Z605,Z1899,Z3192,(R (R Z7201 u13 13) u77 77)⟩,⟨Z1134,Z2135,Z3670,(R (R (R (R Z7417 u13 13) u52 52) u77 77) u116 116)⟩,⟨Z1357,(R Z2347 u77 77),(R (R Z6758 u52 52) u116 116),(R (R Z7620 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7756 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1406,(R u112 Z2432 112),(R (R Z6857 u52 52) u116 116)⟩,⟨Z354,(R u113 (R u65 Z1705 65) 113),(R (R Z2968 u50 50) u57 57),(R (R Z7053 u13 13) u77 77)⟩,⟨Z927,Z1960,Z3351,Z7284⟩,⟨(R u96 Z1232 96),Z2187,Z3847,(R (R Z7452 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7805 u52 52) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1457 96),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z6916⟩,⟨(R (R Z483 u2 2) u9 9),(R u51 Z1775 51),Z3032,Z7088⟩,⟨Z1016,Z2021,Z3496,Z7313⟩,⟨Z1299,Z2239,Z4496,(R (R Z7472 u13 13) u77 77)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1547 96),(R (R Z2757 u50 50) u53 53),Z6964⟩,⟨Z557,Z1857,Z3121,(R (R Z7161 u52 52) u116 116)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R Z2105 u9 9) u33 33),Z3632,(R (R Z7401 u13 13) u77 77)⟩,⟨Z1338,(R u112 Z2287 112),Z5810,Z7539⟩⟩,⟨⟨Z294,(R u96 Z1605 96),(R u119 Z2870 119),(R (R Z7010 u52 52) u116 116)⟩,⟨(R Z614 u80 80),Z1924,(R Z3207 u128 128),Z7220⟩,⟨Z1148,Z2146,Z3703,(R (R Z7422 u13 13) u77 77)⟩,⟨Z1371,(R u112 Z2375 112),(R (R Z6788 u13 13) u77 77),Z7698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7773,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1411,(R u112 Z2436 112),(R (R Z6869 u52 52) u116 116)⟩,⟨(R Z400 u80 80),(R (R (R Z1736 u2 2) u33 33) u50 50),Z2986,(R (R Z7069 u13 13) u77 77)⟩,⟨(R Z934 u81 81),Z1972,Z3412,(R (R Z7297 u13 13) u77 77)⟩,⟨(R u96 Z1241 96),Z2214,Z3860,(R (R Z7456 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z7821 u52 52) u116 116),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u85 Z1497 85),(R u113 Z2556 113),(R (R Z6932 u13 13) u77 77)⟩,⟨Z508,(R Z1812 u115 115),(R Z3047 u115 115),Z7125⟩,⟨Z1023,(R u48 Z2044 48),Z3555,(R (R Z7326 u52 52) u116 116)⟩,⟨(R Z1305 u81 81),(R u48 Z2249 48),Z4947,(R (R (R (R Z7478 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u96 Z1558 96),Z2780,Z6984⟩,⟨(R Z564 u67 67),(R Z1870 u116 116),(R Z3156 u117 117),Z7174⟩,⟨(R u85 Z1124 85),Z2110,Z3639,(R (R (R (R Z7405 u13 13) u52 52) u77 77) u116 116)⟩,⟨Z1342,Z2312,Z6730,Z7579⟩⟩,⟨⟨Z300,(R u32 Z1632 32),(R u113 Z2927 113),(R (R Z7022 u52 52) u116 116)⟩,⟨(R (R Z695 u13 13) u16 16),Z1931,(R u119 Z3254 119),(R (R Z7242 u52 52) u116 116)⟩,⟨(R u119 Z1181 119),Z2168,Z3718,(R (R Z7437 u13 13) u77 77)⟩,⟨Z1390,(R u112 Z2385 112),Z6832,Z7709⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7721 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1398,(R u112 Z2390 112),(R (R Z6842 u52 52) u116 116)⟩,⟨Z342,(R u96 Z1648 96),(R u113 Z2936 113),Z7029⟩,⟨(R (R Z774 u77 77) u80 80),Z1944,Z3321,(R (R Z7266 u52 52) u116 116)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z2177,Z3760,(R (R Z7443 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7785 u52 52) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1444 96),(R u112 Z2474 112),Z6890⟩,⟨(R u65 Z440 65),Z1760,Z2995,(R (R Z7075 u13 13) u77 77)⟩,⟨(R Z957 u17 17),Z2004,Z3427,(R (R Z7302 u13 13) u77 77)⟩,⟨Z1254,Z2230,Z3869,(R (R (R (R Z7462 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨⟨Z186,(R (R Z7841 u52 52) u116 116),Z186,Z186⟩,(R u85 Z1507 85),(R u51 (R u49 Z2590 49) 51),(R (R Z6938 u13 13) u77 77)⟩,⟨Z520,Z1822,Z3081,(R (R Z7139 u52 52) u116 116)⟩,⟨(R Z1040 u116 116),(R u112 Z2067 112),Z3589,(R (R Z7371 u52 52) u116 116)⟩,⟨Z1315,(R u112 Z2274 112),Z5636,Z7491⟩⟩,⟨⟨Z247,(R u32 Z1574 32),(R u119 Z2823 119),Z6992⟩,⟨Z593,(R (R Z1894 u33 33) u53 53),(R Z3182 u64 64),(R (R Z7197 u13 13) u77 77)⟩,⟨(R u85 Z1129 85),Z2131,Z3665,(R (R Z7414 u13 13) u77 77)⟩,⟨Z1351,(R Z2344 u77 77),(R (R Z6742 u52 52) u116 116),(R (R Z7612 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7745,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1403,(R u112 Z2429 112),Z6847⟩,⟨(R Z349 u67 67),(R u113 (R u65 Z1695 65) 113),Z2946,Z7040⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1955,Z3327,(R (R Z7280 u52 52) u116 116)⟩,⟨(R u119 Z1193 119),Z2184,Z3823,(R (R (R (R Z7447 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7797 u52 52) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1451 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z6898⟩,⟨(R u65 Z452 65),Z1765,Z2999,(R (R Z7080 u13 13) u77 77)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u119 Z2017 119),Z3488,Z7307⟩,⟨Z1281,Z2236,Z3879,(R (R (R (R Z7468 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨(R Z190 u67 67),(R u32 Z1532 32),Z2750,(R (R Z6944 u13 13) u77 77)⟩,⟨Z544,Z1848,Z3108,Z7153⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u112 Z2074 112),Z3614,(R (R Z7387 u52 52) u116 116)⟩,⟨Z1335,(R u112 Z2281 112),Z5720,Z7529⟩⟩,⟨⟨Z282,(R u96 Z1602 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7002⟩,⟨Z606,(R Z1920 u117 117),Z3193,Z7207⟩,⟨Z1138,Z2136,Z3679,(R (R Z7418 u13 13) u77 77)⟩,⟨Z1358,(R u48 Z2351 48),(R (R Z6764 u13 13) u77 77),Z7690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7757 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1407,(R u112 Z2433 112),Z6861⟩,⟨Z365,Z1712,(R (R Z2970 u50 50) u57 57),Z7059⟩,⟨(R Z930 u81 81),Z1962,Z3352,(R (R Z7293 u13 13) u77 77)⟩,⟨(R u96 Z1235 96),Z2189,Z3848,(R (R Z7453 u13 13) u77 77)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7807 u52 52) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1458 96),(R u113 Z2553 113),Z6918⟩,⟨(R (R Z484 u2 2) u9 9),(R u51 Z1785 51),Z3038,Z7100⟩,⟨Z1017,(R u119 Z2022 119),Z3498,(R (R Z7314 u52 52) u116 116)⟩,⟨(R Z1301 u81 81),Z2241,Z4656,(R (R (R (R Z7474 u13 13) u52 52) u77 77) u116 116)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1548 96),(R (R Z2759 u50 50) u53 53),(R (R Z6965 u52 52) u116 116)⟩,⟨(R Z560 u67 67),Z1859,(R (R Z3130 u53 53) u57 57),(R (R Z7162 u52 52) u116 116)⟩,⟨Z1095,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3633,(R (R Z7402 u13 13) u77 77)⟩,⟨Z1339,Z2295,Z5816,(R (R Z7540 u52 52) u116 116)⟩⟩,⟨⟨Z295,(R u96 Z1606 96),(R (R Z2892 u116 116) u128 128),(R (R Z7016 u52 52) u116 116)⟩,⟨(R Z616 u80 80),Z1925,(R Z3208 u128 128),(R (R Z7221 u52 52) u116 116)⟩,⟨(R u85 Z1175 85),Z2156,Z3704,(R (R Z7434 u13 13) u77 77)⟩,⟨Z1374,(R u112 Z2376 112),Z6799,(R (R Z7699 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7776 u52 52) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1412,(R u112 Z2437 112),(R (R Z6871 u52 52) u116 116)⟩,⟨(R Z401 u80 80),(R (R (R Z1737 u2 2) u33 33) u50 50),Z2987,(R (R Z7071 u13 13) u77 77)⟩,⟨Z936,Z1973,Z3417,(R (R Z7298 u13 13) u77 77)⟩,⟨(R u96 Z1242 96),Z2217,Z3862,(R (R Z7458 u13 13) u77 77)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z7834 u52 52) u116 116),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1499,(R u113 Z2557 113),(R (R Z6933 u13 13) u77 77)⟩,⟨Z509,(R (R Z1814 u67 67) u115 115),(R Z3049 u115 115),Z7126⟩,⟨Z1027,(R u112 Z2058 112),Z3557,(R (R Z7347 u52 52) u116 116)⟩,⟨(R Z1306 u81 81),(R u48 Z2259 48),Z5345,(R (R Z7482 u13 13) u77 77)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1559 96),(R Z2782 u117 117),Z6985⟩,⟨Z565,Z1871,(R Z3157 u117 117),(R (R Z7189 u13 13) u77 77)⟩,⟨(R u85 Z1125 85),Z2113,Z3641,(R (R Z7408 u13 13) u77 77)⟩,⟨Z1343,(R Z2319 u13 13),Z6738,(R (R Z7591 u52 52) u116 116)⟩⟩,⟨⟨Z323,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2928 113),(R (R Z7024 u52 52) u116 116)⟩,⟨(R (R Z720 u77 77) u80 80),Z1934,(R u119 Z3255 119),Z7245⟩,⟨(R u85 Z1185 85),Z2169,Z3735,(R (R (R (R Z7438 u13 13) u52 52) u77 77) u116 116)⟩,⟨Z1394,(R u112 Z2386 112),(R (R Z6833 u52 52) u116 116),Z7711⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15752 ok15752)

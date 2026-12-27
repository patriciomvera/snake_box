import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24280 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371783753541599313964) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 129751902650476) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1125981278891327508) (lf 119311307530437) (lf 119311307530437)) (lf 3416479)) (node (node (lf 1466515) (lf 9150666034429723279432) (lf 1466515) (lf 1466515)) (node (lf 16711622825) (lf 134149546344558) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 8707773020082839044132) (lf 138003407855771) (lf 138003407855771)) (lf 3178821)) (node (node (lf 102814874558611) (lf 141301337702412) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819226783) (lf 945840593673273370) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 7748515314347014651954) (lf 1712289) (lf 1712289)) (lf 3506559)) (node (node (lf 11879653541) (lf 1157532867782803498) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 6567734525950431543316) (lf 59928551661581) (lf 59928551661581)) (lf 69827109511223) (lf 8043618171436002656284))) (node (node (node (lf 92919001391241) (lf 7896134300734210031662) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987297813) (lf 84671523045402) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 801725403449671706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925)) (node (node (lf 86321931657349) (lf 9298239990318203011150) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015911276699) (lf 945846087204503564) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 90167873224740) (lf 8389369885) (lf 8389369885)) (lf 3162451)) (node (node (lf 51129237069845) (lf 141300801323082) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515697) (lf 882798994982993962) (lf 1515697) (lf 1515697)) (node (lf 1007659) (lf 1062947375842918450) (lf 1007659) (lf 1007659)) (lf 9371864802941729341456)) (node (node (lf 95669055742090) (lf 1157554858552557618) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449862223) (lf 9002749779680795328532) (lf 7449862223) (lf 7449862223)) (lf 140754200232120) (lf 9150566931048665137180))) (node (node (node (lf 42333143965709) (lf 9372062981116543303732) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460757) (lf 93467616018474) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 1062934181703385114) (lf 5973385241) (lf 5973385241)) (lf 3408159)) (node (node (lf 12282175635) (lf 9372063014101892137072) (lf 12282175635) (lf 12282175635)) (node (lf 4094124061) (lf 945853783786012684) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 882798992835510314) (lf 6375989279) (lf 6375989279)) (lf 3211625)) (node (node (lf 10671579279) (lf 141297177182228) (lf 10671579279) (lf 10671579279)) (node (lf 116561924391109) (lf 97866065297458) (lf 116561924391109) (lf 116561924391109)) (node (lf 138554371571884) (lf 1098986069137719364) (lf 138554371571884) (lf 138554371571884)) (lf 7896161310237346398232)) (node (node (lf 846773498580123812) (lf 141300801011786) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448521) (lf 801722104512135188) (lf 14027448521) (lf 14027448521)) (lf 2072701) (lf 8043618172535514284062))) (node (node (node (lf 927837191354318991) (lf 7896161328929044070458) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564855) (lf 1098986070345678916) (lf 1564855) (lf 1564855)) (node (lf 67626341195803) (lf 765702104525652004) (lf 67626341195803) (lf 67626341195803)) (lf 3277107)) (node (node (lf 10268876937) (lf 10805641320) (lf 10268876937) (lf 10268876937)) (node (lf 4228341815) (lf 137447141654540) (lf 4228341815) (lf 4228341815)) (node (lf 729169) (lf 9224317886243199926314) (lf 729169) (lf 729169)) (lf 3408249)) (node (node (lf 160532187643941) (lf 1157554856941944858) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 115458251227218) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 9003074072938827055186) (lf 68727597867061) (lf 68727597867061)) (lf 8043537106642709839900)) (node (node (lf 3288703017) (lf 1126029660020228204) (lf 3288703017) (lf 3288703017)) (node (lf 119861130461395) (lf 945837292990906388) (lf 119861130461395) (lf 119861130461395)) (lf 69827243729007) (lf 9371846801737359360040)))) (node (node (node (node (lf 10000343173) (lf 9371864818334892130348) (lf 10000343173) (lf 10000343173)) (node (lf 168229171806259) (lf 738671711876317204) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470319301) (lf 738675008666370074) (lf 134704470319301) (lf 134704470319301)) (lf 3547567)) (node (node (lf 14161436819) (lf 8855365009061525962828) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 90169483231244) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 945846088681275428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342661)) (node (node (lf 102815008776331) (lf 141303619682316) (lf 102815008776331) (lf 102815008776331)) (node (lf 499761) (lf 765702106136264740) (lf 499761) (lf 499761)) (node (lf 62129453998121) (lf 7748542335944778924082) (lf 62129453998121) (lf 62129453998121)) (lf 7379400270195359711248)) (node (node (lf 12416524425) (lf 141298653528106) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849541) (lf 8707556838504631844884) (lf 121509793849541) (lf 121509793849541)) (lf 1684415537923153974) (lf 9371783744745506291740))) (node (node (node (lf 756688309946753156) (lf 8855401021365870575662) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716973740181) (lf 909817293809729572) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 882790196742488090) (lf 1761367) (lf 1761367)) (lf 3375385)) (node (node (lf 117110136316053) (lf 9298122900026426048596) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 90167872618508) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 7231925411090868355114) (lf 14832853149) (lf 14832853149)) (lf 3293523)) (node (node (lf 85837127663781805736230924) (lf 9530359841) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 1062942980078141482) (lf 2105521) (lf 2105521)) (node (lf 8389501005) (lf 1062947376514039858) (lf 8389501005) (lf 8389501005)) (lf 9372080975723843518480)) (node (node (lf 24741897609229) (lf 1125997774183022642) (lf 24741897609229) (lf 24741897609229)) (node (lf 999913480378728590) (lf 7231889370199221420052) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827377979451) (lf 9372062967922403770396))) (node (node (node (lf 1207006483456327693) (lf 9371864823832450269238) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 9002857885867424759956) (lf 93467616133162) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 1062934182374506522) (lf 14564384981) (lf 14564384981)) (lf 3260709)) (node (node (lf 14429905049) (lf 88520619204628) (lf 14429905049) (lf 14429905049)) (node (lf 4094009373) (lf 1126007667169984524) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 7748542331546732412970) (lf 17114587355) (lf 17114587355)) (lf 3457393)) (node (node (lf 8191210140627843104910) (lf 141297177247764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924366468) (lf 1062957273729302596) (lf 116561924366468) (lf 116561924366468)) (node (lf 69826572574767) (lf 9224317903835385970762) (lf 69826572574767) (lf 69826572574767)) (lf 9372080980121890029592)) (node (node (lf 1433647) (lf 1157562556744679498) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 801722105451659284) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672658288700) (lf 9371783745845017919518))) (node (node (node (lf 10035389090458612408332) (lf 9371927876426256826426) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639541) (lf 111059802112074) (lf 8120639541) (lf 8120639541)) (node (lf 67626072629275) (lf 801730900605157412) (lf 67626072629275) (lf 67626072629275)) (lf 3424565)) (node (node (lf 14563877001) (lf 17248092278) (lf 14563877001) (lf 14563877001)) (node (lf 4228309023) (lf 882786900355088404) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 1125993373519118378) (lf 1827033) (lf 1827033)) (lf 3506553)) (node (node (lf 99517145063557) (lf 1125988427864424474) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416455883) (lf 1126015365093998674) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675405039931916340) (lf 129749754937448) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8043555121041219354652)) (node (node (lf 7583703081) (lf 141303619698804) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 81371243282452) (lf 1744981) (lf 1744981)) (lf 2105473) (lf 9298122875837170237480)))) (node (node (node (node (lf 13221666949) (lf 9298140892434703007788) (lf 13221666949) (lf 13221666949)) (node (lf 102266796671155) (lf 1062930885047582740) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311307415701) (lf 7748398207562563272730) (lf 119311307415701) (lf 119311307415701)) (lf 3293453)) (node (node (lf 46732801155093) (lf 9372062994310682837068) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 111060204470284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 9224317882944665042980) (lf 1810525) (lf 1810525)) (lf 3424585)) (node (node (lf 6862900449933387776138) (lf 141297177444372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 945846091231412260) (lf 1564857) (lf 1564857)) (node (lf 909421) (lf 9002920932959310135346) (lf 909421) (lf 909421)) (lf 6862900443329807499280)) (node (node (lf 1400875) (lf 141298653642794) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 9224065672569438814228) (lf 130306960629957) (lf 130306960629957)) (lf 113643749955258445950943320) (lf 8043708243428550230044))) (node (node (node (lf 900812294652559497) (lf 9372026949020989390894) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460787) (lf 90169081184292) (lf 134702859460787) (lf 134702859460787)) (node (lf 7986667603) (lf 8707773014585280905242) (lf 7986667603) (lf 7986667603)) (lf 3490073)) (node (node (lf 117110136283269) (lf 9371927891819419615318) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010609527555859234970) (lf 909820588183601164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353229) (lf 8707664936990316838954) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 137449759162490) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 1125993374861443114) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 909834884250943556) (lf 68726792233005) (lf 68726792233005)) (lf 8043483061248158040088)) (node (node (lf 90673421238059478307651596) (lf 1157554859760517188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465169) (lf 8707628896098669903892) (lf 5436465169) (lf 5436465169)) (lf 8255135803) (lf 8043555122140730982430))) (node (node (node (lf 113810124972175) (lf 9371909859828724056118) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 945853787410153522) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1125984577426210842) (lf 14564368585) (lf 14564368585)) (lf 3457321)) (node (node (lf 117658348617874) (lf 10805690504) (lf 117658348617874) (lf 117658348617874)) (node (lf 12685107373) (lf 115456103563276) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 9002920928561263624234) (lf 14967038111) (lf 14967038111)) (lf 3277173)) (node (node (lf 270353) (lf 1157518573057687578) (lf 270353) (lf 270353)) (node (lf 7047028805) (lf 1126007668512604228) (lf 7047028805) (lf 7047028805)) (node (lf 111225898279995991998988336) (lf 1062960570653573194) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7526983236581629083676)) (node (node (lf 12819226795) (lf 1157559258746617938) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7748542319452104507412) (lf 1728595) (lf 1728595)) (lf 139105067180253) (lf 9150566932148176764958))) (node (node (node (lf 936836693155233928) (lf 8855355999663247949896) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639157) (lf 115457848623186) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 7748515306650433257508) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 50029859676187) (lf 141297579147276) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 1062930885450235924) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 9224434979833511772202) (lf 1810649) (lf 1810649)) (lf 3391869)) (node (node (lf 98967322140804) (lf 1157554857613033508) (lf 98967322140804) (lf 98967322140804)) (node (lf 119860593524939) (lf 129751902437484) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905641074869) (lf 1099008059236008044) (lf 136905641074869) (lf 136905641074869)) (lf 6862999529118679597084)) (node (node (lf 11879702673) (lf 97865662087180) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045651) (lf 1062930883302752276) (lf 64327672045651) (lf 64327672045651)) (lf 1056881) (lf 9372080988917983051816)))) (node (node (node (node (lf 92918464454789) (lf 9150404811357684154414) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 738675010411200538) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 765696606967513114) (lf 134705007206549) (lf 134705007206549)) (lf 3457297)) (node (node (lf 1243039680132513813) (lf 9371909873022863589454) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 103916399583387) (lf 137448483930124) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 1062939679395774500) (lf 6241869853) (lf 6241869853)) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 141298653839402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 1098968478562287652) (lf 1548473) (lf 1548473)) (node (lf 1007727) (lf 8707809056576439468082) (lf 1007727) (lf 1007727)) (lf 9371765723749927010320)) (node (node (lf 96218878664843) (lf 945853789087875122) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 7748371182666264117268) (lf 1695823) (lf 1695823)) (lf 113643749955257345633878072) (lf 8855401011470265925660))) (node (node (node (lf 11476885643) (lf 9371864822732938641460) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 801734201287524394) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 9224281848650087874586) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 7822230218758660702340) (lf 9372081014206750490710) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224218816401005428890) (lf 93465870680076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087631) (lf 9224173771055123808298) (lf 6376087631) (lf 6376087631)) (lf 3490145)) (node (node (lf 1288063580436160538) (lf 1157522970701611028) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 117111747322053) (lf 97866065182770) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127393965) (lf 1062957271581818948) (lf 139104127393965) (lf 139104127393965)) (lf 9371765728147973521432)) (node (node (lf 130303739125925) (lf 1126007669787672644) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965257) (lf 9224137730163476873236) (lf 7583965257) (lf 7583965257)) (lf 139654890217658) (lf 7379535385880762466334))) (node (node (node (lf 113811198828687) (lf 9372080996614564446262) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639155) (lf 97865662644274) (lf 12416639155) (lf 12416639155)) (node (lf 14564270233) (lf 7748398213060121411620) (lf 14564270233) (lf 14564270233)) (lf 3457325)) (node (node (lf 1253401) (lf 88521021915162) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 129750291808268) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 8707809052178392956970) (lf 778333) (lf 778333)) (lf 3211639)) (node (node (lf 1319057) (lf 1157536165243994138) (lf 1319057) (lf 1319057)) (node (lf 118761216090308) (lf 111060204765258) (lf 118761216090308) (lf 118761216090308)) (node (lf 140753663295664) (lf 1126010965705211978) (lf 140753663295664) (lf 140753663295664)) (lf 9150296715071022415900)) (node (node (lf 855780697969082510) (lf 17247944808) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 185823505596499) (lf 9002920916466635718676) (lf 185823505596499) (lf 185823505596499)) (lf 9445872513900345000124) (lf 9372062969021915398174))) (node (node (node (lf 10403094675) (lf 9371873840927309676616) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 134149546344552) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 882795694837497892) (lf 122610245001371) (lf 122610245001371)) (lf 3473729)) (node (node (lf 1270064576834273307) (lf 141299189956620) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 1125981280233537556) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 1098971775486558250) (lf 1777873) (lf 1777873)) (lf 3506557)) (node (node (lf 1499311) (lf 1125990077601628196) (lf 1499311) (lf 1499311)) (node (lf 1679437) (lf 9530425454) (lf 1679437) (lf 1679437)) (node (lf 136355885252788) (lf 1126034055449444462) (lf 136355885252788) (lf 136355885252788)) (lf 7379535384781250838556)) (node (node (lf 16174686381) (lf 97866065444914) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 1098959680724385812) (lf 64327135043605) (lf 64327135043605)) (lf 2105585) (lf 9371765739143089799212))))) (node (node (node (node (node (lf 1204357) (lf 7527172396562072010796) (lf 1204357) (lf 1204357)) (node (lf 1378133375436881971) (lf 9530572910) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 7453223280784909303834) (lf 134704738771155) (lf 134704738771155)) (lf 3449251)) (node (node (lf 1728659) (lf 9372026963314640552008) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 9127772270) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 909817292064899108) (lf 138003407790235) (lf 138003407790235)) (lf 3195205)) (node (node (lf 102814874558603) (lf 17247830028) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325167) (lf 1062934183985119258) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 882803390882021426) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 7895891089861657165840)) (node (node (lf 12416524453) (lf 1157536166317735978) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 7453178241490100633620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 66528440148023) (lf 8855274910680699322396))) (node (node (node (lf 110511187435657) (lf 8043708253324154880046) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 765702105733611556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 801725403986542618) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077)) (node (node (lf 99516339658901) (lf 9372026966613175435342) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528610995) (lf 90166933094412) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 1125990074984284196) (lf 14832853205) (lf 14832853205)) (lf 3195219)) (node (node (lf 51129237069837) (lf 141301338194002) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 909820592747266090) (lf 1515681) (lf 1515681)) (node (lf 614443) (lf 97863917699122) (lf 614443) (lf 614443)) (lf 9298122862643030704144)) (node (node (lf 102266125508746) (lf 141299190448178) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912858300559) (lf 738671710668357652) (lf 114912858300559) (lf 114912858300559)) (lf 2056315) (lf 9298140883638609985564))) (node (node (node (lf 42334217707533) (lf 9372080995515052818484) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 1062942979675488298) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 84669778165786) (lf 8120901705) (lf 8120901705)) (lf 3178789)) (node (node (lf 14429659283) (lf 9372081028500401651824) (lf 14429659283) (lf 14429659283)) (node (lf 8389107771) (lf 97863514603532) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 9002893906963499352106) (lf 8523603999) (lf 8523603999)) (lf 3285391)) (node (node (lf 122606218076303) (lf 1098966829697499156) (lf 122606218076303) (lf 122606218076303)) (node (lf 954875284611965060) (lf 1125997772907954226) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1135039063399170220) (lf 8707809069770579001418) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 9298122867041077215256)) (node (node (lf 8707709976289488486564) (lf 141300801060938) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948559) (lf 8707664924895688933396) (lf 16174948559) (lf 16174948559)) (lf 68727732084845) (lf 8855274911780210950174))) (node (node (node (lf 927837191354310794) (lf 8855419042361449857082) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655833) (lf 945866981549686858) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 9224137738959569895460) (lf 67626072694859) (lf 67626072694859)) (lf 3309875)) (node (node (lf 12416393365) (lf 17248092264) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 738671712278970388) (lf 4228341791) (lf 4228341791)) (node (lf 663585) (lf 1062942977796407338) (lf 663585) (lf 663585)) (lf 3424633)) (node (node (lf 160532187676709) (lf 141297579835418) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302231115) (lf 1062964970310697042) (lf 5302231115) (lf 5302231115)) (node (lf 66528305913909) (lf 1098993765584846930) (lf 66528305913909) (lf 66528305913909)) (lf 6862963500321660567580)) (node (node (lf 3288702993) (lf 17247944814) (lf 3288702993) (lf 3288702993)) (node (lf 117661972979858) (lf 9002956945263654748180) (lf 117661972979858) (lf 117661972979858)) (lf 115457138711704186097745982) (lf 9371864816135868874792)))) (node (node (node (node (lf 11074084997) (lf 8855364991469339918380) (lf 11074084997) (lf 11074084997)) (node (lf 102816619602099) (lf 765693309640589332) (lf 102816619602099) (lf 102816619602099)) (node (lf 117112149942421) (lf 738675009203240986) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 1220629) (lf 9298086866831360507980) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 93468018163724) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 8707809048879858073636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162439)) (node (node (lf 120407194820747) (lf 137449758998540) (lf 120407194820747) (lf 120407194820747)) (node (lf 466993) (lf 801730903155294244) (lf 466993) (lf 466993)) (node (lf 66527500509225) (lf 909824988243640370) (lf 66527500509225) (lf 66527500509225)) (lf 7822122127965194256400)) (node (node (lf 97318121808009) (lf 1157554858015686698) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 693635713857699860) (lf 130305886871749) (lf 130305886871749)) (lf 1684412239320891446) (lf 7527172387765978988572))) (node (node (node (lf 900803498022609028) (lf 9150548926545760272430) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702591025331) (lf 945846090828759076) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401683) (lf 9224254827052323602458) (lf 5973401683) (lf 5973401683)) (lf 3408153)) (node (node (lf 99516339626117) (lf 9371909876321398472788) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109995) (lf 1125990074983677964) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 7453286339975785627690) (lf 14832804045) (lf 14832804045)) (lf 3342675)) (node (node (lf 103914386186389) (lf 17248141422) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105505) (lf 93468018720810) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 97864454619186) (lf 68727060930637) (lf 68727060930637)) (lf 5829873772398985314328)) (node (node (lf 59926403964965) (lf 1157562555134066738) (lf 59926403964965) (lf 59926403964965)) (node (lf 999913480378728590) (lf 7453250299084138692628) (lf 999913480378728590) (lf 999913480378728590)) (lf 8389615675) (lf 9372080982320913285148))) (node (node (node (lf 1207006484530167821) (lf 7896134305132256542774) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 9002839869819446395028) (lf 1125993374458789930) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 1098962979259269146) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 12282224787) (lf 141303619682337) (lf 12282224787) (lf 12282224787)) (node (lf 8389107757) (lf 111057654333452) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 909820590197129258) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 1318945) (lf 1125988427461771284) (lf 1318945) (lf 1318945)) (node (lf 712777) (lf 107761669881924) (lf 712777) (lf 712777)) (node (lf 62129856700463) (lf 1062960569982451786) (lf 62129856700463) (lf 62129856700463)) (lf 6346391615862070296604)) (node (node (lf 11879702699) (lf 141301337882706) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 7453367392674450538516) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672121417788) (lf 8043699237328807100446))) (node (node (node (lf 1225023082331373585) (lf 9372026955618059157562) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825541145) (lf 1098989368880562250) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 8707664933691781955620) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 7969822190145161560200) (lf 137449759113338) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341879) (lf 909808498119360532) (lf 8523341879) (lf 8523341879)) (node (lf 1827025) (lf 1062942977930657834) (lf 1827025) (lf 1827025)) (lf 3539321)) (node (node (lf 99517413499013) (lf 1157562553523453978) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455051) (lf 129751902421096) (lf 113813212455051) (lf 113813212455051)) (node (lf 1675407238955171892) (lf 134148204118120) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9297933718055750565916)) (node (node (lf 7583703057) (lf 1157562559563251828) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 1098959680724336660) (lf 48933972369477) (lf 48933972369477)) (lf 1056895) (lf 9371909852132142661672)))) (node (node (node (node (lf 13221798021) (lf 9372026947921477763116) (lf 13221798021) (lf 13221798021)) (node (lf 100067639189650) (lf 81372988162068) (lf 100067639189650) (lf 100067639189650)) (node (lf 134704738771093) (lf 765696606027989018) (lf 134704738771093) (lf 134704738771093)) (lf 3326221)) (node (node (lf 46732801187861) (lf 9372081008709192351820) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 129751902421004) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 90167336304676) (lf 6241869909) (lf 6241869909)) (lf 3457353)) (node (node (lf 8043492070650799079562) (lf 88521021964314) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564849) (lf 90169483788324) (lf 1564849) (lf 1564849)) (node (lf 1007725) (lf 909824989183164466) (lf 1007725) (lf 1007725)) (lf 8043492064049366286352)) (node (node (lf 3959791659) (lf 1157562554597195818) (lf 3959791659) (lf 3959791659)) (node (lf 990906280989769924) (lf 6272631656766815633428) (lf 990906280989769924) (lf 990906280989769924)) (lf 113643749955258445950943288) (lf 7896161312436369653788))) (node (node (node (lf 10403045515) (lf 9372062977818008420398) (lf 10403045515) (lf 10403045515)) (node (lf 99517816152213) (lf 1098968478159634468) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384979) (lf 909811794506760218) (lf 14564384979) (lf 14564384979)) (lf 3522841)) (node (node (lf 6641530511650192507012) (lf 9150666042126304673878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029098) (lf 945849385739436044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 801734199542693930) (lf 14832738461) (lf 14832738461)) (lf 3375457)) (node (node (lf 990895282853224602) (lf 141304022548602) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 178125984563269) (lf 882803393029505074) (lf 178125984563269) (lf 178125984563269)) (node (lf 139104396091597) (lf 9002920942854914785348) (lf 139104396091597) (lf 139104396091597)) (lf 6862900447727854010392)) (node (node (lf 97318390292645) (lf 141300398407748) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 765693307895758868) (lf 5436448841) (lf 5436448841)) (lf 139105067032763) (lf 6862972508620426952734))) (node (node (node (lf 96217938911371) (lf 9371927874227233570870) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508531) (lf 97865662529586) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 6567806592340562624548) (lf 16711885013) (lf 16711885013)) (lf 3522857)) (node (node (lf 117659959230610) (lf 17248141448) (lf 117659959230610) (lf 117659959230610)) (node (lf 12685107357) (lf 129749620686860) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 909820591136653354) (lf 17114587343) (lf 17114587343)) (lf 3309941)) (node (node (lf 1319071) (lf 1157522971104264218) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321028) (lf 945866981952340042) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 111225898279994892218925104) (lf 9224434997425697816650) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7822131141761518780444)) (node (node (lf 11745452175) (lf 141301337997394) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 909808495569223700) (lf 50033618231379) (lf 50033618231379)) (lf 139105067180221) (lf 9298140884738121613342))) (node (node (node (lf 936845490254913678) (lf 9298077857433082495048) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639145) (lf 1098993766927073362) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 8707745998485074772004) (lf 122610245066955) (lf 122610245066955)) (lf 3375425)) (node (node (lf 50031738724379) (lf 90170758299660) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 81373390815252) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1098971775352291370) (lf 1810641) (lf 1810641)) (lf 3416479)) (node (node (lf 98967590576260) (lf 141298250924068) (lf 98967590576260) (lf 98967590576260)) (node (lf 113263389532298) (lf 129751902503020) (lf 113263389532298) (lf 113263389532298)) (node (lf 139104664330421) (lf 129750291824748) (lf 139104664330421) (lf 139104664330421)) (lf 8043591149838238384156)) (node (node (lf 16174686383) (lf 81373391028244) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 9003074038853966594068) (lf 64327135158341) (lf 64327135158341)) (lf 2105599) (lf 6862972516317008347180)))) (node (node (node (node (lf 92919001325701) (lf 9371765740242601426990) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140480991253) (lf 801725405194502170) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 7453286331179692605466) (lf 134704470204565) (lf 134704470204565)) (lf 3490065)) (node (node (lf 86321931657363) (lf 8855419053356566134862) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393259) (lf 909811792090447884) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 1062939679932645412) (lf 8389369941) (lf 8389369941)) (lf 3391821)) (node (node (lf 8043618172539877081226) (lf 97867340562482) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 90169483903012) (lf 1548465) (lf 1548465)) (node (lf 909387) (lf 945853785665323058) (lf 909387) (lf 909387)) (lf 8043618164838932889616)) (node (node (lf 102815948431499) (lf 1157540564901183538) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465227) (lf 738671709728833556) (lf 5436465227) (lf 5436465227)) (lf 136905641107641) (lf 9298122869240100470812))) (node (node (node (lf 13624369291) (lf 9371873829932193398836) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025317) (lf 882798994580340778) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 8707809043382299934746) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 9372026973210245202010) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227823600260169882) (lf 93466407550988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604059) (lf 7453367404769078444074) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 1288081172622204954) (lf 1157540562887917588) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 112713432342661) (lf 1062947378124652594) (lf 112713432342661) (lf 112713432342661)) (node (lf 138554573168844) (lf 1098986069003452484) (lf 138554573168844) (lf 138554573168844)) (lf 8043618169236979400728)) (node (node (lf 130304812884139) (lf 1157562556342026308) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436416017) (lf 7231925398996240449556) (lf 5436416017) (lf 5436416017)) (lf 1144052860663316666) (lf 7527109338470707314718))) (node (node (node (lf 783713206245908618) (lf 8043699252721969889338) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515703) (lf 1125997772505301042) (lf 1515703) (lf 1515703)) (node (lf 16711884953) (lf 765702103586127908) (lf 16711884953) (lf 16711884953)) (lf 3162419)) (node (node (lf 10330573028833030774804) (lf 97867340513330) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091061) (lf 1126029657402867724) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 945849387618811946) (lf 778329) (lf 778329)) (lf 3252619)) (node (node (lf 1351717) (lf 1157540563290570778) (lf 1351717) (lf 1351717)) (node (lf 972891882211803272) (lf 1098989369283215434) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1153054011597390000) (lf 1098989367672602698) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 9297870667660967264284)) (node (node (lf 1450033) (lf 137449758998632) (lf 1450033) (lf 1450033)) (node (lf 120410953392339) (lf 909808496508747796) (lf 120410953392339) (lf 120410953392339)) (lf 9445872513899808129212) (lf 9372080983420424912926))) (node (node (node (lf 12013707411) (lf 8855401035659521736776) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 129751499784300) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356763) (lf 9224254832549881741348) (lf 138003676356763) (lf 138003676356763)) (lf 3506497)) (node (node (lf 1270064576834289691) (lf 107762944606220) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292335) (lf 765696608578125850) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 9224471008630530801706) (lf 2105561) (lf 2105561)) (lf 3539325)) (node (node (lf 12215238824) (lf 1157562554194542628) (lf 12215238824) (lf 12215238824)) (node (lf 59928551710789) (lf 137448483930222) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554908508340) (lf 137447141720174) (lf 138554908508340) (lf 138554908508340)) (lf 7527109337371195686940)) (node (node (lf 11879653521) (lf 107761670094916) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 81371780202516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3187075) (lf 7600896322462261133356))))) (node (node (node (node (node (lf 1204363) (lf 7600977387255553949740) (lf 1204363) (lf 1204363)) (node (lf 168228903354419) (lf 134149949161588) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311307530389) (lf 7748371185964799000602) (lf 119311307530389) (lf 119311307530389)) (lf 3482023)) (node (node (lf 12013756563) (lf 9372062992111659581512) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 137448081277038) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 909817292601770020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260741)) (node (node (lf 120407060603019) (lf 141303082745868) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325151) (lf 84671925698586) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 882803391418892338) (lf 66528037642313) (lf 66528037642313)) (lf 5829873768000938803216)) (node (node (lf 11342749833) (lf 1157540564364312618) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 7748326146669990330388) (lf 114912724082885) (lf 114912724082885)) (lf 69826975031351) (lf 9150422815860589019164))) (node (node (node (lf 110512261177481) (lf 9298086850338686091310) (lf 110512261177481) (lf 110512261177481)) (node (lf 93091568025198314593222676) (lf 801730902752641060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 9224173762259030786074) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293461)) (node (node (lf 117108525703317) (lf 9372062995410194464846) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610987) (lf 1062939679260966924) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853197) (lf 1098968476951674916) (lf 14832853197) (lf 14832853197)) (lf 3227987)) (node (node (lf 85837127663781805736280084) (lf 17248141416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 945849389766295594) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 1098976173398753330) (lf 1941613) (lf 1941613)) (lf 9372026932528314974224)) (node (node (lf 102266259726474) (lf 1157559256599134258) (lf 102266259726474) (lf 102266259726474)) (node (lf 122609439694991) (lf 9224110708565712601108) (lf 122609439694991) (lf 122609439694991)) (lf 8523849851) (lf 9371927859933582409756))) (node (node (node (lf 42334217805837) (lf 9371783759039157452854) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 93467616067626) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973286937) (lf 1125984577426096154) (lf 5973286937) (lf 5973286937)) (lf 3195173)) (node (node (lf 12282224793) (lf 9372081032898448162936) (lf 12282224793) (lf 12282224793)) (node (lf 4094074925) (lf 97864454127628) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 882798993372381226) (lf 14967070935) (lf 14967070935)) (lf 3408241)) (node (node (lf 12819095695) (lf 1157559254585868308) (lf 12819095695) (lf 12819095695)) (node (lf 112163609419908) (lf 909834886398427204) (lf 112163609419908) (lf 112163609419908)) (node (lf 8523751535) (lf 945866979804856394) (lf 8523751535) (lf 8523751535)) (lf 9372026936926361485336)) (node (node (lf 1062952877965025450) (lf 1157559258209747018) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027448465) (lf 801722104914788372) (lf 14027448465) (lf 14027448465)) (lf 68727329366109) (lf 9150422816960100646942))) (node (node (node (lf 1187857) (lf 9150566947541339553850) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 111059802062922) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 7231925407792333471780) (lf 50033349713947) (lf 50033349713947)) (lf 3326259)) (node (node (lf 14563877013) (lf 141303082975340) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 765693310043242516) (lf 8523341883) (lf 8523341883)) (node (lf 106390194915959185433296928) (lf 93465871188010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3449251)) (node (node (lf 99517413531813) (lf 1157559254988521498) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107537483) (lf 115458251276370) (lf 6107537483) (lf 6107537483)) (node (lf 68727329169461) (lf 1126015363751723090) (lf 68727329169461) (lf 68727329169461)) (lf 7379472334386467536924)) (node (node (lf 7583703085) (lf 137449758998638) (lf 7583703085) (lf 7583703085)) (node (lf 119860996235410) (lf 9224317874148572020756) (lf 119860996235410) (lf 119860996235410)) (lf 1153061709118423230) (lf 7896161319033439420456)))) (node (node (node (node (lf 13221568645) (lf 7896161321232462676012) (lf 13221568645) (lf 13221568645)) (node (lf 102816485367955) (lf 801722106659618836) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470319253) (lf 7231889373497756303386) (lf 134704470319253) (lf 134704470319253)) (lf 3195149)) (node (node (lf 29139004497941) (lf 9371900864724097204300) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949019) (lf 97866064740364) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224362949183415074970) (lf 945846089083928612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211591)) (node (node (lf 120409073901723) (lf 141304022384652) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 882795696448110628) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098120) (lf 8707773027779420438578) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 8043483056850111528976)) (node (node (lf 101716168319113) (lf 141298653577258) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629963) (lf 9002704743684521541652) (lf 130306960629963) (lf 130306960629963)) (lf 2039929) (lf 8043699236229295472668))) (node (node (node (lf 900812294115631236) (lf 9371909855430677545006) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103915996995749) (lf 90169081135140) (lf 103915996995749) (lf 103915996995749)) (node (lf 6376054867) (lf 7748542322750639390746) (lf 6376054867) (lf 6376054867)) (lf 3424537)) (node (node (lf 117108525670533) (lf 9372026969911710318676) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260109979) (lf 801734195516096524) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353237) (lf 7748434245155675324458) (lf 16980353237) (lf 16980353237)) (lf 3391829)) (node (node (lf 846764701413228692) (lf 141303619895412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445588753034933305504) (lf 1098971777097170986) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 1125997771565678642) (lf 68727060930605) (lf 68727060930605)) (lf 6862891440528599253016)) (node (node (lf 59926403964941) (lf 1157540566109143108) (lf 59926403964941) (lf 59926403964941)) (node (lf 122059751022734) (lf 7748398204264028389396) (lf 122059751022734) (lf 122059751022734)) (lf 68727731871803) (lf 8043537107742221467678))) (node (node (node (lf 96216999387275) (lf 9371900852629469298742) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 882803392626851890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885015) (lf 84670315085850) (lf 16711885015) (lf 16711885015)) (lf 3326245)) (node (node (lf 14429905055) (lf 10805641228) (lf 14429905055) (lf 14429905055)) (node (lf 8389107741) (lf 111058056986636) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 8707773023381373927466) (lf 14967038159) (lf 14967038159)) (lf 3506545)) (node (node (lf 270365) (lf 738678859909857306) (lf 270365) (lf 270365)) (node (lf 179226167328840) (lf 1098986070748332100) (lf 179226167328840) (lf 179226167328840)) (node (lf 69826438094895) (lf 111058057232458) (lf 69826438094895) (lf 69826438094895)) (lf 6862900449926877265948)) (node (node (lf 97318524510351) (lf 1157554860700041298) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399313) (lf 882786898207604756) (lf 14027399313) (lf 14027399313)) (lf 114852675792886373586534460) (lf 8043735266125826129950))) (node (node (node (lf 10035389090458612408332) (lf 9372062984415078187066) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639529) (lf 111059802177610) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 801730901544681508) (lf 138003542139091) (lf 138003542139091)) (lf 3522871)) (node (node (lf 1269787) (lf 17248141324) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 945837295138390036) (lf 4228243487) (lf 4228243487)) (node (lf 2105567) (lf 9003074050948594499626) (lf 2105567) (lf 2105567)) (lf 3187075)) (node (node (lf 98967590600869) (lf 1157518573728776228) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410282221707) (lf 9530359912) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104933028053) (lf 7919747176) (lf 139104933028053) (lf 139104933028053)) (lf 9371720694350722990108)) (node (node (lf 11879702701) (lf 90169080578060) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610195) (lf 81371780153364) (lf 64327403610195) (lf 64327403610195)) (lf 1056893) (lf 9372026945722454507560)))) (node (node (node (node (lf 882795696851320965) (lf 9372080991117006307372) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 102266662445202) (lf 1098959682066612244) (lf 102266662445202) (lf 102266662445202)) (node (lf 134705007206597) (lf 8707628899397204787226) (lf 134705007206597) (lf 134705007206597)) (lf 3408145)) (node (node (lf 1243022086335823893) (lf 8855401038958056620110) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 103916399648923) (lf 9530359820) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 90167873175588) (lf 6241869901) (lf 6241869901)) (lf 3490121)) (node (node (lf 8043618172539944263826) (lf 141297580097562) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564833) (lf 1062939681543258148) (lf 1564833) (lf 1564833)) (node (lf 893003) (lf 9224281861844227407922) (lf 893003) (lf 893003)) (lf 7379472327789397770256)) (node (node (lf 1342104577880981547) (lf 882803394304573490) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062970472298815690) (lf 7231862348601457147924) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 113643749955258445950812216) (lf 8043735265026314502172))) (node (node (node (lf 11476787339) (lf 9371765743541136310324) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 90169081249828) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038163) (lf 9002920919765170602010) (lf 14967038163) (lf 14967038163)) (lf 3244315)) (node (node (lf 7822122132367603810436) (lf 9372026971011221946454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029082) (lf 93465468026892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 9002812842170206535722) (lf 16980353181) (lf 16980353181)) (lf 3408225)) (node (node (lf 990895282853224596) (lf 725164212334313492) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 178126521434181) (lf 909824990793777202) (lf 178126521434181) (lf 178126521434181)) (node (lf 139104396091565) (lf 945863681269973060) (lf 139104396091565) (lf 139104396091565)) (lf 8043492068447412797464)) (node (node (lf 130304007577771) (lf 1157559257807093828) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965261) (lf 9002776801278559600660) (lf 7583965261) (lf 7583965261)) (lf 140204578660539) (lf 8043591150937750011934))) (node (node (node (lf 113810124955787) (lf 9372026953419035902006) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396180759832100919) (lf 97865662578738) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14564368537) (lf 7231889378995314442276) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 117659959279768) (lf 88520619261972) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091067) (lf 7382827020) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 9224281857446180896810) (lf 14966972575) (lf 14966972575)) (lf 3342709)) (node (node (lf 1319069) (lf 1157532866709061658) (lf 1319069) (lf 1319069)) (node (lf 114912455598217) (lf 111060204716106) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753663525072) (lf 1098989367538335818) (lf 140753663525072) (lf 140753663525072)) (lf 8043492070646436053020)) (node (node (lf 105015105904783) (lf 141303082745960) (lf 105015105904783) (lf 105015105904783)) (node (lf 185823237144659) (lf 8707773011286746021908) (lf 185823237144659) (lf 185823237144659)) (lf 139104664527037) (lf 9371927861033094037534))) (node (node (node (lf 936845490254913672) (lf 9371864833728054919240) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639129) (lf 129751499767912) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 882795694300626980) (lf 138003676356819) (lf 138003676356819)) (lf 3408193)) (node (node (lf 50031738740763) (lf 141298250317836) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 1098959682469265428) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 93466408108074) (lf 2105565) (lf 2105565)) (lf 3441021)) (node (node (lf 1433769) (lf 1157559255659610148) (lf 1433769) (lf 1433769)) (node (lf 119860459298954) (lf 1126029658745159788) (lf 119860459298954) (lf 119860459298954)) (node (lf 138555110105300) (lf 1126029657402884204) (lf 138555110105300) (lf 138555110105300)) (lf 9150395794262824747036)) (node (node (lf 11879686313) (lf 90169484050468) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 1062930883839623188) (lf 46734814781461) (lf 46734814781461)) (lf 2105597) (lf 8855220876281263800364)))) (node (node (node (node (lf 110511187370117) (lf 7600959373956556062766) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 882790198487318554) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 7748434236359582302234) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522833)) (node (node (lf 99516071190675) (lf 9298140911126400680014) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001394393243) (lf 84669777526796) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820701) (lf 9224434976534976888868) (lf 6241820701) (lf 6241820701)) (lf 3457357)) (node (node (lf 1286173) (lf 141299190710322) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1125990076326559780) (lf 1548449) (lf 1548449)) (node (lf 909355) (lf 9002956961756329164850) (lf 909355) (lf 909355)) (lf 7527172381168909221904)) (node (node (lf 102816082649227) (lf 97867340251186) (lf 102816082649227) (lf 102816082649227)) (node (lf 6375989323) (lf 8707601874500905631764) (lf 6375989323) (lf 6375989323)) (lf 140754200461528) (lf 9371909845535072895004))) (node (node (node (lf 13624500363) (lf 9150548929844295155764) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025301) (lf 909820592344612906) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901719) (lf 945840591525789722) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 9372063002007264231514) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124085) (lf 1125993373518610444) (lf 4094124085) (lf 4094124085)) (node (lf 6376087583) (lf 7748515309948968140842) (lf 6376087583) (lf 6376087583)) (lf 3539297)) (node (node (lf 10551960982613844549658) (lf 88520618999828) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111478853765) (lf 97866065231922) (lf 117111478853765) (lf 117111478853765)) (node (lf 138554573168812) (lf 107760059269188) (lf 138554573168812) (lf 138554573168812)) (lf 7896107267041817853976)) (node (node (lf 130304007577765) (lf 1157540566511796298) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 7453286327881157722132) (lf 7583965201) (lf 7583965201)) (lf 138555311210682) (lf 7600896314765679738910))) (node (node (node (lf 927828394321764490) (lf 8043708259921224646714) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819292339) (lf 909834885995774020) (lf 12819292339) (lf 12819292339)) (node (lf 1794139) (lf 8707628904894762926116) (lf 1794139) (lf 1794139)) (lf 3195187)) (node (node (lf 1261056277933719577) (lf 107762945163332) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12684992669) (lf 134148204118028) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 9002956957358282653738) (lf 778321) (lf 778321)) (lf 3309943)) (node (node (lf 1315079681447624741) (lf 141297579786266) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118761216090248) (lf 111060204830794) (lf 118761216090248) (lf 118761216090248)) (node (lf 2007157) (lf 115456103743570) (lf 2007157) (lf 2007157)) (lf 9371657643955939688476)) (node (node (lf 3288719377) (lf 1157559260491448428) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 9224281845351552991252) (lf 118211795902611) (lf 118211795902611)) (lf 9445872510601273245884) (lf 7895990182247599030312))) (node (node (node (lf 14161191059) (lf 9298122893429356281928) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 129751499849836) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 7748542328248197529636) (lf 138003407855819) (lf 138003407855819)) (lf 3522881)) (node (node (lf 87421711769739) (lf 141300398063628) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819292319) (lf 882790198889971738) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 1125993373519233066) (lf 1777825) (lf 1777825)) (lf 3359103)) (node (node (lf 1384489) (lf 801734202965245994) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 6051225691885624573972) (lf 42336231399437) (lf 42336231399437)) (lf 1135043461982617780) (lf 7822257242551085383708)) (node (node (lf 16174686377) (lf 111060204978250) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 1125981278891261972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 9799024772) (lf 8855355984270085161004) (lf 9799024772) (lf 9799024772)) (node (lf 168229171789875) (lf 137448484044922) (lf 168229171789875) (lf 168229171789875)) (node (lf 121510330785989) (lf 738675008263716890) (lf 121510330785989) (lf 121510330785989)) (lf 3514795)) (node (node (lf 14161240211) (lf 9372081006510169096264) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487963) (lf 134149546360948) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191345281055680184474) (lf 9224281854147646013476) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293509)) (node (node (lf 120409073885339) (lf 17247879180) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 1125984578768420890) (lf 516153) (lf 516153)) (node (lf 66528037642281) (lf 9224254840246463135794) (lf 66528037642281) (lf 66528037642281)) (lf 6862891436130552741904)) (node (node (lf 11879653513) (lf 93469293740074) (lf 11879653513) (lf 11879653513)) (node (lf 130306155323595) (lf 693635713455046676) (lf 130306155323595) (lf 130306155323595)) (lf 1684415537923154006) (lf 9297996768450533867548))) (node (node (node (lf 110512261243017) (lf 7896161322331974303790) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740197) (lf 882795696045457444) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 7453367395972985421850) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326229)) (node (node (lf 99516071190661) (lf 9372081009808703979598) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001528610971) (lf 90167335747596) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353243) (lf 1125990074984349732) (lf 16980353243) (lf 16980353243)) (lf 3277139)) (node (node (lf 85837127663781805736280076) (lf 141303083024492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 93468018671658) (lf 1450145) (lf 1450145)) (node (lf 8389533805) (lf 1062947375977168946) (lf 8389533805) (lf 8389533805)) (lf 9372062961325334003728)) (node (node (lf 1417261) (lf 141299190513714) (lf 1417261) (lf 1417261)) (node (lf 122059751022794) (lf 6567806583544469602324) (lf 122059751022794) (lf 122059751022794)) (lf 69827377979483) (lf 9372026939125384740892))) (node (node (node (lf 1206988891270283277) (lf 9371846809433940754486) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 9002857885867424759972) (lf 1098971776694517802) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901657) (lf 1062934181837635610) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 14429708441) (lf 10805583884) (lf 14429708441) (lf 14429708441)) (node (lf 8389107765) (lf 107759522054156) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 9224254835848416624682) (lf 14967070927) (lf 14967070927)) (lf 3441009)) (node (node (lf 14966579343) (lf 88520619114516) (lf 14966579343) (lf 14966579343)) (node (lf 116561655931012) (lf 945863683417456708) (lf 116561655931012) (lf 116561655931012)) (node (lf 69826572574799) (lf 9002956974950468698186) (lf 69826572574799) (lf 69826572574799)) (lf 9372062965723380514840)) (node (node (lf 1062952877965025444) (lf 111061479899210) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027432137) (lf 9002812830075578630164) (lf 14027432137) (lf 14027432137)) (lf 114852675792889672658419804) (lf 9297996769550045495326))) (node (node (node (lf 1225023081257508876) (lf 9298140900131284402234) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 3825639449) (lf 1062960571861532746) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 7453286336677250744356) (lf 67626072694811) (lf 67626072694811)) (lf 3391797)) (node (node (lf 12416393353) (lf 141303619846260) (lf 12416393353) (lf 12416393353)) (node (lf 4228309039) (lf 801722107062272020) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 93466408058922) (lf 1827037) (lf 1827037)) (lf 3473785)) (node (node (lf 95119098552453) (lf 141297579900954) (lf 95119098552453) (lf 95119098552453)) (node (lf 1486237360290627659) (lf 1098993767329726546) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1675407239156768820) (lf 9224471030620763357266) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7895981168451274506268)) (node (node (lf 3288670225) (lf 141304022384750) (lf 3288670225) (lf 3288670225)) (node (lf 119861130453138) (lf 1062930883168501780) (lf 119861130453138) (lf 119861130453138)) (lf 140754602934462) (lf 8855401018067335692328)))) (node (node (node (node (lf 11074183301) (lf 9298122878036193493036) (lf 11074183301) (lf 11074183301)) (node (lf 837769598330101906) (lf 909808497716707348) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134704738771141) (lf 7453250302382673575962) (lf 134704738771141) (lf 134704738771141)) (lf 3244301)) (node (node (lf 46731190542357) (lf 9372026965513663807564) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 107761669537804) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956382669815962) (lf 9002956954059747770404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375433)) (node (node (lf 120409073868947) (lf 88520619311124) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564861) (lf 909817294212382756) (lf 1564861) (lf 1564861)) (node (lf 1621361843598065704) (lf 909824988646293554) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 9371648630159615164432)) (node (node (lf 828759099802157192) (lf 1157559256062263338) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 130306155323589) (lf 693635714394570772) (lf 130306155323589) (lf 130306155323589)) (lf 66528440393833) (lf 9371864809538799108124))) (node (node (node (lf 900812294652502148) (lf 9298239972726016966702) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915996995733) (lf 1062939681140604964) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317907539) (lf 909811794104107034) (lf 65427317907539) (lf 65427317907539)) (lf 3473689)) (node (node (lf 117110136348821) (lf 9372081013107238862932) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001260044443) (lf 882798990016725004) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832803997) (lf 801734199140040746) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 990879889489084564) (lf 17248141430) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 93468018786346) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 1098976173533069362) (lf 62129722466349) (lf 62129722466349)) (lf 7895909108658213191704)) (node (node (lf 59926403915789) (lf 141300398358596) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 765693307493105684) (lf 7583965263) (lf 7583965263)) (lf 69827243499579) (lf 6862963501421172195358))) (node (node (node (lf 96217938927759) (lf 8855401025763917086774) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 909824990391124018) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 1125984577426145306) (lf 14564384921) (lf 14564384921)) (lf 3424553)) (node (node (lf 100066162573458) (lf 17248092172) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685107381) (lf 111058593857548) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 909820590599782442) (lf 17114587351) (lf 17114587351)) (lf 3178869)) (node (node (lf 270361) (lf 765700457674129434) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 107761669947460) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 1062960570116702282) (lf 62129856946281) (lf 62129856946281)) (lf 7379409283991684235292)) (node (node (lf 11879702671) (lf 141301337931858) (lf 11879702671) (lf 11879702671)) (node (lf 16174948497) (lf 9224254823753788719124) (lf 16174948497) (lf 16174948497)) (lf 139105067245805) (lf 8855419026968287068190))) (node (node (node (lf 114908697059465) (lf 9372080998813587701818) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 1126010966644834378) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 7453367401470543560740) (lf 138003542139083) (lf 138003542139083)) (lf 3359035)) (node (node (lf 32437673631771) (lf 141297176444940) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 81373390766100) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 1062942978467528746) (lf 1826977) (lf 1826977)) (lf 3219847)) (node (node (lf 94569275629700) (lf 141298250874916) (lf 94569275629700) (lf 94569275629700)) (node (lf 120410416439435) (lf 137448483930216) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104933028021) (lf 137447141654632) (lf 139104933028021) (lf 139104933028021)) (lf 7895990175650529263644)) (node (node (lf 11879702697) (lf 93467615510540) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 1125981278891212820) (lf 51132995625029) (lf 51132995625029)) (lf 1056889) (lf 9372062974519473537064)))) (node (node (node (node (lf 84122371432581) (lf 7896026214343152943150) (lf 84122371432581) (lf 84122371432581)) (node (lf 102266796662930) (lf 81372988227604) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330671253) (lf 765696606430642202) (lf 121510330671253) (lf 121510330671253)) (lf 3440913)) (node (node (lf 1243039680132481045) (lf 9150548944137946316878) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001394393267) (lf 9530425356) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 1125990074984235044) (lf 8389369947) (lf 8389369947)) (lf 3539273)) (node (node (lf 8043618172539944263818) (lf 90170759168036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105535) (lf 90169483837476) (lf 2105535) (lf 2105535)) (node (lf 892971) (lf 945853785262669874) (lf 892971) (lf 892971)) (lf 9371720687753653223440)) (node (node (lf 102816082665643) (lf 909824992068845618) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472298815684) (lf 7453223277486374420500) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 113643749955258445145505848) (lf 9150539909450900865052))) (node (node (node (lf 13624270987) (lf 7822320306140008218676) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 1125990075923906596) (lf 134702322573461) (lf 134702322573461)) (node (lf 122060287959250) (lf 909811795043631130) (lf 122060287959250) (lf 122060287959250)) (lf 3293467)) (node (node (lf 7822230220957885309074) (lf 9372062999808240975958) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150619963546) (lf 1062942977795899404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087639) (lf 801734200079564842) (lf 6376087639) (lf 6376087639)) (lf 3440993)) (node (node (lf 1302559) (lf 801729254290505748) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 945853787812806706) (lf 178126521466949) (lf 178126521466949)) (node (lf 132507057627309) (lf 9224317900536851087428) (lf 132507057627309) (lf 132507057627309)) (lf 7895981166252251250712)) (node (node (lf 103915460059301) (lf 141300398473284) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448785) (lf 765693308432629780) (lf 5436448785) (lf 5436448785)) (lf 139654890217690) (lf 9371765731446508404766))) (node (node (node (lf 113811198697611) (lf 9372062982216054931510) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639155) (lf 1098976174741028914) (lf 12416639155) (lf 12416639155)) (node (lf 16711885001) (lf 7453250307880231714852) (lf 16711885001) (lf 16711885001)) (lf 3391789)) (node (node (lf 117659959279762) (lf 141297177395220) (lf 117659959279762) (lf 117659959279762)) (node (lf 12685058221) (lf 129749754937356) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 945849387216158762) (lf 17114587295) (lf 17114587295)) (lf 3162487)) (node (node (lf 1319065) (lf 909815645750247450) (lf 1319065) (lf 1319065)) (node (lf 119310502109321) (lf 1062960572264185930) (lf 119310502109321) (lf 119310502109321)) (node (lf 140753663525040) (lf 111058594152522) (lf 140753663525040) (lf 140753663525040)) (lf 8855148809891132719132)) (node (node (lf 12819226767) (lf 141303619682408) (lf 12819226767) (lf 12819226767)) (node (lf 185823505580115) (lf 909808495971876884) (lf 185823505580115) (lf 185823505580115)) (lf 9445872513900345131196) (lf 9372026940224896368670))) (node (node (node (lf 1220755) (lf 8855365006862502707272) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 9127706728) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 9002893903664964468772) (lf 138003676356811) (lf 138003676356811)) (lf 3440961)) (node (node (lf 10404369013426501156891) (lf 141298653020172) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 81373390880788) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 1125993373519167530) (lf 1810593) (lf 1810593)) (lf 3473789)) (node (node (lf 1499305) (lf 141298250989604) (lf 1499305) (lf 1499305)) (node (lf 119860593516682) (lf 134149948997742) (lf 119860593516682) (lf 119860593516682)) (node (lf 138555110105268) (lf 134148338385006) (lf 138555110105268) (lf 138555110105268)) (lf 9371765730346996776988)) (node (node (lf 11879686289) (lf 93468018933802) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 9224434967738883866644) (lf 64327135158293) (lf 64327135158293)) (lf 2105593) (lf 9297942734051098345516)))) (node (node (node (node (lf 110512261111941) (lf 9150485876150976970798) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987412501) (lf 909811796251590682) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 801725403047018522) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178773)) (node (node (lf 117110136283283) (lf 9371927887421373104206) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 909817289648668684) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 1098968476817408036) (lf 8389369933) (lf 8389369933)) (lf 3490125)) (node (node (lf 15944730714125) (lf 111061480095818) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 801734201690177578) (lf 2105533) (lf 2105533)) (node (lf 1007691) (lf 945853786202193970) (lf 1007691) (lf 1007691)) (lf 9371846788543219826704)) (node (node (lf 102266259734699) (lf 141299190399026) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 738671710131486740) (lf 7449731147) (lf 7449731147)) (lf 1153058410180837560) (lf 8855419025868775440412))) (node (node (node (lf 24740957921293) (lf 9372026952319524274228) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 945849389363642410) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 9224317877447106904090) (lf 8120901717) (lf 8120901717)) (lf 3359007)) (node (node (lf 10671562899) (lf 9372081016405773746266) (lf 10671562899) (lf 10671562899)) (node (lf 4094124077) (lf 909824986230177804) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 8707746001783609655338) (lf 6376054815) (lf 6376054815)) (lf 3178857)) (node (node (lf 1288081174635479071) (lf 141297177133076) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 117111747289221) (lf 1098976175143682098) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957301805228) (lf 1126007667170328644) (lf 131957301805228) (lf 131957301805228)) (lf 9371864807339775852568)) (node (node (lf 130304812884133) (lf 111061479784522) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448525) (lf 7748434233061047418900) (lf 14027448525) (lf 14027448525)) (lf 139654822838458) (lf 7822257243650597011486))) (node (node (node (lf 927837190414786698) (lf 9298086856935755857978) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499315) (lf 107761267228740) (lf 1499315) (lf 1499315)) (node (lf 67626341195859) (lf 765702103988781092) (lf 67626341195859) (lf 67626341195859)) (lf 3227955)) (node (node (lf 10330573028833030774804) (lf 141300398620740) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 7919747084) (lf 16980091053) (lf 16980091053)) (node (lf 761937) (lf 945849388155682858) (lf 761937) (lf 761937)) (lf 3342711)) (node (node (lf 160531650773029) (lf 1062938033081122842) (lf 160531650773029) (lf 160531650773029)) (node (lf 972891882211803272) (lf 1126010967047487562) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727597867093) (lf 1062964968163213394) (lf 68727597867093) (lf 68727597867093)) (lf 7895963154052764991516)) (node (node (lf 7583703087) (lf 141303082827884) (lf 7583703087) (lf 7583703087)) (node (lf 120410819158163) (lf 8707809040083765051412) (lf 120410819158163) (lf 120410819158163)) (lf 2089087) (lf 9371765736944066543656))) (node (node (node (lf 1269907) (lf 9371909869724328706120) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 1126029658342506604) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 909817291662245924) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 102815008792731) (lf 141300800765964) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 909811796654243866) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 7453367409167124955186) (lf 2105553) (lf 2105553)) (lf 3383707)) (node (node (lf 10920940896786848227364) (lf 1157522972178006058) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59928551710733) (lf 6272586620770541846548) (lf 59928551710733) (lf 59928551710733)) (lf 69827109511255) (lf 7896044218846057807900)) (node (node (lf 16174686353) (lf 115458251489362) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 1098959680858652692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3350935) (lf 9297996777246626889772))))))
set_option maxRecDepth 524288 in
private def p24280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c423871900461ce2710c5e90bea17cc42c85f710ae083c1e8815d0fbe09b46be881b0bf221540f4852509c313842a986c70c06193c0bf4e1f8be617e442a81e90bee215c136820f0dce1814328817e9afb157c21f849b0b320ff46f886e0903717e42fa853b06f214f40d3820f0be617dc42b8859109a24fc206840b13ae26bc2b0833703bf1a246e1816282bb17e42fa853b06f214f40d3820f0bee05f40ef85750aee0fa4204821902ca0572326c64b06771ac434341df8be617dc42b833b108e110c2fc8855077217d429e820f10b20c9418f8d7d106a37940b28089049e085c04589d70abe213405481df0e7105764b789af02ba17fe32685ff066d077e2fa85f30bee215c137814f0bf214f40b2820f0a4a21542f480df0c5a180c363855303be206c70d4d7d8be617dc42b85f5041e21642b089d6867717cc2fc85f50a7a14ec6be820f0bee215c42c832513ae158441a8de501120cec10b4d7d8bee17d427f84fb1af9083e2f985f710ae17e442a85f509fe13ec2828847041e385629d8d7d8aea088e19c8358841f17cc2fc88550bee215c282884709fe13ec1ae82230be617dc42b85f50bf2215428387df064a14f46f281850be617dc42b85f510b220d42b0820f1c29088e11185f30bf221542fb88570a0a211c28387df0112085c109833b8bf217d419483250a7a05940c7801f000e066c4bd42238be617e442a85f710ae141442385070fbe14942fa88590bd20ca41928e1f1c42080429e853b1afa0cec19c884d0abe126c70c818f02b6059441a82c704d2088c2e686691c4b1b9437a4e198bea17cc42c85f710ae21342af85f910aa141442385070fbe009c1078e1912f602e43db4d7d8be617e442a85f710ae14146be88468c6718243194e219c3e17cc2fc88550bee215c28288470a0e1f7c29285f510b217a427a832b064a0c7c29e853b1bca20d42b082c71c420cbc19c884d087e126c2e686f50c061abc1ff808b0126388e09a87769c4317cc2fb88570bea216441a856113a217e442a8505108e141c3ef84ff09f613d420e89b506be21341fa801f004e251405e89a50171387e2f985f910aa17dc42b8505108e13fc27d83590bf217d429d85f310aa17dc42b8505108e0ce42ba4e1d9292163c49f4e1b8bea17e4194831f038214f26cac98b120a06a44b847b78be60c7c27a832b026a1ddc4848945023e25941078e151b2a001c019892c841f17cc27a832b064a0c7c70c87b70072001c4228945026a1ddc6ca8975049e083a3dbce19121217cc27a832b063e25940998777023e25143db8103006a001c422c00911cd1ede4b289090be613d418f832b02661ddc08f89451c3213fc19487b7019e03bc070884500ea24b438c8035007e016c0cb87f89c3324242f989a50eee01fc4b2811f00ee25124d2c4f506560c7c09a80790265206e0cb881a841f20d410d89a50552083a6cac5f309f60cac1928d9500162134075808f0e7138564c789090be60ca418f8e1512e9385e01c80069c2b07040d487f89c270ab404282169c2300cc08d4e0f8282044a706c003000213d4195831f07ca044c05681349c1700cc0034e098442058a703c5f90bea14ea702c5f309a6140a082c4a9020a04ca084c2f702120522701c1f51bed1dae70182c3057e1daa701c76305961e1a25bc5ef087a12dc2724103862e13b40a44101820604040034e018cce08926ffc1ed0389045e2288420822b045c00281149bf30f042638dfd1bf2140c1b488fd88a20d2247dc8fb11fa0cb22adc5f90ab537f625184a5069137ee33a830c9bf30f041d446fd8dfa0c326fbc165031d37d630486bc9be7180c37143d389260f4a32bc6f30cad0f4e25b83d288770554259813287a710ec1e984e507f61ad46f8c6f30d591ae630386b909c91a7e35d869e8cb3196436586f68dfb19cc37f86fc9bdf1bcc3334ded88ae16826f5c6a51bd31b6c31a4de7854623d612e821691e723d4479832c92f707d416b8165038125e64bc897b065937960b282d7048d378e16b81f50659378619c835e9bbf0bcc1584ddd8472376e0c181708cdf1bfc3374dd9855606926ebc6f30c711b2618686c90d9619e2453c6a90ad617f436948a18bf217d42f988a70a9222826eac4f509da022404284889ba713fc27a8007001a0e5a6e8c329063e004c0e34dcf81c202d26e3c5f90bee371a2ffc5ff0d113736005816e9b9700341a24dc9801a001a6e3c5090a1622ca346c68d0dde1a8a34cc6db0d31371634086ed0cb5370e2ff864c9b830de419b4dbf8bf217d46cf4dbd8bf6190c0b14dbb87e636e61eb8db7866e36d641786a09b6700440034da38bf217d46d14db1816236be04f80068c3f1bb430f4dad823e03e26d5c4311b3536a62b0855f1b4f081c6cc83d69b4b1ac435446a78d861a9a6d1c1b90a79368603b80069b3f0e2c29d4d9d86da001a6cdc3d90412366635486b10cc5365e00780ba9b2b13ec27a800f0026109a6c9c01302e1364608f80989b1f10242ba4d8d843a36146c5c1631b13196c6c3c6ed0c8520ce2fb85f5064a0c7c2bb88330489361610e8206906717dc2fa840d0ae9198636186608fef161441947f58bf217d43fb87f4905f1bb434047f78bf217d42978531105d1fd63fb852b0fe9360e04080069b03047c0254d7f8dde1a3232ac6db0ca935f627f84fb06b1) (q (ReplayFast.packedGroup 6 0x206e2f985f7112217e444785270a0a21d428387e30ff21c8470385f5112613d4195831f0ac2157c41c888d02ca2024349878f015e04d23fcc4ff06560ca401280748fbf180c3dbc61700d5149e70385f30bf2223c2fa88930a4e27523bbc64d02bd1ce631c86f30c5505ae194831f0e7205ac0e3473989fe0cac194831f000e1a5c0b2802d00e600d40e2469786520c7c0e346938a5a00fc482465391be0d4447144e38b320d4c37386cb0d25083e2fb85f50aed05762fc85f70bea17cc2f484fb09ea216442a885709c6211c1dc84430a0a21343bb87b70e72053c137815d0ff2079429685530d8e180c316869101be1a5c1a9415d8be617e442a85f710ae138c423850502ba17d442c8653041d1a5e197808b084d194e2f985f710ae17d442c881b0ac220d43db873904de17e442a84e3108e141422183b902ba13fc27a8329063e0e5c0e3832f02b605941a987df0d2e07a40bf86090ca5206e2f985f710ae1edc39c826f0eee17e442a84e3108e141422183b902ba17d442c85e909fe13d44ee85990a561b9c42486050d260d4c19783968f6f21342f985f910aa17dc42b84e3108e1414221815d0bea21642f48329063e214440d87b7011602a441a82c704d2166437081c70c02056c70047b78eee206c42684fb09ea108404187b6903721443bb884d02ba17cc2fb88570bea216427d84f506520c9418f8561106a02a4213881b049237440448d83042e066c0e248518be617e442a85f710ae138c423850502ba17d442c87f90a5a27523bbc5f30bf221542fb885709c6211c282815d0bea216427f84f513aa14ac42483970aba213420d85f30bf221542fb885709c6211c282893f0bea21640ae89d50a56212429687f909fe13ec27a832b06520c9418f81c7038a240c1ca8135007a1ddc08f895d10a21ce4075807f1ba521460ad85f30bf221542fb885709c6211c28284430bd209bc0468599106a1b9c0b286050fbe19440f4817e909b17cc2fb885709c617d442c884d0abe21441a38003002238643db48518bea17cc42c884d0bf22154271884702ba13fc27a88510a560cc44d84e2780fe001a70cc5f70bea15d238cc4ff09f60d72271c15d0be617dc42b85f910aa17d442c84ff09f60ca419284e30a0e1f7c38c88e506be063c296852b0ff221240b28339106a15f42b088e68e3317cc2fc88550bee215c27185070fbe009400f87191c3221242f985f910aa17d442c852b02ba13d41958329063e241402080430eee1fe44d281331c2e071270cc5f30bf221542fb885709c6141c3ef80250e32007c0ae84ff09ea0cac18f8397072a0ce47138e190ff200fc3bb89a51c5704cc714c03b000d38662f985f910aa17dc42b85070fbe05742fa8329063e071c70c81650af9389e2fa85f310b217dc42b884d0abe05742fc885506520c7c48289090a5a15f471187f8937b01b430b88338c0618b406e44e382ba17cc2fc88550bea216427f84f5137a14ac4248e271066138c1cb4e278be617e442a85f510b214b43fc815d0bee215c194831f04da09a43ef88351c4705940e348338be617dc42b884d0bea21642af88331c3715d447348338be617dc42b884d087e17d442c855f0bd2166437386050ca217e442a89bd0a5a1fe40ae8329063e20cc0e3815b13ae05fc2be81650fbd26f60ae89d490a720bc3454851872e2122419c1e903d61f7c012871889c705742f985f910aa17d442c8339041f212429589d482bb17cc2fb88570bf217d427d84f50a760574107843f0886111c42688470e720ce420e841f015215da107c15d0bf217d429d85250be617dc42b88590bd213ec27a84ed1066022c107855d0abe15844268835083a02a4057838b0e721ddc0a784a1059a138c30086390de204942e580ed090e214c23384691379138e2f985f710ae09bc0a7862b01b5083e10785250be617dc42b85f910aa17d442c85e909fe0cac19488510eee128416684e30b9a0c2c136826f0de21f7c39c86010d8a154c1dc83bd108e1c64013807490a320cc045820f0a4a17cc2fb88570bd221442cc86e10dd2180430386f10c62386c39c8e21829e037a70fc1eb077a154a70dc5f50be621642f480a50146213441a849b1afb0b1c2e6485184de09a439c80a3106920ce0ae85f309ea0cac18f881b1c46083c29285f30bee215c2fc88550bea21642f484fb06560c9425082cd0b9a138c378830b04da09bc30087df0e721b140758553004e0ee4423481b8be617dc42b85f510b213ec27a855d0abe108442644e3859a12842cc85cd0dc2138637986f082bb17e42fa820f0a4a17cc2fb885710aa21642f484f506560c7c0ae87df04da07a4271808b103613842cc86e10dc6180430186f10d8e154c26f85cd059a388a270c4e102b6138c04585f90bea14ec29e85f30bee215c27d84f506560c9421e843f0886111c428884d108e1ce41ee833901d6109c00e80071066085c0cd8e1a89c3206c2f985f910aa05743ef81e90bee215c136820f0a4a17a470f84e10b31206e271808b0bf217d429d820f0be617dc42b885909f613d4192831f0aba157c2b0884d106a109c127838b1b46262429189c089c717cc2fb885702ba1f7c13683d10bea083c42c85e91afa206c71088e30be617e442a81e90bee215c136820f0a4a17a40bf864f0ca2180c30286c70c5e154c27183b9077a) (ReplayFast.packedGroup 6 0x220c19c845e80cf17e42f981e70fda009c44183bb00cd18ee0108023021518162f985f90bee230431580db0e8a083c13485f5118615842f486e10b2a19040a6811f08c222d406380c90fae0574174813888c319042f985f9029a17dc460858302ba03143eb84bf027503062f985f70bf20304460420f8be617dc2fc88c104d217d446185610bd21b842cc862b01b61d1410c86b508c2083c4a240c18186030445a858302b9007600e801b0215118623086b28c07117c00344618be617dc2fc88c104d217d4461856104320b34250814d023a17a427f84f509da0cac194832501c201dc03a872500820b1c35b888302160eec0c784e502b6003c6cb8007044a117c334840b0c0618ec37a81250b9203b423086048d6f13fc27d835f00220ce405d46b391de038446740db84d20534223808d01b51a2e0a784a1011a0eba343ce1d12891a0636586508cef053c39c466d8bee17d46c7466b886e035231ec30d01ba19dc305c6e50c59182603c80068c0f19dc18646058b46122445d45fd864a0c7c123807b049d17ee2d688ba8acb053c06f806d0aa318b4372861689bb22b4057883e898317d42f985f9118617dc460855f0ac222b4054883e813717e42f985f5118617dc46085e9017e026c06180c10102020c03f87d70f4e22d40ae843d0b060994174896713a6269c07880ef1b52165437582550c1219b225cc6ff0cd5026e27a832b063e026c03f813088bf17e42f984ff09ea0cac18f839306da00dc01d88bb0266040c3d387d701e22452216c351136e10c44d643fb806e001a1e9c50911c50ebe166812883cb01f41f140a38ac235f202ac5f70bea0fa4051855f1c36028c21f855f00aa381c1bc83e90bf217d427f84fb00120d6470c88cb13ae26d4085835100ee001c0f28975075e059429e43af89fe13d418f80bb075e10ea0f2c5f30bf2220c0be800909360fa404585e906661a0434385fb0bfa1a2c325816102be08640f280b9077a008438f410b8bf217cc08585051011042e2fc85f30fc2220a052c329064a37da051c0550146381c3f1800907d213fc27a839300ee13d4195831f1c5602d2051c5f70be6015470380a50f52028c2b28841013a029c0858006875f00ec1c9410b89fe13d41c9803b021600dc48a40ff8c0a1862051c5f70be6381c02a80a50f520b34051849b07d2022c2f484ff09ea173437c86070c7a04941c980ff013a029c003810b81da17dc2f9832b06da00dc45e810301e21f6207fc5f70bea15f403b88450175029627f84f506560c7c04d80a1000e0e4c01d8132814717dc2f9814d029e1ea43a380a50146232c2b2884080ab0fa42fb85f309fe0cac1948011068e10b402a814f02a21d1c393802300e901562f9842d0bee0154220874700220fa41a384ff09f603841ae40558bee17cc21685f91182381c1c58011065e126c2f484ff09da154407f805509ca0ebc1d388a480ab381c1978011071610b42a884f506560c7c26e805502660f4a02ac5f70be613fc276807900aa22f408587d90982229470583a8821701e4085800680ab17dc2f984ff09da12e425e88a50fb20ea402a800687a7126c04585f70be617a427a84ed07a622f4243848b07a2168c1fd85cb1c4a1aba1e9c3e9011617dc2f985e907a612f445b87d9018e01dc05a40ff8936022c2fb85f30bd213d427686b30d6a1adc30586010c0618fc31c86ad0de218b41ff83fb0b9615941e885a31082121445e85ad08ce118c22f886d024a25643d480ff01461f643a3813d060e036a2a8c5f70be60c7c16682c30f5221b4080843a885b0fa4703838b065e126c04585f70bea17a42af843f07fe1abc30186f50b8e15d428f89c4874300441a441e583ca0b2c2e686f10dea180430186b50d8a1abc272855107fa0e84216834c8e73037c39c812890ab197436cc6ef0db114ae2958e1890a306140b8473f87aa3664102452b8e7e13fc27d83590a55190e070807701a514ae163873f0a56381c107840d07d2002412180a9013e00bc0be821902d614bc4d889cd12e20584321864b0bf617f43508687109b0f54424c34b066914ae16385f90bea194c29d84fb09fe0d6c29588e4908f13b427d84370be614ac43f8531939a10c44ef452b8bf217d42f988870a56220a297c5f90bea17cc298852f118520e601e81c4903717dc2fa82370aed193632683349013142c3f647e18a0e1f82052c5f70bea0294051857c8ff31414471452f8a5e2052298c5f90be614c23f1c5f709f613fc1ad85f30ca622123c7c5f90bee17cc46087ed1106142c47145318a5614c4409473f88363862390c3370e3319340b046938c121872163c2c71c0e0ca418f81c7058e381c2f985f7112217d444985f9111e13d41958329064a0c7c404852d13aa141428388750fc6063c012801f0e421a4c3c78d95134a385c09945278112001a163c15b0bee17cc44885f5112617e444784ff09f613d4195831f0a4e141428388750fc61fe4390881b02a2211c0b28839058e1c6409a878f06ba09a4013873f088e023406f82251bde18aa38cc5f70be6224413485f511260b1c2fc888f0a0e1f8c28288750116089433386010c561c64013873f088e037a423c81b0be617dc44885f9111e149c28288750a0e1f8c3fc87211c0e17d444984f506560c7c404852d120a277401f878f026a20d6121800f02e5))) (q (ReplayFast.packedGroup 6 0x168c2fa85f30bf2230c27a84ed007a066c02b409f8bea17cc2fc88c30942053400e86010c720c9402985e90bee2304378809b0a4a028c41f831f059a17342ae824f01160ebc2af88ad016217f404f84ff06560ca40d3803f0e4a01cc05280068137027c02985f90be613fc27a8329064a0c7c18b81c7072a204c09d81dd11e606ac47b803d0136374c467409b829a17d42f985f911860b34250801d0c0218e4094808b00a60c9418f809b01021d14122868b107d077609d85f30bf20c7c1948053038e204c27a84ff013e0e54195803f035a06bc392896d00e600f40e981a0827717cc2fc831f0652014c0e3881309ea13fc04f8395003a180437885f511860b3425085f7118217a419580a3120a17346ca883f007e157401e85fd0e4a374c03a409f80a617e42f98329063e0b1c70381c7102614bc022890480a717d42fc809f00a614ea02bc86b091617ea029c5f90be617d446185f711820b3400e86010de212842f4809f0a4a17342af88ad0aba028c41f805700a6002c27d84f50672117c6d78426813f015c029800b003a180435685f50be617e446184a10bee230427f84f506520c7c04f8397072a0cbc19c88ad0abe10fc1ff808f0e8a026c0138dd3107205ba06dc03d000d027e00e860100a6015c06d82c7001617e42f985f5118617dc46084fb09ea0ca4192831f027615742b0883f013e022c21082490112077448285c30a5e001c48681c5033616e20eec5f90be613fc1958329063e010402281dc813f17cc2fc85f5118617dc460813b0ac220fc2ae805300ae007430080db058e002c31c84a1029a13fc1958329063e0ebc3438041008a027c0eec725102601cc0e2813f806a001a09dc5f50be617e446182cd003a180437884a10bd2173428985c881b70b1c00586f10bea17cc2fc88c3059a12842fb88c10bd20ca418f88ad0abe10fc2e6852f038a04ec1a480da82771ab431c84a1029a0ebc1c083fe81b717e42f98329064a0c7c18b808f0e8a026c01180070e4a00f402088ff06f623ea02bc0530016007430086f10d5a17d42f985f911860b3425085f7118217a427f84f51106110c02b88ad0abe17342928347072e0b1c198852f136a0ffc2be816501b504e629284ff09ea0ca418f8039007607141ca852f058d015e0298057030a036e029800b0bf217cc2fb88c109fe0cac194810b1206047c016895d00e6030e0198e26818301fc15a40a58bea17e427f84f5006e14f41ca405780a6002c0ad801d0c02199c2fa85f30bf2230c16685f71182015c41f8185005e042c054893e80cf002c0c2816e80af1584134822480a7007430086390bea17cc2fc88c3094205342fb88c109fe0cac19480750e4a015c2ae8561107e019c1d7803f102605943c785f30bf213fc194832b00ea1c942fa88c30942053400e86010c72015c2ae8067075e01041638053115a13ec6f040678bf217cc02988ad09fe0ca419580750e4a13ec27a808b00ce029421340578bf217cc00e860100a622b427f8329065601d439286f10c7217d446182cd094217a427d85c90b9a149402b806706be029619c82c70082233a033c5f30bf20cac19284fb011603ac3a2808d107e13fc19480750e4a1e3c4678165007e204a02bc5a30be617e427f8329065601d439285f511860b34250814d09ea13b41d78125008203b4163839711ae106c205848913a2119c45d40538be617e427f8329065601d439286f10d5a18e42fa88c3059a12840a685f7118217a427a855f087e17342928053075e0ffc020832f072e0b1a029c5f90be613ec19583250116023c0758744803b17cc2fc814d0bee2304315801d0e8a111c13780dc803b1b842f985f70bf223042f484ff06560ca406188b5087a007439280750c76038401087ed04da240c49f8597023e118200ec5f30bee17e446080c3116a19040a6801d060e09940ae80c50fae12fc09f401d8dc217cc2fc8067107e17dc46080c3116a10f405286750c8217d446182cd029a17a418f8317061a007404e84c1014e16542c1815d018a1f5c00384bf05da0b8c418886b0416067415880ed0275007633a814d0bea17cc2fc88c3059a17a437085f7118210f4052830d0d6a13ec1958325063e03ac029800b003a093c2ae859880a70c942f985f70bf2230421e85e9063e014c0038d83018209242ae859480a717cc2fb85f9118210f42fa88c3094205342f484ff09da014c3eb84bf05da139441883b707620b1c451805706d60ea2029c5f90be613b419580c502ba0b84173886b1062014c08440a58bf217cc27d832b064a0c7c0f381e303ba1fb4409883102ca25ec0cc80a501d6091400d8d82814b038405240c38be617e4033883f0cea17d446182cd029a17dc46085e909fe0cac19480c7018603243eb815d04ca0ba418680db01c201d439281e703c61fb4052881281b717cc2fc8067107e19040a685f7118213ec195832501d6036c392863b127e240c08f813881b717e42f981e703c607743f688131062006c4bd8199000d019e320862b0be617e40a685f71182036c3a2806709b610f445a80c701921f5c0ae82e9027d083e20d860280cf17cc2fc85f7118218ac06d874504d217d446185610dc218540a685e909f60cac19285950b32083c045809301d622b400e80c1000e181431d87250cd2019c03646698bf217cc1db83bb058e) (q (ReplayFast.packedGroup 6 0x13fc00f84f5072e149400e85f30bea13fc194832b00ea1ca41de81eb02a2007c2fb88c50bd213ec1ad88870a0a387c0f486cc804b008c2fa85f30bee2314192831f128a00944578563108602041244027915e023c09a87aa804b008c27d84f50106108200fc0230bea17cc2fb88c5003a0cac27f84fb09ea0c9418f80bb041e22bc21f813d0a0a141c44387f106ba009400f802701ba001c394874902a20ef4035826f0c321b2c31780df0116024404788430f5609240428130827b02ec09e893f04d300446d0413d8be617d410788af0bee231401189d70ac6210c05d8325063e022c1fb813d0492272c0098526841f02ec107826904da04f4009800684db083c13480bb1b6509a61348077127d09a601189d70bea17cc27d84f5064a0c7c045842101120ba2107c0bb004617d42f985f7118a007427f84fb09ea141428388870fe20d7419c833d004a03740138893000e1ca43a483b502a209bc223806b0c3a186433f86cb0d7a18bc06f808b08420f741ef88b9117e125425b40bb844a17d42f985f7118a007419584ff09f613d418f8033006a04cc3d5814d0176141428388870fe20d7401280dd004e1ca43a483bd04de111c03586190d9618bc06f808f011a083c45788430672059404f40bb8bea17cc27a8225063e0cac01981330f5600d40028001065209b44818989024a0b9c20580bb046625bc0e0826885cf089401b89c1006625742fa85f309ea13b44e5848705cd0bb60e981a484db267c11285f50be60c7c18b8033006a09b2174c249133e087c421426d856225744c4828910dd09a60d4881484cb1ddc19a413d8046275c4b785f50be60c9418f813c82ff09b40bf422591a617cc2fa801d0bee231449285070fe2061400e85f30bea17dc46289250a0a221c28387f1004a1ca41de80270e92111c137814f01ba083c06f87df0c59083e01185f50be60cac27a8325063e022c09a824f0f56023442141e98d76186c035413d927e093c110884281bb00742fa85f303d207ac3f880250e51032601185f50be617dc46284fb09ea0c9418f824f084e210c2b188ae814f1aec30d406d829e0372011c31f014e13d419581350be617d427f84fb004601b41af8653110d01b601185f30bea17dc462801d09fe13ec036850506b2221a036c5f50be617dc462806d088e09bc17487aa80db008c27f84fb06b2029c2f985f50046089442187ab0aba17dc462801d0bd2221c1dc8505088601b404180c90fe207a413685990dc61b9c37286cb0d8e19442a9817f0a4a05ac40a81af120503262f985f50e92210c00d8021000e1ca409285f50be600e4481897b007e2052036c5f50be613ec27a841f041e22ba011c5f30bea1eac0a680a70aba17dc462801d0bd20cbc3368023110e0ee42828443127e272c176826906a60c1c185826504da09bc34786950d2221643f887490dfe1aec37280210c7e1ba430b8729019203142c8806d11721f6c08f842f02790bb600e85f50be617dc3fc88c485cf119445f40238be617d43d584ff09f60d742fa85f30bee2314011826d04de1fc40138748804719b4053855d0bea17cc2fb88c5003a17a40118749088e0bb428387f1004a1ca40f583bd066216541bd8893067222bc04782e712750dee0a6804113790cc600e83bd03d617d42f985f7118a111c0a686e30dd21b9435d86170c6201b406f8041011e224c19c88ae85db17d42f985f7118a008c3a4844705d305342ae85e90b321ba435d863101b9008e336814d0aba17d42f985f7118a00742f48023004e1ca43f881eb077a141c4e582e70b261b8c2ba86e50672185c449804100d90b9e2fa85f309f613b42188437117109a61dc85050886138a112c5f70bea08642bb420f927e26bc1fa89ca820b106c0088346814f206c29585f50bee13fc27a8e1908360e4c0ee85f50be60cac27a84ed063e0c5c01e803706da00ec1588149026621bc2dd81050f55027604e80a7000d07762bb8db10ae904ee00e85f50be613fc27d8329064a063c1ae87f107a6221a09cc1d300c5026e2fc85f501360b1a094c9a71b36274a051c0a30f4a1e2407a875c8147028c3e480f110d10496481895d023e24fa080c101024a0a34147897e824b264c14489aa820b17cc051810192a225ac1458952813f17e42fa82c70a8614bc04f40b18d92154a051c0f301de1f5204fc5f306520c7c48281c500ab015438780450e2d015602080430ed9007618f84f5065617cc2fc801d0f4e04d404f852b0146002409989a50bea230c27f8007027200ec22f839508360154456409f863e13d419585f30bf200743d381350146002404f8133134a17d446180070202041443588bb0b5a16ec4f540a38162028c2f985f9003a1e9c4d2831f09ea0cac09a85f50bee0494094820f0af904a62f985f9003a1e9c18f84f5065604d40578e18824b17dc2fa80ab015a15f2058c09f11cd02960998033134a001a051c5f30bf20cac04f84f5063e00743d381350a56239a04fc31f09ea0cac2f985f9003a1e9c09a85f5118617dc460855f0ac2137204dc5430a5e241202bc009000d014e18f8329038217e42fa82c70a8614bc6ca401d8bea17cc2fc88c3059a12840a685f7118217a41948325063e007430086390de2014c04d8525014617342e5883f0aba157c2fe824f115a022c058812501da027c40981c1000e) (ReplayFast.packedGroup 6 0xeb44978923021a178421888b082d300740e9808102d10cc6040837e832f007c2fc85f50a7614f41b4819700c50c1e00f85f90bea0cac27f84f509da0ca418f83a700be01d40e3800d072614ea173c5f90be60c1a112c963128236b4483415d865613fc19482e6821b007c22e846306ee248202ac5f90be60574410401d8bea17cc18f8317044a16e41988919021a0ac402a80811322261421884fb09da10dc4c68989013e05a400e81790a8a0d6a02ac5f30bea26342db847d00a904364c8898d131217cc2fa85b70b72007c27d84ed090604342408073130a10dc031843102f20d7a198c225066202041a9401d8bee17cc00e88b70a0a21fa1afc01f0bee018c0ba835f06b6151c4258581112d0d6e2fc85f711661604427435386b617cc2fa85b9055a16dc22e82850a3a0ea20b4c25f02d109b608583530a9217e41364169803e001c2fb85f509f613d41948325063e084c0bd816906f50ea627d84ed086e278c4e7896308620f6435286db0c6a03ec09b839f84be035a1adc51d06b50dfe00f800706520c9402f825f042605ec0b48019031d0d6e2f985f50b6e11f429189c2866317cc2fa82250b6e11742dc828509fe13ec276831f062e0ac4241810d021e12041d38437066213ec276843709fe0e9c2fb85f3125e24ac48e892112460e7c2188897113216046cd42b79b56272a112c2b706b626344c985f90bee17d42f984ff09f60ca418f89910bc200744c4854f131614ec29e838b13020d640e08351021605944428577044909b63f38dc710f5042e2fb85f3003a042c136850911090dee0c78009001a107c2ba824e86a717e42fb835286df11fc706436b80fe050406b435f8bee17cc00e88b70a0e1faa1adc5210a3a279a1a9c82b0fba141c414433d84be020410b4331803e0cac27f832901a2001c02e82e7802e01d215bc5f90bee17d42f984ff09f60adc4c98983131a01cc4c48991073e178400e88a50a9e14142c7898b10f238544c742b78a4614844e4426d8bee17cc08587ee827717dc2f9813a82bb22642a48894827704ec0ae85810afe205a0aec5f30bee04ec0ae8583105906760a08062813f007c27f84fb06b237241ae40558a36260a00fc055003e00dc039c4ff09da0e9a00fc05505ce007c13685f90bea17cc19584ff09ea0ca418f8317124200ec1b5836f00e623b409989150a7616dc0e2892712660adc04f81ad051e06742d387fe85cf13fc2768361074d01561738055006e007c136851d13850156173801f04da17e42fa85f3065613fc27a8329063e0c5c0ec892b124200ec03988ed02660cf429e8927035a01541a985b706da027c198880686a724542f9831f062e24cc15b828f0fe620042a687fa80ab17e42f980550fea15342a4880a867b00ec48a832b020613d418f8133003e17e42fa85f306520c5c0e2853b06da16dc49982b70146178449742e986a20cca173c01f0a4609b20cec7fd0b5220420cdc54d0a96007200fc035007a007c2f985f50b72066c27f84f50bf217d429e839509da23b4490892706fe0eac495839f0679007e01e8035124200d400f839f1255007e01e84ed006a13fc1d5892b007a13d401c84ed091600d4499803d007200142fb85f3064a0c7c173846908c6256c17483e5081619b44b2819d003e22942e1856112c220ec6d1824e833b17d42d785a71142217c0ce882485d311a447885f509fe13d41c9895506fa0b1c2d3888a85cf17e42fa85f31136227444f85490b52208c0ce885c84db17e42fa826d131614ec174838b1306146c4c6426d84da2634194831f0a4a071447b84ff09ea13b44c1839506fe0b9c1d3833d858e17e42fa88890663151c402852d11150c1e40e88790a9221da174c9810bf217d427f84f506520c7c47b826d13060e4c1be853b131607144c489810bf217d427f84fb06b20d4443988030a5a21c2173c39f131909b601b8918844b163c4c7420f815a0b74064413589fa13c416c813483d307dc039413d8992179a09dc8190fee20aa080c3c7094a140a06fc3cd00e503762b984ad0bb103260aa8134817b065c6ff40b783ee071204dc32d044e0702049c08907cd014e16685ca804f02f400180b6804b112c26683c10a05008e03e840d07c9007e18f832509ea13ec19585f30bea008c112801f00a600d404d8027084e009445781350f56024c421824f049202ee0058d82804f17cc2fa80270e92038404d4027844a026c0298035004e0094052c0091b410096112809b00a600d400f8023004a2514003800b0191009e00f80230bea17cc19584fb09ea0c7c0458427004d026e27f84fb003e0d7c11285f30bea0cac029803509f60c94443809b0e9203ac03b8007001e04ea04dc5f50be617dc462844309fe0ca419580750e52054413788330be617d427f8329065601d4394801d077a07ac0a887b680a7007c01185f50be60ca418f80bb00a6002c00481c1019220544ba89090352263a029c4f509fe007c0298393044a00dc2fa85f3063e0c5c00389a50f5601fc04d807b056221bc2dc81008137007c01185f50be613ec27a8325063e109c45780250126210c6c1824880a7089405d85f50be60cac27a8329063e224c70381c5102a026c0298045001602943d540bb8bea17cc2fc832b09fe0ca418f80750e5202ec06e853b038903762f985f511262054021809a8177)))) (q (q (ReplayFast.packedGroup 6 0xbfc09e45918b7e16dc16a82b68b07022410a457f8afe0f9223ac46d08ea140a2c0c40907c615fe00183488ac70fdc1ea455f84361984103442f885e1a222acc0e1001200ba27dc21d04090bae2c585870bd60bac27d84688aaf0de41f483488aab163c2b442a7852e085214ec29d054d154e11d8dda8a9b087c10242a7854e0cb22a5c37b0cb515260be815e8a8f36943254543843614aa298c3f7043e1cfa297c3f509b514ae6c582048a130b440e244ff87e60f5227dc6b90e0113d610c81a702e513b62c783f70ad1139615680850429138e009817289bb0d3c1bc834489b736dc1ea44c188ca0f6204dc2d70135007e01d801e80a717b402944bf84f2378a25bc5ef0b31049e0a6812688d317ac2f1406982a201a2231c5ed0b9111862f685cc88bf17b42e344438bda172a21fc6710cc910f63388626885f19c4309442d8d6218da20ec6b10c490f76358861087a71b2c34e43b98dca1aba1dac6f30d350ebe36186d087571b0c31143a98db6183a1bfc6ef0d810dee37686ce86df1bb435f435f8d7a13921adc6b509c90c3633d830c86a719e4186406b82a201aa081c519020504f62f9813c81bb17d406e43318bee37b20f4c15903d1037e0ac80de8657004c1a340bd85a202f2194c5f11c3d0c9600588508213054c084431f84f2379218bc00f1bb901d60ac807480e30564038413182aa04c2097c155025d04b60aa812c8267055409943078bf21562173c5f90aad0b1e2fc855481d7055c07542b78bea1772136c5f30bcd08962fb85a0840717dc2cf41dd8bee16720a4c153029106762f985e4833717d42ed41978bea17620b5c5f50bad05a601e837682cf1b94327415d8b8216f209dc30d09ca37d433e413988360e82094c67306190496186867f0cf904360a0805c821701fc0a08e10820714742888cf081ef00cc0ce40c1806a04e204fc03505d901ce006835c8033063c00c805a80ab00e40e9819c80a3163c2c5401f88fe0dda00ec2a9042d006e2fa85f3018216dc00d892b003a11f428d8920803b007406085f30bea16e4155801b123a0abc497832b020616dc22e82850bee13ec2768437124610c41ec8d9b0d5209443588663040e035c10c80770aee244410f892c803717cc2fa80c10b6e007400f832b09fe0ca40e981a100aa001c00d847d00e60c1c02f800b00e9006e00f8055000e027c00e81d30be617d406085b708ba16e41558285003609440bb80511b46002c009865302760432028c01b04a213b400e80c10be617d42dc82af09ea16dc2438055013e007c0e981a108ba0aac14285f709f60c9418f80f7048a01442bb89d9134e274c4a4897713d204a4210821b07ee05ac216883681ef006c192801d018217cc2fa85b90556007c0e98055000e13ec276843702ba031415785f7065613d418f81dd0022091c20e8133004d014602885f30bea03042dc801d0b6e13b415784f5090e007c02a800703a606840b5801480a3007406085f30bea16e415782ab03a6015404f84fb09da10dc00d8177050a16dc22e8251021a059c00f800702ba031409b8009001a00c402882090cc61ac431b810b12ba049407b410b89f613b421b810b04da15fc21685f705ce066c40f4167933e266c218826c821b278c4d18dab139d006e276801d09f610dc00f8055000e074c0d08329064a05ec0b3818f0036034a02ac083000600742f985f5018216dc22e85b9055e0aac14285f709f613d42768325063e10dc243810d00aa09440bb80cb00ee065c0b48171043209242ba83e9044a269c15b8202844b0b1c112899e858f082415bc6630d621aa431b83d712b624ec6d68900844b0c7c19584f5026217e44a98939133623e44d0811f0862153c3cc416989da007406085f30bea16e415784f50b6e121c00f81d3032e1a5c0d0413b827614444ef413b82760adc4cf413b89f613b421b85f90bee042c13685310afe153c4404055803a074c0bd805502760614474413b803a03042f985f50b720aac4d3817d003e074c0d081a7050a25dc03b89490436057c05fcd89040d015600e81d302f617cc2fa80c10b720a1415785b708ba007c08684ed09ea121c27d8437000617e42fb832b09fe0ca409d819b00aa368c0c2835d00ea017c1b483450ca602fc423854906b615fc44040bf8bf20b1c2a4887080ab00742f985f5018216e414282af0b6e117400f81d30342043427684f5090e13ec21b800309fe0ca4192818f02d202fc0b583590056014402a82e7086210b44e5416b86520c7c6df81c682d3007c00e81d3034217cc2fa80c10b6e16e4194831f032e071a086c9e3139e10c41ec86a50db618d403b82248183007400f84ff09da0c7c18b810d02d2074c06081a5000e0ad40b58141033a0dbc1d3416b821a0c7c18b801f003a05a40e981a5056a030400384fb09da10dc0a0815d81a2057402d40c1821a007400f831f062e074c06081a4821b04340b4c9330a3224aa086c10d0112007400f84ff09da074c04f81a106620e9c0b483691c0e097c192821302f605ac701416989fe13b400e81d3003e0cc41d3810d0112001c27a83e506ea0fa419f837904be0e5c109817b1b4608640be81690a320ca4192831f062e25e439089ba82d325cc39089b2821b007400f84f509da04346ea8489055206940bc8216821b13ec27684370be613fc0b489331256) (q (ReplayFast.packedGroup 6 0xaf4133809108822324402879f03d61e94710423589ee0c740aa815d0f460adc0a9875505c617ac28083270f42156c3cf830d057e0af414387690ee611a43b08507133a08d40e34469863a0c9c711430d82aa056438683bd03d609bc2f7814b061a029c0aa815900d61c320cdc5bf033505760a981550eaa0b8c2f582c310121e84137844702ba17b40aa81590e1a054c3aa82cd09de052c2808327062a27840ce80a3098617142ad879f03d6153c23445c582a605543aa84c30bda0564386814b100a1e7c0f583bd024a04ec37585c5096d202627e83230449201e2de819c859b13bc18a85a3033a0b323c2c15902a61c440f587c28e67054c0aa87c501e21e1233cc15302aa19e2396c15302aa055c39680f10e651f1e3d080ef0fa11cd607784a10fa517ae0a9815502ae1cd40778730859b13dc18e85a3033605640a981550a020c9c05187c70b4e1c6c16681eb10150b360aa878109ee0c742d1819b10ce128416681530f82130c17885eb0a020c9c40488071017156c43148078296055c39d81590e3613f419183bd0276111c403480982ae1cec27e832304de201e1128864900b1404193855a9003140427781d307591f1e0a981550b5e16a431b45a782a605542d386798cf21f1a3ffc4310ac507b60f681c68ae315c45d083f518ed15c61f983f71729080e13e857104051ff60fb80748ff7103c20a82ba8ff30e2c1ba47f785ae09123fac2df03da07023f9c375077e0dda3f8c5cf0b790d0e00683428fdf0dfc32247ed87860c1a357c53f0d5e15023f5c0f3040d1f9e00180011c1d1f8e11a857a8fc3002c09f41d583aa073415c47df8aea09f42bd47dd810a085413882168fb7086c34ac163040e069c14281a2897f0efc25f83e70d2a0f923ecc401068d1f5e1fa83d68f9306a46c88163075619223dbc5d7098e0dd23d8c5cf0b7a16e4181813c8f5f0a146d347ab846a05c23d4c4fd02b214040ab8029006200341ac47a79b16081a3d2c60b0c0d1e6602d88d08f1f1a1419a47898416091231fc4a3098a18fa3c3c46707b11dde25480c883d300a401783cd03d11db613881708ecb00bc014844b079a0aea2a8c26f088e01b42a8806a8ebb112c21b474b81121d2c10b874985ee052421a87488e97022417e80cd02921d2626583e68e8f119c1eb41bf837e06f415c474587e61ce61ea8db50669037616d80dc8e5310f4344472780161c9c13d81708e4f00a406f86148e4b129c0cd4721830609ec0b6471f834200040b74719834606940db81b303a20ae238bc3c30d5206840d981b90ab516d626485b503391c5622b845306551c3e17d82f30c35134e18184d28beb004c1a483750bea114426384a307820aea080c4c502011bfe0dc85408bd313442f446f3834606840b781730de60b3c37f470981b20252380c2af0b791bfe17a81ef057112ce25980c88dfb12bc06446f382e609e40b746f187ae19c42aa46ef801606340b846ed87960c1a374c00b030a1b92373c4ab05751b960b782d702e11b8e0db831b03460004370c17305b61a7236dc03d06e5134e269826c8da306240bd46cf86a20cd2365c47d07cd1b260d282d10341040622581008d8f0e4c29f41bb83760a6c0d146c5834a06840fa82d105711b0e1fc83348d830f5c21e86aa8d7f05ec17981a48d7b06cc0d046bb82b2055c00586ba8c6b054c0ab86348d77061401446b782b2054c35ac1d300b51ace15981108d63004405a46af80260b6c29980dd06911ab629e853f05b612c40cb46a9878607cc183469d8a821a6e29e869787920c1a34ac4490d23133415d468f81b20944069463188fa0dd2038c07500e207c4318468b806e0dd232bc44d04490a3e1408202824f12842708dd70cae110c093828f03611a1e0d281a105a219fe0fb81c68baf0e2c1b9404380860104022871480871d94021870888b3112c22c80d282131344084450388fa0dd400283e4897f129425583e48037006c2eb4475803611d214ec01b0539040600d8100804b006c012409b8036026a196c01b1bf10c3e00d84be8577006c28142b980360cb2126c2b9061e0aea125c24d0632092a33ec43106990b1e18382c703e619ee0da81a08c6f18dc3e9467981e21e1a33ac33b0da519ce2b583d70ce33694369466d8a8e0f5a334c43f040d199e38c83348ccb069c0d046538f1a1f2c077885a8ca309240b9464f810e120408946418e961ec407987ae8c7f0f6c243463b855e068a31cc01302dd0436019810c8c6f219c07787a28c6b097c0674631806a0682316c46507ad189e3308204873f02041cf4625807611fc1ba46238b4e1f2230ec03d0345186e01e81a48c3300441a2461580160614017461384420582308c43f1b09077e0ef83328c1f05f40d3815e8c0b13841ad460380720abc0d24601855206922fec45d0b6d17ee13b82248bf304bc09982d9017117de01e81a506e601642f445f580260d122f9c2dd038917a618081488bcf120404383e48bcb018c02e85e383e201d22f0c26102f51776067844f01d5176e2708dfa864b086419245d98902021c1f345d785ae07b419645cd8b82159a287c58f0a1d172e2b985bc8acf163c2b345c9886e03422e3c22d054d170e067844f086d168607080b88b3f10c41ea44698dfa11a22cec23b02e1166621483d48b2f022410b459588ba0f9a2c9c5bd0b72) (ReplayFast.packedGroup 6 0x12ec07783bb0252048c35c830903c61be423086410a6a19e2077c04102a6055411a808d00d61fc405380f10336028c25d81590e221264048872d088e17bc292814b01de0d9417140ef808208d405380f102a61ee427e85010f7603bc19783588247054c0ac871102961f0c3c2813a81df054c0aa8235011a01ac3f88041014e03c40cd80a302b21c4424c855d01221cb4137844706460c74193831501de1efc19c89b90b4e14e4320803f11f503be0478e2107fe37c431540a782a6055411a808d00d61fc40cd80a300821d3425e81590e0e1574048872d04de111c2f785250296029c077878302460c240f187630a6e14d43bd835b0cf1048e0aa814b02b21c1c0a9874d097a03bc3c182f102ba0edc093830d0ef503be0f583bd02b9029e0a981550e9a08d4046806b0fe2066c05182f100820564383872d012217bc0a58497092a124c0b386790ef61df43c185390ae607ac3b18771058a048a035c08d046a01040ce80ef01e2055424a877b09261df4133878301221cb4292815902aa1c1c1de81eb04de111c27e84f700d6185c053860b0d9a3884194808b0a0a109c19c8778833b05640aa8041046a03bc078870704ce1e0c1de81eb097a024439684470bde052c0ae416782aa125c24a86790a661dea0aec35f0d2601aa093c15902aa1c1c292814b09be0edc3bd85370a661dac33c81250df6110a077c501064e03bc020815302aa1d3424c81590e22024411a872d04de17bc0468525029605740518167024e0edc1de83b10f761f0c3de85370a661aa432086790f660b2422182ef0bb5049e11a804102a60554051816709761d3424c80910e5a111c2f7808d0a4a052c18e84f70d721be402981270cf1059e18e84f70b46065c2d34129877604a209dc3bd0253079c1af40ef860e1e12048c041046a0244078815301e620243e24091808208d4404815302aa1ccc07a8758808313f41918041044a0a3a020c04101de055418581570e62111c036804101de0c7c15e815502b21c340f18769011a08d43c081eb059a14dc3c6849f0612149431584e10122110a091c44704de18f2077c3b502aa0564020870d01de055c2a887308123168c277831502a6055411a82bd008202443c040ef82aa01043c081590e1a08d419383bd07620b343f68790812316a40ce80a2808308d404881290082048c0a98155038501060ac8153046a02440778713011a17c42f682cd0fa614cc3e58041118d04a60ac8153046a02440778713011a13bc0aa831503c607ac32082cd0a6a201c0ac8153046a0244077871303d60b34046815503c6190429b87cb008214d415e85bb0252242a091c235012217ac2208235012217ac2318122824f16fc0cb4123829602441608dfb024e049437d835301fe05640a9823501de1c4c046852509de055418a812300d2136401f80410c82194c29c82bd0886168c0b3412782b2054c11a809101de1c4c160808d0a4a05541db83bd0ca60b342998537057a190401f812682470d4c09d80ff024601a2048c1570e76202414781590e36099c43181eb0121118e13783b48883111c1dac809051d0d6e23083b70c0902c60f583bd01610c7e0aa81590e1a1e0411a808d03c607ac3b4853505990c3629985a685c70edc020835b076a0e0a166c15302aa1e7c07787ce851f08d41478864857b08d40a981550c6d0a460dc819e851f054c0aa87c6850f087445383d4846b08d40ae85be846b054c0aa81151226054c0aa8115046a027c4a742678a020c9c183423582a6055408a852112d105fe1bc8374811b02340a98155022a05fc4a7851712bd05fe0a98155022a02344af817f0a2a255a0cdc4ef062a06720bfc1691002186a0b3c19d025304a42d685a90fa904a631187c0811b13bc18a826d02aa02340b380f502a603cc4028757059a16fc094416782b2054c280832702ce1c440cd8501064e156c046872d10121ccc223814b02a605540b3874d093205fc0ae80a309760d7c13781590e221e140f3c6330d2608d20bfc15302ce140419385f102fd066e1de817f8ab61f0a0b3c31d09ee05740cd8155011a03c4402878302ba0b342dd812993c227942a789da81230ef42a8408d811a1404193880b011a202443281590e3607ac1de81570e7605642a8871a811b054c2f5809101de02342238266811b054c04880ef02b21c4c2f58323063a04a43d681e704d620143e783bd10121f4428382870aca01a4045808d0c2e1ed46f98167096e05fc2ae815b049d0a1e13581e702a6055418e8327007e047c3208e21038e18bc0ad868102fd04a60a9809101de17ac094826f04cf20243e8412982a6055409481c385ca0596051815d89de0c541364129812203bc0ac81530e261404193812903d6156c3e74129812203bc0ae815305820b3427e814b024a1bec13387b502521f44147855d0ade1cd423187d282530244077815304ce1ed42f5814b02ba0b04303860b100a1f3c094866f024a1bec18e84f702ca0adc2b981c30f99099e0a5809101de057416086070c1617ac0468e208387023c710416581220b0407782cd02a6055418e83270e6a1f4c02984630ac214b42ae87b50c820c7c0b282010386064414842359c42047c034415d82a617c440287ce812317ac0ac81530296055418e84f702ae1d5438682e302ba1e8c15b82350ade15b43b980270f2a))) (q (q (ReplayFast.packedGroup 6 0xd7a3e7cb070a322c123e6c51b0a3230e23e5c47106e91f1e10d83f5051d1bce001800503721bca3e2c453083d1f0e0408d2a8f8309b42db47bf82fa17c23dec0811a251a562888d5887a70fd41eb83d3066d18ee0028dc3087e1a521afcdc3087e058c1af820686cb0d942f845378a6e01ec31d47bb810201dc5d3477181061dc23dcc07715e91ede03b8bb88f6b01dc5fe47b380fe01dc5c847ad843214aa3d2c08100ee2f223d1c0811a1d14d60408534804f04cc01347a180ee2f5a3cfc07717d91e5603b8af68f2301dc5ed478f80fe0204611454b8102152a3c6c07f00ee2e3a3c4c07717451e1603f8c0a87a711741e9478380ee2bba3c0c07714251df603f8c0e8ef701fc61744f5800613d239dc07f182d19be03f8081184913d633784f50e751cae040872a8ef301dc5d2477180ee2f82317c5b705f30be413644b189620e5a11fc23f02e5169e2bd85750ad309f432b44458102169a1e9c379025109be03f80831879048603b8bb080db0fe410f82070cc6196c20e833b06f6364404b8099066a0cdc2b48121088a0ecc137806d07060f4c317476b80ee2eca3b4c08319b51d8e03b8af28ec314746a7475b851230f23acc51b19b5127e1be849e8eaf14746a2475587f236423a9c3f917591afe28a86be8c17182c10447518a36148c675474f89060dd23a6c2211b210b0e269848305850eae1d5878e8e770e0408f804b066d1cd628b851117651cce6d286dc8d7f145c35f4731800a0cec6d2817f866e05fc1eb43098d0a1a9c18445a780ee169a016c1ff03fa00b2396c0831a111cae03b8bbc885f020c217472780fe307a38dc71b010e022460d471b9a1202146164713810631c2388c07f180519e604186788e1b01dc5d5470780ee2f4a382c5c10ad51bae03b807f16fd1b3e03b8ba88d9b01dc5da46bf8a22333a35ec82f0c451ae60418d468d6f0d6c32d46b58d6a01f403c8c2c8d6b2f440438b828d27058c0c982068d2301dc5ec468180ee1a02346c0771739194e04186528c83020c320468780ee2e5a340c07f170519e603b8bac8c5b0fcc316466f8702127e24f8d90885f01dc0408bbe809710bc025465380fe30ea320c07700fe2e122ddc3f507e616ea31ec081158518ee0408bc08c6f3644103861f0cb50b7609682d305ba068a31ac02901be00ba30bc3f50c2d18ce2888ad48c57087414481a90f4d18a631986fa8c4f087410d8bb48c470fcc367461787e62ed2305c0fb0c0f10b43314605843e1102300c081195917d624183768be3086c0b043299b860ca22f7c5ef197e147469c45ef8a22145c66045eb88ba369a2e2cc430a2231022ddc07701022f1a2dacbf30a222fe22d7c077175d16b603b8bea8b5301dc5cd45a780fe2e022b7c07700fe2df22b6c0771741159603b807f1719158603f8c068ab701fc03b8b888aa301dc03f8b868a9f01dc03f8b8a8a9701fc610453780ee2f0229ac077178914ce2998d270a3a32c2299c5110a2e32ca296cd230a223482285c07717cd141e03b8bc28a0b01dc5fc44e180ee2fca26fc07f1811136626c85110a32327226ccc990a26328a261c07717d112fe03b8a10897b01dc5cf44bb80ee285225cc68d069912de15581a28943139c27983a6893f1ca419b44998a22147466c44978892107a24ac24705b202d2213c449084d124e0be8160891f092c12782ab04e2165a246c2fb003511a642a80508263041c098446385e60ae2098c2d3026111862d982d5032d1096212844796b2110e28e8b2288830a2410344258a36148c595442386ee1fcc34843ff96aa146c5b643bd8a2214645ba43b587c60ed41f343b78a222d5a1dac4a3084d0ec60b083658c4e19221afc1a7050a18721adcd87105e0dec0b083350a1615a21a9c54b0ad50ca621f87da863f097c07a430d8112084a185c4a309560dd2184c4650fad0bc621983e285cb0aac2c142e388fa18c4166c4bf06ed0b1621284f108450b0e15785be85830a342338d9a857f01dc57142bd8ce215a2147c28d08ce369a139c4e90911099e1b9837706f211746dc417f88ba05fa12ac1850e4d08d601e8686844717d41b9420f84e61db2101c38b0f6d07ae0e886be80e31ff403841e783961af20f1c0350d6d070e0408634833b00d435a419b80721802029c4a100a5059e229820282cb00e431d415d81120f8a0a5c2f90b6904ee257820e825300f41ba4127842e0b3c127412380060d1a084c29303a903d6040821281e3123c273848c81df001407086430212033a058c4a7032d029e13d80a90491028e0fe87ec81230c8418d8788811b01b412a84b90c5101ae1c2834507820dca020c23502aa054c0b28091046a010403580f302a6055c0aa80f50e5609bc22381590e0a17bc0468525029616bc25d82e501461d6c24b82c308861be437d86b9024a0edc1de81e30ea21d5c29b8640814701ac1728041012208d4079815302ae055407a872b04de056438285ef011a149427e814b0a02028c24a84930ea21d4c29985390eae190415f80b10a0a088c3a740a3811a08d4020806b01e603d405184bb0122054c0ab81550e5609bc22385ef02960d7c319815302ae0554036872a814705540ac81530e0a0edc1de87510a661d5a035c0910bde010411a808d0a4a05640a9814b02aa1cb4223826f00d615743f880a701e21264388819b0146) (ReplayFast.packedGroup 6 0x20aa388c273000a078c0e9809f03420a94388850b0f6b1444261471184e610c400283510e720fa430785b306ea0ddc1bc839905d2214c1a6460f8af6183418787108bfb0e0c14380770b69177e1438587907e144440a428784e6168c292860f0f6a10c4143855d0b9e1edc1f483ef07d615ec30685750432094c2c6827d0c520a24103865d0cc61b646d2858707b2177c2fe46298b5e089432b833106a2116c43e873d08be18a471047b784e6173c00284db06f20dcc29d854103f21fb2143c60f050e0fcc3db42878f6a10c430782c109b6370c1bc87b7043a0a1c0b186f98b821be23dbc6cd0a3a14123dac60f0f3f206428e883e8c1f056c1008273000a06ec3cf85cf0c1e1e0e1f487798af615d413e8245044a13f42af460f84e61e7c3bc84310b9e001426d873906f20d443c1860f06e51ece32d81a71b791e7e1c18273000a06ec03b89430f7212ec0e9809f03420a940da82b90f2b096c368477984e600140dd8383106e173c3d88285054a1e543cf81e303a607341a881a7036a0ae43bc83e90fbd1de61608265087e05f4104871184a205ea37cc1a70a810ece37486bb030a019c0d983b289270864249469f8a3a348a337c6f31aa1183e1d1869e8c1b15ec2ba82190b1a081442a858a8abf00143d881bb0b9e0a942bd823d0572152e0e5867a8757173c2a0427384e60eac3d983f50a960d4419a86850d4e0f54218807f18a1152e03f8c44875709cc2a585210abe09cc1d5860d04e6020403f85130a3e1c44337881c8757157c13983ab0c1b147c3be43ab875616c610d83f50c761aac344884c8abf157c2d882730a321cea2d8c27301021464289807f09be19bc623455f87560fd410d82c1087a370c21f82070b6215263eb86a1105e0cdc19a834f09210c961fa821b06491246001821b0c7617c40b18097013205f402280d9005e27ba1d9c1eb05710eae13985190a9d0e0e1f9821d064b18ec1604273870609cc04083250a3a34b2192c383051209cc1d5851d0f6a0fd46518d7b08620f54355843f150a0c9410343ab87060a241d583f50436081c331833b1b4a21321d5c38304e614743da438384e60e0c1d58cd50a3633da1d5c27307061edc1fa83b318c6292c001818502e233a410c8abd06a20eac6c843b387ea09cc0408cb904360b0421e8d9115790e0e04080ed04e615241c183b3092219bc30787d2876709cc07680810766001440f80ed010209cc08f855f163a2dec33783bc8abf0e6413980ed010200140e9809f07461b240d082b505ee069c0f5805b00ca01c402381850c1a329c64b8d7f06a219f21c1c7b50ef2144433783828a93020407682730df21f1c403809f0a920a14324855f10d1201e5bd851b16bd1f1e03b87b50a362f7237cc6f904e6020400280770f8e0fd41608dc3087e1f6c5a147c784e62be237cc0ed0102152437c864b07ea1cc237cc27301da020400281d3013e152436482b505ee19144238843018235fc1a883990cf9152600285488c1f145434a44919946146c64343b3955619bc56d851115c10e0e03b8bf685831a24355800502fd09ce28c827308ce020429a83f50fae1a84417833506a2348a139c52105820a3423380030a32144c30783f50fae0a3c35286a1043237a44178dad066a0d441398c5f100e33aa139c5190c1e0fd423387d70d4220bc19a8351051a020419b83b306f21a946f48dad0116144c28f82c101da00141e8832f1a9a207c1ba84c704e6122424884f1094e12a421b880908620e0a307c5130a320b0407680810df21daa160c7c70a4214643b587c70a32119c002883f08620f6416086a104a2361c3b181d302f6183c0d0480995b219bc55445ad8b5a16a237cc4bd0cde205a2a4c09f03a61b240d082b5034e15240f5469f858e14ea337c0050de606e440445a5851a36b2294c9bf1a961bcc63f4273894609cc20f438391521e4c08f852907061a7c37c80530b4a16ac455814b10c1152e33785190a950b0e161860290df173c29d486d990e1464641486990d2345428c8d0e90d71f3428f8c4e8e9b2cfc585874d151921a628d851f1a59219e2e788658fe216e434e83130279218e291851b1965217e03b893690bb020469445078102141a0e6c1a1039a1a723e2c5cf0f89216e22e8dac90b30fe42aa48578b661502428c51b0a46336a427c07f186d212e03f8c18908f01dc5f74305860a09b2422c5230a361daa421c077180120fe03b8bfa8bd70cbc00285cf0f620a143e282190bd618ba41dcdc10a811ec600287b103491f162bd857706161f1241cc3f3043a155431d86d48afb17542be483780ee2ffa41ac077172520ce6e2854c8c5f173c31787f0903f0fd41b9837706f2117440f48318b9e15ea416c815128e1bca415c07715e120a603f8c12904b334c411c51d1aad1d863b08ccc90431e8428e870c903f36dc3eb481d80fe30c240dc07f1829206603b8bb6902f01dc5f8481580ee2fd2363c0050de61b1c28082c6902701fc624481180ee2f522d6c50b0b5a1bcc0dc883512791b1e19786f303721b1a405c4870081202618a831d056a068a363c4f70a021b1a328c0030de606e418e83230ca1201e0b981b9156920164028ce10a32336a402c5210a3a3592400cd670a32358a3fec5210a3a35d23eaccd50a32333a3e9c7d30a3e146c6ba47d39aa614646a747d1843a)) (q (ReplayFast.packedGroup 6 0x310a0e6c15b00da1474160415b81e60fd40ad806d10961384414415b81e609cc036815b000a0fd40458201061210c4270852f06f21d3c0e685c486130c2428882c08613204c10081cc858301fc626415b81e60fd4036830902b603cc1fa821b0582370c21f869282b703cc1fa806d02b60c263c284e10ac1056e13980f307ea01b4002821b05820c9440f8dc3087e17c40b18205040e05f40d38251050a1cec0bd851109a61aa440d85bf06d214fa079c06d01e61bac28e854e81e701b4079855b0a22153a079c06d04e603cc0dc86f302ca01dc49a40f384e600140dd806d040215bc1c185650b9e1e342a8878309c101b6040815b01e60fd403685111a4613843e1415b80da03cc288853481e701b40ad80f30a4614743d1415b8102056c07983f500da001440f83990a3a1a7c1a883350d0635fc33e8d2a82b703cc036851d0a6903ce040806d02b61eec07983ea82b7020403683d301e6056c1f783f506120cdc19a837d06a218f21f7c9970de634321e9c0f307a603cc040806d0f760fae1fa8cab06120cdc1be8aac87a7020403683d31a1a146c69343d387de0fd403683eb07de0fd4139806d000a124421883d50e721a841a88d8707a62ce2248c27300da00143de84650fae1a845a08d8707a50fbe036872b0a3614d2079c08101e601b43dd83f5196e138465740f3810203cc139806d02b6022c0e683f507dd07360dc86f30ca20c9c2e7869c82b7141c42f86f281e7020403680f30f760fd46588c53196e0b04218843d0f6e32d41108d91155903ce04080f307ea01b439881cd0c960fac0ad83ef90ba138469043eb98da1384634415b84e60fd4036800507a6056c5a084310f6d0f4e0dd81e303a6027c0d082a5034e06d40af82b902fa0cc612d817a839b1aac34483d282b710f43a640f384e601b400285070f4a06ec218853706a21ce41f485bb0b9e1ec42bd8575055609f442f855f048901b60e683f501e601b40ad84f50a2a2b3c2708aca82b701b40e683f502b6148c19884e110450cc628e8d4c82b707341fa80f300da056c0e683f506120cdc19a837d06a2146c56a415b82b6334c15fc4e11995056e0ad852909c2271c337406d839a03cc03683f509ea0afc2708632857f144456f406d86c2073404583f5057e0a240368273000a0f4419787310cc61474103821906621f146b984e11ad10cc66bb84e11ad50afe0e683f506620afc67784e119c50afe0e683f5000a0afc21884e10a5e0f545698b6b06f21a9404f83751bd20a1442d42bf800a000c0798b73057e29f2198c005039a09cc40f83990402022c07983f506620fac21884e10a5e0f544c38b2706f21a8c1d283a306ea35fc520846f0cfa0aec1a780e90c290fae0018ce706a20cd4344843d149206140b882191b222aea198c0050e2e19440dc81e78b9e14f2079c33103ce03cc1f585230a3a320a1f5c33103ce03cc0e683f518ae0c2419a835118b50cc60f380f3039a0fd419884e118c214746504331839a0fd400281e701e60cc4144851d192a10c429783d506f21a941ba8de908ba0d8e6d68aa68663079c62d80f381e607341fa83310862209418488488663073410d833107ea14bc1ea87390d421aac1a7861f087e1104248433187ea192c324841d1b4a198404c87eb0fad03ce0e6821b07ea1cc4160864b0cc610f41038099051203cc2a441e7839a0fd41b184310a5e13840f3833118fe146c1be8aa686c7079c19881cd07ea3214184833506a232520f3c33104e607341fa800503ce10c4270852f07aa0de435286a106ea37a430f845d06c60fac5528511154d0fae1c08dad162a0a1404f4363954636446d6821f050a1ec404f8b1883cf0cc40f38005039a09cc40f836106620f4404583f50a4a2c6c04f83a5050a01b42f58ca4866316c40e642878cc61f6a0f3cc9b0a2232820e6c1cd03ce21120e6c1e7039a20820f3c1e7039a0cc41b185150a360a1a1b1c003000a1c1c27083f30d22154c1d986c709b62042198c1e70862073419884c10d461a846bf882f0a36130c1a882e906c619f2198c20104e6001434387070f4220e427085110d220fa440881bb0b9e1de2143c6c7102d094e3d085111021079e0e6883f0a361e420e6c4bb050e000c0e6855303ce094c13985170a3a130c40b84e10b9e0fa42ba82250662116c30a878084a709cc2ae84310b46000c2d785530ed61c4428885cf09c20fa41f783eb0c1a15d4129862889c30d4425fc4310e7112ee0f381cd0976147421884c3097e141225dc4310d9a12fc2d74287839a0a1c41a851d0979079e3cf81cd800600140e684bb03ce154c1d984db8a221e020f3c1cd050e079a25dc1cd0b0e10c414381e70f6a12ec25fc3f307aa1af435044bb800600143dc84bb057f074c0c283b30eda05ea0f3c511097907360e682870d1a000c00281e70aa60ecc25f41e78b0e073421884e107e60f54350882f0c46142a0e6c2730b0e0a1c00284db0aba173c3d882a50b5a0d440e681b903ce1a720e6c2730b9e10c400282bf03c6074c0e6860f07d21ce226dc2730b0e10c41438201000a15b41f984db07aa0de43508375105e188c2d481b910ae068a2c3c2870b0e14943c48077105915b62b680770ca10a1e2ef82870a2e14443b54287850e177c090851d102d1c4628e85fd8a2204822efc2870bbe17f438887630a22) (ReplayFast.packedGroup 6 0x108c2a946bb810a08543ee801a82930dcc1b8803b0291196622586588b7f0a8c2df82ff042d093615a824d05ea0682359c4070afd1a7e29d87f50a7d01ce1a4807306811a4e22582ba85a30b5415c41c585a20ae415281c48d2310340f2414989960522346c7e701851a1e16782f5057119be2eb87f9065a0c9a335c4830e0119661e0835c8b5b0f142d64651806a05140a08059034a1b2415a464f87820aea326ca3114aa087454044d189a2033a31ec64d02c50bf617e81488ae315c46388c8f07f22e62248c491197a0fdc5d446178c2e330a319c21b17c518a65ec821b1a21188e311821b04423492311cbeb043a2f02307c2d105620c4c0e0460d80fa1826008840b008102be2408e13015e13922ffc14101a1135e26b83048beb16ac06d45f3830e062415c45eb8bd6295c1108a0c8bd7087410d8a148bcb102402045c980f6085a18cc31904f202ca2e2c449086d010602083e28203001402f40418082040225dc0410975104602084108847010421144d38082134a166c0410599157e020855e891b010424644638082118a2d5c0410de50b8e02082e28b4b01043fd410980820422280c0410e3106fe02081be89fb01043b241d58082075227bc0410d89088e02082228037010400d4475808211d214ec0410539009602080248137010404d432d80820cb2277c0411c090c3e020830e8577010415d42b980820ae21f5c00106e50f7e0fc86ec86cb00dc10141438066050c2f2433f82820dac13ac0d104ea03aa191c38b0bae00041a2431d801a0fea18ac6cb08fa00141bb41e38d7e0faa0e1c00307be0d220bbc009016905660dc816e82af0aac10b41558556165a0a9c5150fa5010e1fa87388083070c0a9804302b201040ce891a808305dc2f5815700820c7418a81e302aa070c158415582a6055430641e38386010c48d41778386055c020815302aa0c7418a82b106ca18220abc1c30086078c0ab89950086266403685c882af078c02188db09fa13bc0ac815302ae003401481770cd5078e021897d0086148c290899708fa26a2030c21b1b21010e19f850109fa0c8c1ac85c50b4a16ac27b88d103c601841c98043119916962fa8083067e0fec468433f8bea020c0ac815302ae0004067833f082f05e402d433f82a6055c2fa8083019e094446887a9001600240be833e808705640aa80430f161c7401f8802864717d4041815902a6055c19180cf001a05dc0144365863a0c5401d803d05610cfe48789170c1e0d92191c32309fa14041ae43238bea020c100815902a6055c191800101a200ac468800102b2054c18e83150066067415885f3068d0c9e1c58344864717fc2fa80830402054c18e831502ae033c0038251001a004c00884170646198c1938041056204a419f83e4864f10b422e847d11b2235446685a511d50c8e1028209050a010423e83230436252c146893486470c8c18e8327062a25e4146894c882f105c468460f921e086c48b45ff840217d42ff815302aa020c089847f0c9e05640ce89310a3e247a2fac4fd09de05640a98157086e03542e4800502ee05e43d487988b9313f427781530b9101862fa84ef02b2054c28081570c1e00141d3806102f2033a307c4170be9183601981128beb17d435d88d08b5716ac46e460980fe044a2f5c0830bd517fe0a98155063a0c54043864f0d6517ae277831d09ee0c54040807f0bd517d618e8327038117ce1ed80408bd70ac440545df9c120fe42ff45c982ae17222e2c15902ae00aa2d5c35111c1105e277815902a614041d3805c8823104420b82ba8ad71a24342843f075e081c2d5856a8b77060c11385bb02e10ade0bb821282d705ac15b846d095a154a09ec26d027a133c049444f889e11541f145bb8006084a2d8c35906ba00341a445af88960d622d6c1fb00e90bf617e80d28b530b6c0cb45878102034a2b7c5cf0aed15b600282148acb0024304411583ea17ca057c20b0126154c05780cd0229118e138846289470fdc3608d90891b09c425b848d1bb107862e787f10b721324251848683630fdc3098e091b2202642b581e1059606c432c80528267002407081e8816702cc05c84af0265158601e829f03a206922afc03d0e31156e21a83e68aa702241f244238616108a2a8c0010341152601e81a08a6b14d4078453784ae020407a825904f6033a29ac489094a1b6a0d9c18103650f3e1e78306896b12d4099452b84be05ea0d9c1b303961c7a294c45703b9142e2bd857508ae141e13e82248a0b14fc29d84f585be12b40cb44db88120f8a166c2cd06e9108e2248422820304041a344d38fe638141bb44c384e209dc2bb4101869204041f244bb868e0d1422486e689230fcc3a9444583562ae21f7c4d507590b0e16183248487090c0b840ab815612ca1f5c35f0ec10f4e1b0886a84ab0c8412a43838a2e1ff21afc5150ea10cde01d874e864b00ec2fa430985a20ac2160c5cf0b6d09ce2888b2882b70fcc0ad41cd801204fa0bfc2050a56198c0d3833b1075056e01e821d06be03ce355868902fd01b607981cd07ea01b413984e10a36056a139c0f300da146c16040f3839a0fd4079806d0ef6138442741cd80da03cc340851b0a9d056e03f8c4281e701b4079844507ea1e3c218873906a2020439340f382b603cc1fa827300da001428e81cd0862138429783790e9e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc014804d03e2037a0b5c08902d60b6c15341198006000415684e5066e120c05581188657061c363430989ee0a7c04f43058076021c1714303835e111217fc2190b9a090a105c2cf0416377a168c2f505a10be613c868683db0b7c29c81ec803709ec00d4259854e084c12b82b883f307e415c822904b2084a177c3a505750b2e30985470ac50b2610d8668858311ac15d429d87d200fc24842638aee15ec22985fa83c3078401f408d84c602320a5c55d02950a5603f833e828713ac0a1427d8d5e138a135c081052909060438592845f01f4360401d810a0072106c07f0bfd054e1b0815283ff0f042d741f980f608ba0f2c2d50e31076e253846081eb020412f80d2815303d405480ce835b16fc3e041ab84362c5a0a7c1ad035206ac549414d835206bc594414b8e3a0fdc1fc8d0080d307fc1e7403f8b9e20c401f857504fa01a40fc830709f20892098c30305ea16e2092c4cf05f1043e16084cf0c5d041e2de84c90b7102d61df83a909de0b02047c2f5003501a62e788310aea09f411282830ad213a4034830504da0bfc06a40699062173c2ba827d007e14ec2b4822509e213a42dc82c10a1602d4141808f062606f40da81f503ee0c24018815d046e08342438d9f06da01a2047c8310b9e15d413e803f0ad216e414182d7011d03fe560811f177d02d616085cf0b7220c401f82d70aea09f424182ad01fe13c427c839280a707e4183403f9062173c2ba827d044a0eac05a82c11062173c2dc82cf0a7a0f2401f8005041a043c385403f8b9e15d422b845b09d20eac05a82c1094a16e401f83d10a7a20c402982370fc60ab4151848704620e2c1b681fd03fe00c4034c015000d014e2e7857508ae0eac05a82c1106216e4167803f04fa01a4000805301ff0414195824480a70eac25285cf0a7a0f24029406989d2129416783d10a7a0f2413e8069048a05bc0fe829d1b3a121a034c45b094a01a42fc40b58b9e15d40a583ab0b9e14f41e486730c5d01a623d81070576116c05a403f8b9e21942e78575050600fc4188237059e173c2ba853d075609f424e83c9094a01a408781070d621be2034c70b000200142fc403f9062173c2ba853d007e10a41d583c90a0e1294034820b041a03fc214858681ff116c06b84cb057501a61d588310b9e15d429e8507059e09f412282410e2a01a2047c2b908c60bdc06a4069894a0f2418381fd02de0004029c39309061c2a01fc5cf0aea20c413e82251062173c2ba81e50a0e173c2ba844d08ae116c21c83ab094a14f41e485250aba168c0a585b902620c1c0ed81fd03e607fc029849b00d2203c3a187e90e461e6c135803f0592023c33b40698bda117c37a86f70df60ee407f83fd00d21cbc3b3875f0ede053c165826b024a0bbc3ce4069811e1cf439b8703007e0eec034405391520534455880d0fca209c3a087930bda0b2c13582ef0bb6014a283c27d093b0894274862e848320c42e785070ae9079635d8831046e09041d585cf0a7a0f242ba862f094a0aec22b844d020a07940a585b90df2121c1b6870a8937127424d879a8e170c1c18982c705611be625284830725052e0a588668d770eac2e7853d079215d4339c4e90e3d182603d86088b93055424682e4854300e4154819b0d76068a14ac25f0066050429b82950b920a8415c86c7039e07ec02d429582560a540884231845608c415c45cb8902179c27282ad0b9519b623e8370835b2a240d68b1486a70a2410e83531b0918661c588fd064d0e861c585d704060e82208c6730df219b21d0c3a10c320f04208466d8cda38222f2c2a5057115b6155856d1bb10f7e2e7834507560f7c29d402b81c200aa0a8c0050002179209dc0390276001a015c001005505360a8814d0e151c7e1128321060d0a0e22d82830449185e52f8a1307f22a02248c4910c2e337238ecbbf178e0fcc5dd409d8002027413d82448e3316cc39240ab85b202aa36ac43d0da91c5e1c282ba8e230d4436145298a521f640ee404386a2010a0b3c45302ce17ec10945d58baa15d2383c40907c90d961b280370b4a0e8c2eb422f845e0a9a380c03705c51bce20382ba8ce70fdc110867281230244231413d827a16da375c083086603a406946e78d1a042c16980c8896b01dc008864301c213443ae8346818f002407080b9048208f405a8643019e001c32b80c7096a15d2370c23704251b361f984e0846708cc18f465f9bd2197c10345bb84ae16ea310c2b9037e1b82231c2cf08c50ea626383bf057504860f78321062613da024c04906be3332024c08319b201b465f8081196201dc090881b000600141f486cd19da087c185811708420d1422a8379156e047c6c8862107520124032802b14851b360418cd900da32fc00180050d9a01ac2d2847706ee0e9459446cd810633640408cb10242206c1f48cf10e8e0a3423386a51bd236b455b46c7839e05ea362c2ab09fb085427e82168d83101417845ad8236044c16984b28b2700ec23f82cc89fb09c430d861d0e1e006a121c20b0b2503f60078242818f03f406380b480c7016c2d68062895300240708358879b00f41714359805e00a41e68358848f038400483e507c602e405a843505b212a4123827909f9125624a80b8827700e42f3848102ca0abc09d81188d7f0c6c19082468d7b0e040d781de8bf317e405a44238126) (q (ReplayFast.packedGroup 6 0x16fc09e43b587e633ca07ccdeb01f10a1e325828686df00dc1d083ce85cb0d9401f42db9b8603ca165c75d00610a9e006866e81a313a4068425781060f32049c47d0126154c224842300020e2c222845e83e305e40e882310421077e01181df04ae08541658c091842148c60b82a7189a153c10d863b0d56167c3ff83e903e10b2e0cf8215187909be20d803e84af067c01182151886148c60b8c3d189a10c45108b05006a04fc02b800d1716010c61442158a36008a0efc2e90429067e0cf83d3004506d618f84930a55067e011821505960b6c0cf83d10a3630a4510800d160a09bc09f419f87a2067c28d826e833f067c0da83510a362c145108a9d03a600d41be81a100ae069c5c5821b03bd06d628d8c20833f0aac044815505ca379c0bc8257033e0ee415c81b5054d0bfe206803e85b70b6c01142e985560cf216dc51b18850b2e28d8c088593020c1fc4215842a008a082c00d099503960088105083601dc05c8349078e0d7427880e50bf101460288156854f146c28a8c468457086c10242158a36148c60b41f1807e312a07ac0e10bf1031e1be82e880a30aac2468214804707c40118c0301ea30d40638251186e05e46178c33086214743e68051181e1b5c36f837b087e13ec60d82ff0ad9031e60180f5186a031c01183d1186e30cc2188511143e30c4006838f054e05f4165822b17050a9e619851d181e05ec0e98afe81eb0b6c0638c371806008c1e88c3301ea144460d8c31007e07841f4841b050a167c5c182c90d55031e0118c27186e031c128836f186a10c41538c2e86df30dc6138c2f1866008c28887cd186213841b6c3e9007d031e0638c268697033c2f480d285b71f3461940c78046031c61a839306a230ba063c023086201b46178043170613841f480c7143d08ae34080e10c8613443ae84ba81bf379c06f41dd8462085205cc00d01c201dc20d83491b9e02e416c843a8213042414f836c824f086c1fa873e81eb008c1e887cd0a2214746188c0f05560782011c023143e30b40418aff0fc2134c6194023980630dc07a8127184e0b6c61a8a1f185e163c10e8201004630b42848b830496077421c854d069619741bf86d90a1a16242a28c3283bb020c12886eb01ae077441e858509ae2102093cc3701ea08046018023185a0cbc50f8c2f06a2049c61a821d0a0e05f40ae825104b608ac5c188330e2108ae041800909520384202849482bb020c32186eb0769049e0118c2d0d222e0c10d808307c60fa419a8689087a10fc04b868f040903d66018023185a306c38d815d0456287c1b78c27081603d412f831f01ce049a1b7cc37045630d46168023183605741f48c2f06a20cd434283af0aaa086418f422b9836097c38d8c2d0046136c6138c1b02ba0fa41868597185e086411583510cce05f40bd86870d8e2bfa011c02303e3287c00581851866144428e8c3102b2303a011cc03185e07c42148c37004630d402886df087e0dbc27d8c1a86df10a40f88c3700a21b5c1bd8c2d094e13ba011c409186e30bc0f88429185a0cbc1a88a1f004630d402886dd0dae0cec1b787110a1e2e0c0be84330951008e2858c1b180630b4011821b010610d424540239806287c6168b830d6a008c2068009098a122c10c85a08a17097c27741f1985a09440f88a1f00160614033817b1866020c003819909a507c60f88c27143e00346168083086a01046198475071e144461845098106102c1234409984e0b6e6168409143e0034041804083e3300c12884ef183630b41978c2f06a230dc0f88c35043a10cc50f850702fa12a45c182db0d85141e28787ef02c107c6616825109de306c0418435143e122c10c821b170610340f8448b985e30b41a88c330a0e30c4245863f0c5e1f32245c5a707ca00fc24545078d7a2a6a047c18500ce023c0bd44ef985a30cc28c8c3902aa134e28e8c0e8997054429344a7986e30cc28e87cd181e0bfc172448b894e122a1aac2390ddd0d0e006847708de0d541a181231b390d561ab835489930cac2f9800d000e0ae40bd827b00990e5e1ba87f309610e561cb8395081210042698590894b184435543cb898a1a4a0d5c1ab15e50bf616782b285c30d4452f40d185fa0342046c20705c202321e1c3c307960c8a24ec4090b0200941a0449b851a081a058cd9f0ff202c429f42d785ae093c19081c685df0e8c17741e58252079430d40b185be02c2173c7ed06460b9a203c46b0d650cb636d832d02510b0620382c105760dd4222800507cd09d613a80d6890f022427e447b88020b0223ac4490de511b627b81a10d9211a618981c688c307d428441258b7a04942db435586aa0aea22fc44d080e19b4327834488b70f746c0444d87121c5a222c4c5099a0dc21f5c34106920f041f5438f871e0d546e5443988d21532210c409007d0ff61c8840708da15fa1fcc2bb08ea156a1c6c217059e084a160c47305810cce1c683870575053e08f804b80960cca0a6c14f1516053458441818302060c15c43cf806e0e2c30c87f9069237f41b284208793020436243bb81121c020a9c1530fa6144c34a43b985260b5c0cf43ab83960a4c15c43a987e60af427f405d899a01720bbc0e102ed0e4e1f984be86db0a4c01a867b05710cfe38882db8cea2162153c4ff0e66014212cc51d156d07c600485a081bf08c412c404d8002) (ReplayFast.packedGroup 6 0x14463a82c9006a3724518405185e6014425480810902146c6334481893a2c2c07cc0cb0591014617982c901f231942408b0d18de014428f8c7a890303e458680f905920bcc632846d8ac2074c12f85490a560c3c109410988da027c0e981090a5609e415b446d83a614ac15b827908d90bce16482f30902143428c8c7b09a22c342988a2689a3032c586448189020b24208851b09a2132c5148531813e074c1528795079d134628d85111901120624082f286af0d5c20a4481893a0b2406585111629032e00281d30a9208d4364805b038e0484065817a820300140e9823500b6194408040b18bae080c05883c307590bce16482f301f231c426884810a1b146c6374481961a289c04f82a5050a00f40e986c9014a17cc5ca817b04a2096c04885311b360f3c63b845d072e098a07cc2c905e603e424080350997146c58744819b920f7e28d8a2881f30f7c01e8dc91b6628ac51a843113ea28244f6809f023e0a14240845d01f20f62240c03d0ff2100e2888a2e87bf00f46e481ed14310bce1798332867301541d2836a85e70b2419c82f285f3146c63e42f385f2003409f82f286730b2401e8dc90a3228da179c3df161d0b2602e808300ba0a54179829500ba147416442f398ea01b464642c998aa01b462c405d8a1a0b2462f805d162e1c0419c42f189961202164c51d00ba1434164870116110b4e20182f0821f0f9c1f2810f024a12b4213410b81860504085868d05a60acc00a82f30142033a29dc47f015b02b41f244ab8956326202ec05d191a0a5463a8c5f0a1a145c64c84ab1942138464944ab87d20fcc255450384be00dc1fd832b002e0514118405d80ba147462c405d8a360172118c231042513ae0a0801680bb13ac28e8c5718c20a5462a805d172600241fd8b0880bb0fd42708c5a802f033c06b80e9002e017421b44eb94621474511436b8282170c1b544d198e210c463c43398a46320a14ac339052a320c2918c5e88f7041418f825f071a1824127831106421b4426481d88543097c07082a10c8613442e243df8a3e2c721c8c26b04be05041b585370bb90ce614a851d0593146c62b402d801a00b401f40f5872203d2016c3df05920ce4016869685f328dc28f8a28852b0a5462f851719320be42938a3085f30a5462f851705f10a5614a853b08f60b061c586310a0608dc00084eb058111ee2938551038705441c585d70ff202c40e183c308f60d0432c83e28a770a5424e851d0a75154601b89f4882b00dc17783768233103c20a85a505de046214ac51d0aa109d60a08275052a0e9421b4295852a050c21b45518a2231722a7c03b0ff202c423883c305ce014c18d8197080d151601d83d28a8337244fa42f999320be424ec003000a0dbc33742f994620c7458b41518716054417c849c8a772c2418e8a228a4f0e2c006838f046e0d22039c38b0ff2080c24484f109e60c2c039450d8a1a328c28e8c628a1b148428c8c5e8a1700f405883c3058d127624e85d68667146463d410d8bc6043216fc03705de0ccc1b9429997f22ff401f8bf082270b7c29d40c985320324089407980f236ca1dcc3f5077107560ea84a6876f0edc5ac41cd972e073458745098a361454693448d807e12340f044ef8a3e146c6b244e58a3614546af44db94d214645374411882221b2240c5d90902179c21385d10249062e0c58dcc89a7148469f44cf8a223432265c5d90902043a25ac4b50faa14746ac44c588fe00ec211449b8436126a25dc43f0c0912d629087d482e706e42a88158822b05c408a817288bf148c28d851f19ed0a4e1b082928823146c200c51f19450a4e28f8806845b06cc15c822d0526160a1a2c5150a362dc2160c40108bd08de20082c082970cbc0a5407b80f608da0f8c1cb03e10cb6196834487d70e2c28240b1871602c218cc27f06310f3e01a83ce8083020c0204385870a0faa1d5c1d107550b9e37682e683f302040fc44078716150217cc389080d07be0f782f885f70fdc20842a184be12d2123c077048d02a603b80a88337007415082fb033512be0d48d8c895700fc64f44a98102319203ec07d00ad04ee043813a894f00d40d244058902179c056c0ad0809124e03b8bcc891b0fa43d7448b86da2a0223ac0e1001212a42ac84f10896114410685f8855b0fa415644498066372221dc3e907ee00fc699443980ae293a21ac5230a36330220dc0810e59103628d851514f5102e6a885111aad052e38e814b07ea3472204c1110eee3842056c0c3015a1a32202c68d095e1b9a1beca690a22299a164c1e10c1e079a157c37d1b75014601a8050855b290c01f8a4684db173c1578603020e16e4098826c82d70f7402341318b9e04c2057c4810b96139470982ad015e16f4138824f0ba605aa020c00d071e0ff40208401059102ce18d86bf016508de11b86e10b9e098a1f0c36d169904f61fa83f317b1009623e8005000618c41bb813d07120f84012834687f313341d64315862a19b421984350665046623b8376810b00ec042811887a701fc6e441ed83da0cda08cc119000d07b6301816503da19aa1e7c1bb0572075433d43c78716175c3fc85b30fda14ea1dccb9d07d200fc2b8439580f61b12194c3f5065203ca09ec38509560e2c23e83b9000a0e52049c47d0112024c383813c877311f438386cb08ea133c2c8413d82d6))) (q (ReplayFast.packedGroup 6 0x154085406980d20324145805580aa0fec004812b01f2044407c83fb0012292c1fd8009023504ae1fd8055001201a402d810c82371474542410d821a04462908519148904361648a84821703e41454079842a313a034c05504d601e403440f789de352428c8d4480d3201402a803300ae01a452a80690a32296a050c5190a3a32e2034c06900f300cc0aa805480d300cc02a8057021601a40a1805506d601e408d848509e6043203cc26104b6050422e803300f20fec1228285022204ac05082b9041a073c21480f703ee0f641cc813506a212e2122c2511b3610c4122410b80aa00cc03c810a80d300cc02a806902ab015c0aa411b8942046a0a1c4c7028509de140827702f501a602a803300ae0be202ac06900aa03e601a81d30a560adc13c830880ab01a402a80c9827e006601a81d30032027a02ac06901f2015202dc03503a60fec30d80198d920ad4188831303d60bdc00c4055806a074c02a81410942016c1e283a7098e0322197c49b0c0e36b217ec759199101a6034828b88be12d213ac215182d07f6218804280d301a4402412783522b42034c069024e07f4122ccf50a4235ea0fec431026a07dc02181fc824f01a409385190a3a33f2093c431024d01a6034803700e6044e081807480d3044c03441fd976614845fe41f799ca14846b741278a3214745dc8ce90086331a089c03707f6097c0a08017072101d61c1832f19d501a603a8141024e00dc1fd801503fa13ac130817903ee03dc02d836900d2044c17e413589a63302093c03708920e2c2eb854f026a0d9413a8457048901d603a810506c60fec00a812705150d8e03a844906c50cbe1c1851319ed049e199803707f6050427581fd04a21174093428b9a5a144c6934127865e0dd421881271b362ecc1458bfc86eb330428b8d3886c70e0c522433399b6145c6af432f99ea145c6b942fd82f214fc034805a85f31464164c51d149509162bc85d5048a0c44138827903ee01640bd4275881e0d0209ac037026a0e94177844d0f9504d601b8143089a0dca03ac105006e0fec0a081fd08ba11e42388075063a13ac12d826103ee040c16f80e9026a083421485c50cae15f413a83d9100909d6350851d0a32124465c8627198e33a41ad8cfa80eb00dc0a081fd08f20dac130827503ee0e8c18d8075082d09d608684f904e90ace1a88a6483fb16b41ba41f78566102209ac13505fa04420f3c279031e0c3c12781fd03cd07d602c85ac830f00e417c4155828201c208dc4c70909032601c80c90235043608680f68213097c0aa4105820a014405682c903361d2c044825f0a6e165c1c6829f02120ae40c389f4821314ac29b83aa820b014405682c9011200d4084401d8c12022418f825f0b2e00741c68749073e14dc0678433049e041407540ad815a2c5c05682c903ea073464181d3013e0a9428a8c99079e1e5451841f5839a1042037c14100de01c20e6c0510592095c0288083015a2c5c164803d00a2027c0e9814f04821b241998362815b146c0288083015a07dc02882c9079a2c3c09d83cd042a00d40e98c7f03420d440d38a29039a14c454f811f19020e0402540ad80a2020c0fa851b065d01be02a8141015a131c0ce806f074d0cbe1648035065e015c51482c900a214ec1b1c03503a6027c03886c9028a0ad2197c4d9059200d4028800703ee0cbc0e9809f0d9200542088333806a14ec16682b508d611cc38786eb05bd0bce04183fa83ef0b2402882f303ee0ccc6378b0d144e14c428a8c7286670f4438983cc83ef0bcc28d82c900a2009458782c900a2009401a81f6804b00941e642f38a360bca038c0c1033a0f1403842f385e60ccc6378b0f059200d40fb80508673054405843338592014419c833285a70b34235847305a60b7a19cc1510a150bce1798b0f161a0144164803d0106150217cc08708fe007c3f983ad099a0f9a179c2c9006a01440a78c6f03ef020c6e48a28829f00d404f81d30a921b241208469056901460a78ca105e6053c64681f71906014464984e10a2a12aa179c14f03ee100464141f7829e32840a78051191a0b24036803d1926138451883f500ae2e7a0a7c1f700a2053c03682f883ef01440a782c900da07dc28c8c9083ef01b4588806d145614c4065414f83ee053c16482e9082107de0a781f705921b140fa41f7829e11b4164414f829e2c440a78051059207dc2658511007a0cbc58d89f500ae2c4c1dc84e083ef053c0fac5191639053e0fa82c900a207dc17c803503da30140e985491912069c1a88a2b00ae14c45508b9919160e040a741f783ea0b2407c82f883eb07d40fb82c9006a074c04f81a10d920a941ef82358a6217cc33f817b00be06740a380c5074e0f0401841f7882207d616481f501f22894298851118d505a60a386510a6a05a20fac2c903ea03e42888c9b0a6228d20fac2c900a210c40e98549013e0a1401a86c9065e03e415281f50a6217cc11a81c70d8e067412884d71b3611741cb85b683eb28b427083e907e628cc01f840281f300d40e986c90a92027c07c870f04b60ad415c814103ee067207cc03503a61b242a4809f07f60ce40bd82b503ea0c4417b8017031d01460288b1700a203e464682f31942137c25e82c90862320c26086a51bd211940e984a7050a0d8a07cc051162e0bcc0288c75093a03e2179c051162e) (q (ReplayFast.packedGroup 6 0x14cc016c119008a0144024806d005a330428d8cba805b00b4422870c805b00840f1810301da086c016851b08ca123467984a3157100b607685250b46334c218802d0ac61a8430f8d8706f606c2016ccd1005a28f2024c04500420464028806d00923314085807f181a01b4367808b04360a742cf86a10c3e3644557410b80da17ba024c02100a2000c1b780490bfa1daa024c1fd043601242888cf515720c0c21881630c960f746d2810b1b010126001804902460d241c48193148507f640d85110e75046608c804500a208340fe806d0a46147469841fd804207f407682890a46209428e84310f42086c10386631b4a158c534802d1aa9041e01f85cf020e1692106c11903c507f603f81de82330114010805100da046424e851d1a7a07f469d806d092601fc3ff8c2909761aaa0fec06d093a34f40018005023a00fc5e683e90616167c20f86a108a2115452f8d870f7e00ba08cc06d0bde046428e851700d235c456b821d0352058c325881703ef36943ff411980060014035811902460d241c4851d0a2e29ec0c9c34306ad0266684851b1a35011604c804505fa0264022816b90a21d5a0aaccff1a2634441c983511a15026604c8863013201140a1ccab01eb14746874099808a014404c814302aa00840ef852308ca05ac28d8cf519ca33cc218858f043a0ea43788a45086a0fa41fb800d069203d45d9416b8042077c2918465007e12341f4821b032600b41378a0a82ab050c04c802102aa05ac0c983e9007e10d428d83b4832710d428d8cf509c233920b5c44902bf146c52241558a46050e04c8051008a00840a18cd302be00840aa8a3d005a332c668858f043a05ac15e859e82d700341f483f7069203d45d5415582aa057e65d815f19a20fcc15f415f807e0fa415f4155889228f20a1c04501320144010815503be0a240a188250a3a10c4698815f1aaa129427f415f807e0fa40af41438042077c1448143005a14740b4cacd095e35520aac099008a008401981550286015c09e88250a3a34c40afc4e11a9904f61f4803f027a10ec5e541558892050e28e8a688133078c022c045013203ca088c00914a103ce656851d1a3502661fd804500a2044404c800901e5047601f841308320b7c08dc47708290266046802102362eb465e829d0436335c1a883350d1210f45598d910132304408e84830d1905062f581628237008401b80c9819206a428e8ad081930504064811b0436058c325851d067634d43888d62828300fc3e2830b083e086427481630c5e19242418661040e14743ad411b8a3a2f82088c045006e3724079ca3f01e3147453840c98a3a3572029c40700a6367a04bc51119b1023624c8332808b032402283fb0202023400480f0811b025c28e808c812f2f1469181fd1a5502366578cb703fa2e9a022c05101920fec01081110236149401b8141008a00245248a4108620d4427087450559011614e80f3087a10fc0468045156902361a884e10e722edc215821b0456023404b404581e610f45d78ce7043604ac2188099008a14ba0a0c1410012147453b8a8306a213841c9848a8283149401b85a30a3a050410d83f5025603cc0c9866882832fa45fd835109c20e4c1f482988257086c1fa82db02c5046e1fd811b0256002403c412b87f600dc00a80f707ea207c0798dc3087e17c4115817d04a205ec02c801682370fec08d800900e9046e28b851d00d203dc0fe8d688223014406480210bde0fec01b8111198a10c408d80091475046e5578015053a2ea41ea821b0d421cfc30f82511b2213ac606411187f600dc28e8ac70352297c0048bcd0436150c0b182510c9213ac33084411851042e1ec837908ba1a2a080cd030a3a32a207bc735176214745f840c9806e372414a8021019203c651c851d14a903261fd8011006e372406082e50ff211741c580c90c4e03c45208a0b148e0fdc37840f199f20bec5db40c98a3a2a0417d8a12818301d403cca430a22291203ac5170a3a29ea034cd730a3a33ba02ac055188e145c60b40558a3a144460a402180aa020403480f700f201a402881d300aa001430d854900ea1b240d381010a96032407682b506221c3c0f582f7031e03040ce8021074a03c404587f701aa10dc2e2865709e215e4244880102520de42ef40f181e214643b840f180ee2f92064c0c90a3201fc61e40c980fe30fa03ac06900ea34dc28c8d3480eb01e403a806901ed01e6402806980aa020403488690192147c03c80c900a201a407880550a321e82078c28d08ce126c331842d1b4a36b41ec8431159d0326034807901da03c402880c900aa042c23280ed03a6001428d809f03421b2403b82b505ba2b845fe8311023e086c3fb877282170014085807717b9042e0e9821b05da0a140d087b3040d01e603480550216147c03c410b80fe008a081c07f04e90326034828a80f301fc03c406980aa020402a805100d201d406481d30a92069c30d80050d9201b403f82b503d605f428c8c291a7a10c40af85470f0d0326034807503a615240d3805100aa01b40028d07159201dc03f8169179e30ac0ce811f050e01940b5407580aa000c1b7810080d301540368069019201d428c8cc080eb015403480c900060dbc28c8074819301b40018cc719ee0dbc08140698a42015403680690a3a34fa034c05500060dbc1c1405580d2) (ReplayFast.packedGroup 6 0x27c142809100d3074c04f82a5079e09dc062806880e300840018005002a016421880750a62074c30181df020a00d40d081a71bb201c403b809680eb008402c853103a6041401a81a1034e027c142809100e309bc034405980da074c01080351bb2127403880210a6204140e980350342069c04f82851b1a01d408e8068802b000c00280210a620052013c1d3006a027c15286c90b9e016200ac0210006001421880270156074c01a8dd9019204fc04f82a5079e09dc00a80c500f60552064c0ab03a6180c0ef8035027e027c15283cf050a032402b86d104a208246cd866308ca369409e83d48193074c082809f054a0f3c13b80350342069c14280150122031611e856e8157074c30181df006a376408281a1034e027c1428dc91b6601a404880978282192c6d28a570982158c5de40919b1a29ac28d8a8080d3074c04f82a5079e09dc01a86c90b9e130c2bb81e702f5009e00181d3004200d46ec813f086200142a5809f078e01a40138091012e0d440218393178e002452b409783a600d46ec853114a502460e980351bb201c62988a4c804f0084001800500d200d404f81d3020a06840d382851b1a01d404884e107d214c40108003006a027c2a583c703a604fc15283cf0c061b2400a80e300e2096c069814702f610dc13c84f1004d02462988a7880eb00d404f854b078e14c45304069806a027c2a583c703a604fc15286c9023a173c02c8014800b000c00280690196102c28a851b1ae501a600280030042074c01a8dd90342069c04f82a5050a180c36481050196077c02485f302f609440348509099e343a034c4310a86366c2328252809310341be40058042000c0e980350342027c15286c90cfe067402f8147000a0e9c1e0803100d2000c0e980350d92068433f819d028e017c00283a707820efc0e9803500421b2404f82a51bb2068433f819d0062017c1cc8285020a01240e381210d8e094403a8a4f00f7146c52a40758412103432e8a5d056601d2024cdb306820fa42cf86a10d5610346c3843f141e1f6c52740318be600c4062817a800b000c00281d3006a00840d086c91bb219fc02f83a3033a135c0d3809f054a0a140828049008a16cc03485f300ae01640bd825100f634ac2888d2880f736342a185b480d32a0c2888a7c809304140e9803503421b246ec81a7063a36cc0e381210d8e094452c8543142d001600280028023096c2cd817b04f215da002c1d3006a00840d086c91bb219fc02f83a30c06027c1528399033a135c09b81a7050a10c40028069008a117423782ef002201242f980e907b200c4351834f00eb35fc33e4011820a00441ec80570d42188c6de4069820a001421881d3006a06843648dd9034e027c142831d1b66071c0a081210d8e191432482510db21984104858b0a5a163c52b400583a600d40d086c90cfe017c1d18603013e0a941cc819d09ae04dc1428005008a11742d980590092004202cc5f300ae05ec0488262809310c41ec86a30d4a35fc6f4834d01f60d4450e40458d1612c42db401194ee144453a40058862074c01a81a10d92376433f805f0746180c04f819d028e069c142831d1b6616940e3832102421b1c3fb825104c615e40f2858d06f2162c36e86df07ba10fc10489f1141a360450d4003800a000c10080110c0200440028021000628fc6f3833d063e0a5c02c402d9ac6146c6a340118006020400180050042379c19e831f052e01640784005800a020400140058006008400280111bce0cf418f829700b22922008c0050042000c008802d1bce041419e831f052e0114024805984be0cac2f982b902f609ec29b80d3028e013c165404982be28f2022c31f043210c41fd8037008a192c3248da5075e0f641ea845d07d21a2c1bb87f901560e9424881ad02ee170452385671481011601b831f04320cf40da8163039e1a1c0d385370d3a01642d983768023078c00180050022008200bccf50a2233ba008c0111bce0cf412f829700f20fec01b831d0be6015c00b84910bde05ec02c82668023140c03c4005800604140108005002201142918824808b00b421885230a3a35346aa858f14d2379c19e825f063e0a5c2648219075234c2016cde701be00fc2e7807b0636059c2bb82430656079c3634011804200dc01680110a3a35b46bb851d063e08640228d3d07e60d4431e81a915bd01161d087f9071601145fd40118a3a0fec01b8de7067a0c7c14282970022069c0d4804915ba2b543668ac680931fe42d984068023086428e81630c8a191c6bf8655032a072429582790be6063c12781fb0022017c1cc867d05c229da022c45d05f500b601b803f0b9e0474172830b083e1f1424b84550486034a002c003000a078c016802f8a2e01a2016c431063e086428b851d1ae235a42c783a914f60c742f740058006008406f825f065601d2001c02d01e600b402280510042012466d8cdf05fa000c66e80c9197a19e410e833f19ad000e001800519ae032465e8351012e047401f829d175a0c2c10d841f0cce114422a8a3f02fa00ba064c49d012d01260b580490512032428e87708193086c103865b1b0e147409381628093000c010804906de0124002864101160322024c5170ca500b6022802d009214cc08088631955012601680450092040443180f4820301b424e81008207340c28d8cfe8093)))) (q (q (ReplayFast.packedGroup 6 0x54059806f016a2c1428e8afa816b005400680b307160d241f4838f00a6170403780b5152a2cac0d4852105120d4c3d38b7b16ee02e613781aa816b0054006838b00de127405a81390a3a005400c8b2c816b00341c5834907d201bc05580b504362b942908af8816b0a3c28e8b3081670054059814d00aa02d45b88517165502d605a821d043602fc05c851d165102e628b80b9165902fe28e8ae4816b1e9c1448272816702cc5828511160502ce01e80a5001a00f4196837901b602cc54a876316e20a1c0d7845a8167003401e832d06f202b410d828707ba10742888a931b02047c0d380950a9203640e581750c6902b62888af081570e3c00683270c320e2c02980590b62174408b40a189d20eb204ecb7b0a262dc204ccb7b16b2144c3378b70812f2d4428c8b4a802b27e400a809193ee14745014071842a2c1200ac099012201c45038a03013a025c4fd815b140a144400a8a00813b00f4134407180e2026628c8a0280e3281c4f980710122025e12b89fe80e301c4048c9fd0a36280a038c03d004e280c4fd82870a2236940388a008117119c146832e80f700f430e869d05aa093203ac8590daa1d52038c38b007a1b6c094820308ba0eb41eb83e9070901be01e82a680d300ec2b2405f8a32146c537405d8a261444542405b8aee098c2298225050205ec188832103b101661c785cf00a5014628e851716e1011610f84ec80632cdc0368b32805b00fc0f083e9050a18da013c03d0651008606d81ed007a00fc3e281bb0616107c24b809d01a1006610e855d01c202cc31a817d031205841d884950c9609441f48da50b32190a00ac03d0a9600fc1f484130832099c05a87ed10dd00160018083004200640028361002a009c03d4019800a0d8400a80210032009e0e98035034a0a940d086c9046900660028015004202b40e98035034a0a1401380690032146c326402786c2000c09d819f03a600d40d2828503421b24001867f038e067409086c7026e094406685950c1500860028863002a00141b0800300ba0084202819f0a360d7c2918ce519ea2ae4020843506a2031c34186890d0a0dfc21e83af004e2ecc23a82ff02fa143c67940278436364442c83e9007e33ca010c0050042148c52240218a36001600183d1000a0084016841b000a008400a802d1a26009c0018d0b0286074c01a81a5037601a41528d11079e163c13b84391a222afc0cf8c67091e0b745de8221008900b60018005004200541e880ad005a074c01a81a500d2068414281a70062363435c4031806a363400c862900ae29aa00cc0bf003100b60018083000600140108015015a009c0cf8825005a332c0188cd1043a163c51e8ab100a232ec1a8850702fa11d45d587110e521d52028cab1033e0ff4306800d0a52092c5d5812f008b047c3ba403199960bfc210803f0b9e2eac65d83e904360d440bf863d04a228f40d3832b0d3900b628e828902d20bfc01f8bd707d2086c3e48acc804f000c20280158006020c00280210006009c00a813e804f001414580218006004400180830042009c01685210a3232ca016c0a11a59009e0e6802d0006090410e80210006009c01b82cd08d611cc16f844f045e10cc06983e304a20fa401885190a4204d45d98ce50ad61c42018c031043a331c5dc8ce90d6e1532018c51d189e0a246c681a915c100b60018083004200b400140218042000a016c02d006233ec28c8cf2806314742908d78805b00dc1694027806e37240e140218482016a00cc03503a619940b1401580de0062002c005002a078c0e98035013e068436482a50cfe067402f8147074e0f040188048802b000c008c0830e0100160a98003029e044a001c0210006074c01a809f0d92180c6ec82a5000a01440088015079e09dc013806900b2347c68b8d1d0b1e01d4045842e804f000c0e98015002200140288021006a37640d081a7013e0a1424e80710132363401640158006004400280cb00890046001800500a200840e980351bb206840d3809f054a180c364813f0022152c1e7802704ee005402c8d1f1a2e34742c7811100eb340460e812d02960b1407f879680b3074c01a81a1034e027c1428d8d0a6229ca00ac2851b9236cc1e381410c92198404c8d8d0c66081a008c00303a6008401a8dd9000a01440d086c90cfe067402f84d7002a004468d85111a3100460e980350342069c04f82851b1a01140088d610a22358a022c4e51a8a14446a1401183a600d40d081a7013e0a941d180450b6611bc177801109ee05ec12887ad04c5005600181d3006a00840d086c91bb2001402881a71b9236cc0e381210d8e0944528854317c214445ef40058042000c0e980351bb206840d3809f050a001400a805900da01d46828c791b1a01a46a04075802a000c0e98005006a152c0108dd90342069c04f8285078e01c408280751a56146c6894071804201a6298806880b3005400181d3000a008401a8dd90342069c04f82850c06009c02c810500e2077c03a8d2f1a0a344c5628465055d01d66c68d5b0a3635da038c1d3006a376401381a1034e027c142810500e214c452c40719b1a35040958a8700ae2ffa02cc1d3006a027c2a583c7054a0f3c055842904b6034c13f817a804f009c03440158006074c0108005006a376400a806d00b201c4081853103a6041401a81a1034e) (q (ReplayFast.packedGroup 6 0x5400e80af00a60054013801d098a066c595851b1645007600a8027003a0324044802f018900760158057002a009c3a5801d007100ae00a8027003a1d2c01c8043021200aa021c109164500e623e8042803b007401c80578322109201cc015004e024c02b8038803b0054013808900b6005400e802680b711ec4fb40578126015a021c043073d015e0a88339071600041a48505078608da021c553024a12b412f831f015215cc2134027802a010c0138b5316ca015c28f8b6880af097c04081570149009e013829300ad009e021802700da0054212825f02ad015e02180c9004e01b4021801504be055c2234043802a010c5b280a5010200be0cd802e80a7064406240438086009c00a80c500da014c0cd87ce80a703b4017c25f005d010e00a802700da015c28e8b790862097c19e8b6d0086280c0298af280af01b43628b2f0862097c19e8b27008627dc572805381de015a017c56109fa084c0178549061e05ea013c053004e02e2029c027002a025c5a583c900dd012e09a851d0a32331a01dc51d0a4629a2017c25f01020eac13d834a804f00bc0138425018a005402880ab093a0a82013c015004e0ba4064402f8076012c2124017805e005a025c03b002a01441c58031093a097c02d801504be0e2c6f3833d0426014c2d9804b0a55016e18f80dd06820e1422c835c80970dc4051897b0a7d00ee013803b140e147c4fe403b85d20052013c015004e012c01c40278d8a009c24e803a80a700541c5869f07861aa41b98371064605240008dfd07960e7a025c03d002a158424e80b100e6152c15481dc807700f415583951bb212dc16b8179042100c66cf83c300a5009e01e82ab03e2376200ac01502090086010851b0a462ae2010cab10a3a2b3200cc01915ae145c55c40198a22096200ac0270062005401380c8802b009c0628019004e008400a803d00fa061c01c854b00f6069c0c387cf00b62be454c8b6f0436047c1a8804b0c7a0de41f486db01060f8c266803a80b7146414681ab0f4d00ee57c8a9916de086c08f854306a2058c3d3804b04a2192c1428379083a17dc38480ce80730ef404e401980322d2c01380190131009e0138021010e2cf412b80ca804f0084013830502761092015c51b1655009e0108083002a00640108027005602b41ff835100e200ec1f483350d1210f401c82ff00b6146c54a81ab093e2bca02dca9100c22baa01cc3e9066a1a141d78689087e016c10e84fb007209441ed815c807702b401f805b043a016c01d851b16f22a54123807515e500ee548803b00ea2d7201dc24715d500e61f383e5024a0fa4382402b802a0064010825700a211f4041831505c61b2c08783f903fe0f140154027969602cc01382571641009e28e8b4a8043009c01080319686146459e40218032009c0188021002a2cf40658325066e120c1df83ef0115009e0108039002a00ec06480c7018a01a4013403b8042005401d80bf002a008401d842500720054010803b02ca069c056826d00b608741f9863d06a20ffa01dc03b064a0cdc24187f3075a135403f808b80d200ec2d640218072006400a8021166e00c40438b3d0116032e28d8b34811700f402b8ae7168210c40218b38804300e400a80210116032614988070a322d62045c08b018f2d9428c8b688117022c062c0c5165614845bd40c58a3a1464598408b80da00f402b8027804e2bcc28c8af8804300e40108071011602fe5b2851b16a5022e04580ad007e0fa41ff835109c20cd434286a707ae11945ae40ad868a0eda045c05b07fe0fcc10e835107260d6c350862d16b9016e5ad851b16ed008601c808b0042016c5b280a58a3a2c9202dc0a5007e173c1f4805b043202b45b6851d164d02b61a884e10c7a2a5c0d48b2e814b02b40528b26815b14745828b770c562a52052c351165a0e4c5974021811600e400c8015007a152c01080a516ce00fc2e78b6107d21a741a881a704ca18f40be821902661f12052c03d0fa21a240528aed0e222d82010c03d0072006400a806d02b6009c02b802115e9022e00a803900a2022c5b2851116c5022e01e806d004e015c0568af28073005400c8b330072022c05ccb4b0167146c5a2408b80322d2c04580998a322d42045c2c300dd00e657e8097168e2d2c28d8b45007201be28e8b20807300e45a4803d151e2d3c0528ae904360a1c20e8da51b221ffc1f040398a222d2a00cc039002a00640378b350a362cf2037c06f010f2c7c28e8b3c8073006459d85111679009643181428033009400a8019068a01041494025802a00640068025071e00e45ac80410a322d7a012c01500320094028c05104e62caa012c00d076e009401e83bd013101660438e2880730b040a883270c320e2c02985b1095a065c1f5831b05cd006600c80390a362d9201cc0150032003402c83610072109202cc34506c201c4232851b12522db428f829316f210c41ec86a30d4a35fc36c869900b20e741cd808b16ee02e4246408b843a163c37883f107da0baa02cc67d09ba0d9a00cc019002a15145ac8443007300e41e94019802a00645808b53001a2d942888b63071e0e2c029806f0692170459283e906a614845b3805916d1006600a800d016601c45aa8a9116b214445ab808b15d601dc072801916b5022e10d808b16be00b45ae8b5b016b1ffc33880448167) (ReplayFast.packedGroup 5 0x16ec0048021021a002c01687ab02e2097403e808f042e165c025402180120614086401b949229045238a3f0d9a28ea004c00901160cf418f82cf03010026003807b010a08cc2dd808b04be0cf418f80810a5606fc34381f302de1b1c29e853f00020d2c2d9838701d602841bb40078046078c003802f0a3e146c291802519ed001e0f1851b0a460024522851b0a46001400581850dd2019c0b8828b17660084015817b000e0c4401c4007801605c410c81bd0132006c0ec8cf3009a030c0038c1701261da2015c20f005500260f18009005e00140c286e900ce0d540bd806f0067075c099400983c60024017c52302bd00260028009030a05bc1aa802b84c206fa011c1e3007600ac1458cd3004a008a016c5bb037e019a012c07b0116097c19e808100060054195838d046201040e081f9012e043a011c025000a06140058171043200bc03386e90516008c33186d3040a081c128828502f600cc003802d009a039c00d803982620922019c70d010601fc66481e1008a3342011c1851562002c0b8821900ce069c14583dd083a008c3be870d010601dc6c08d910aae0a72011c41d07ba0614558800b02e2086403381a7005a2eac21280710046047c0238094805b019c0de800b005900ae14588250112002c033802f037a026c01280a5005600b61aa8621030a002c01c80e104c20514067402b8112002c1458825005e026c01280a5000e14740c28acd02e208645eb80a9005600b40198424805b008c144802d040e35540fb866281530104178810f00461174144865f1b59029628e80a5010600aa052c185001601b469880a5062e16745eb80b51aa902961c78067037a061400581710dd20294083807704910296231808e813701ec14540898516000c00280150112379c12f832b061a165c1c6809b09920ae434e82290b66043a01dc03b1479028e53282b30d9a12fc1b68a6a813b000c0028015011203e2032c0bd0c7207bc2714047808e03640328028801b00341b74099801602640df823f00dd014e0db8052813306342ce409783b61a7200fc03d030e11fc31281f5003d01ee03d80810116171c037408b8546022a049c4650945022e04088f4810f1d742e2834680fb0e2c018834909ea09f203dc2270ddd01d627184611b2501ce009811505b21bf4259834880e3002c705406f857206fc0c5404b809601b440240698716088a030c16f0dca02dc014405d80ba29fc28c8a7a80b7003c11c831902e1015e35683070d2e13cc2d486fe80a707140ea404389d2046a01cc13302dd00be6a6851d199500ae0c8816a804f16ec116401d84aa0052002c0050029000e0018015804e))) (q (q (ReplayFast.packedGroup 4 0x74c04f81a10372014c02486d108c61bba004c007000b005401a80030b920012003c0090226001c0048050800f00240038037018200341dd80bb000500360068007000a00dc0078da0801b001c00480170022023400280f7003217bc00980c3001900660048007086201b429783f507f6138400c800b070229d2006c009000e004402a80f7011a005c2188533000a00dc0098073044601ac00c8389023e010c15d8087001a1dfc1448079030a03a4030400d80ea0194167820b056205ec0a2818500c5002600380090006005400683bb0009003600380090006005401b810d000a108c235847305be097c37540098012001c006810d0036173c01f803107d2024401b830b008618bc23e80210a3a292451d8a4109c228fa010ca8314be29dc2708a708037001c010803700d20024006810d0022006a010c00700120034048401b803614745418a77150229c43668a5e801b002c0c286e900ce05c4010852707160034018834903d215cc05340218042008c0c2809900ce002c01582f302f604c40624023830a03f4005809900ce00ac0bd81d7060204c40f4804b050603a406b843709ce111420f85390ae900860c2800b00ce05c4374802106aa01bc015803302f500860c2800b0492007413d82710da218540148359009e112c06a4009800e) (ReplayFast.packedGroup 3 0x60038005000e00040048183001a05cc0dc85ab03a60594390816d04e20d2a006c007000200240c1800d03a60cc2006c007000200f4008800d0a22280a006c007000200f40088a00801306cc00a855e8003002400381b30002003400a8500801b00240c18001000e003400981b3009206e42d58165034605b431c805b04761a742d9810f002e146c52e8a6d0146298a00bc617004100060038009001a004c0008017030605640244017800e002400680130366005400b82910091005e00381b303a20ae43718048802b0a6c2f24013802200740c281b300ce1ba40cc85e10571004600e83b2801b002400380350366)) (q (ReplayFast.packedGroup 2 0x34168818302da08ec02b400d83721a6c37f4009801a001c01e80010012003c00881850dd2002c1d98059003a027c0f582b48023000402e400f80120034003803d000216ac2fa81b9001e152430e801f05ea0ad416a86ff0a7a0e1c163400d800e121c14f80270013027400340058002017c26d851f1509) (ReplayFast.packedGroup 1 0xc003809d000206e403380048003000c000815280070024003803d0002000c0068011030a0ecc0058171003a09c40e9817a801b06cc0dc85490c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24280 : (runProg 6 (evenMask 217) (s24280,get4 s24280 0) p24280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
  have good : Claims4 f s24280 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R (R Z6743 u4 4) u7 7),Z1254,Z1254⟩,⟨Z2164,(R Z7292 u123 123),Z2164,Z2164⟩,Z3331⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5783,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1457 96),(R (R Z6878 u4 4) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,Z7541,Z2340,Z2340⟩,Z3632⟩,⟨⟨Z650,(R Z6076 u70 70),Z650,Z650⟩,⟨(R u96 Z1606 96),(R Z7075 u7 7),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),Z7690,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3885⟩,⟨⟨(R u83 Z1016 83),Z6456,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1943,Z7191,Z1943,Z1943⟩,Z3006,Z5143⟩⟩,⟨⟨⟨Z184,Z5560,Z184,Z184⟩,⟨Z1327,(R (R Z6789 u4 4) u119 119),Z1327,Z1327⟩,⟨Z2185,(R Z7440 u119 119),Z2185,Z2185⟩,Z3415⟩,⟨⟨Z496,Z5833,Z496,Z496⟩,⟨Z1504,(R Z6952 u70 70),Z1504,Z1504⟩,⟨(R u48 Z2364 48),(R (R Z7562 u119 119) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3697⟩,⟨⟨Z678,(R Z6140 u7 7),Z678,Z678⟩,⟨(R u96 Z1652 96),(R Z7108 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z7718 u116 116),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z4875⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6516,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u35 Z1994 35),Z7212,(R u35 Z1994 35),(R u35 Z1994 35)⟩,(R (R Z3103 u116 116) u123 123),Z5184⟩⟩,⟨⟨⟨Z262,Z5651,Z262,Z262⟩,⟨Z1352,(R (R Z6823 u4 4) u116 116),Z1352,Z1352⟩,⟨(R u48 Z2255 48),(R Z7474 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3462⟩,⟨⟨(R u75 Z541 75),Z5870,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1522 32),(R Z6985 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R Z7648 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3794⟩,⟨⟨(R u75 Z761 75),(R Z6220 u119 119),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7126 u7 7) u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7766 u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z5036⟩,⟨⟨(R Z1142 u70 70),(R Z6608 u116 116),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u112 Z2061 112),(R Z7242 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3158,Z5263⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5732,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u83 (R u75 Z1403 75) 83),(R Z6845 u4 4),(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2311,(R Z7510 u123 123),Z2311,Z2311⟩,Z3559⟩,⟨⟨(R u75 Z593 75),(R (R Z6006 u4 4) u116 116),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1573 32),(R (R Z7033 u70 70) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2465 48),Z7672,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3859⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6332,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R (R Z7152 u7 7) u116 116),Z1871,Z1871⟩,⟨Z2959,Z7824,Z2959,Z2959⟩,Z5083⟩,⟨⟨(R u32 Z1212 32),Z6686,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7274 u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3222,Z5381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5480,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6750 u4 4),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R Z7407 u119 119),Z2170,Z2170⟩,Z3339⟩,⟨⟨(R u65 Z452 65),Z5792,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R (R Z6887 u7 7) u70 70),Z1483,Z1483⟩,⟨Z2344,(R Z7546 u116 116),Z2344,Z2344⟩,Z3641⟩,⟨⟨Z658,(R Z6092 u70 70),Z658,Z658⟩,⟨(R u32 Z1633 32),(R Z7083 u7 7),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2647,Z7705,Z2647,Z2647⟩,Z4758⟩,⟨⟨(R u83 Z1023 83),(R Z6472 u116 116),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1955,Z7197,Z1955,Z1955⟩,(R (R Z3021 u51 51) u57 57),Z5147⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5573,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1336,(R Z6798 u4 4),Z1336,Z1336⟩,⟨Z2189,(R Z7449 u119 119),Z2189,Z2189⟩,Z3432⟩,⟨⟨Z501,Z5841,Z501,Z501⟩,⟨Z1509,(R (R Z6957 u70 70) u123 123),Z1509,Z1509⟩,⟨(R u112 Z2378 112),Z7633,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3704⟩,⟨⟨Z697,(R (R Z6153 u7 7) u119 119),Z697,Z697⟩,⟨(R u96 Z1656 96),(R Z7113 u7 7),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u53 Z2742 53),(R Z7725 u123 123),(R u53 Z2742 53),(R u53 Z2742 53)⟩,Z4903⟩,⟨⟨Z1101,Z6530,Z1101,Z1101⟩,⟨(R Z2025 u99 99),Z7228,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3109,Z5191⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5679,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1356,(R (R Z6827 u4 4) u123 123),Z1356,Z1356⟩,⟨(R u112 Z2269 112),(R Z7481 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3493⟩,⟨⟨(R u75 Z548 75),Z5887,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1533 32),(R Z7000 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),Z7660,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3829⟩,⟨⟨Z774,(R Z6228 u123 123),Z774,Z774⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7132 u7 7),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2796,Z7802,Z2796,Z2796⟩,Z5056⟩,⟨⟨Z1148,Z6628,Z1148,Z1148⟩,⟨(R u112 Z2070 112),(R Z7246 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3181,Z5267⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5746,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u32 Z1426 32),(R (R Z6859 u4 4) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2315,(R Z7516 u116 116),Z2315,Z2315⟩,Z3566⟩,⟨⟨(R u75 Z600 75),(R (R Z6024 u4 4) u123 123),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1578 32),(R Z7043 u7 7),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2473 112),(R Z7677 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3863⟩,⟨⟨Z923,Z6346,Z923,Z923⟩,⟨Z1899,(R Z7157 u7 7),Z1899,Z1899⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7833 u116 116) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5097⟩,⟨⟨(R u32 Z1219 32),(R Z6704 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R Z7279 u116 116) u119 119),Z2136,Z2136⟩,Z3264,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6759 u4 4),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2177,Z7427,Z2177,Z2177⟩,Z3378⟩,⟨⟨Z475,Z5815,Z475,Z475⟩,⟨Z1488,(R (R Z6893 u7 7) u70 70),Z1488,Z1488⟩,⟨Z2348,Z7551,Z2348,Z2348⟩,Z3654⟩,⟨⟨Z665,(R Z6104 u7 7),Z665,Z665⟩,⟨(R u96 Z1644 96),(R Z7088 u7 7),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 (R u49 Z2682 49) 53),Z7709,(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z4773⟩,⟨⟨Z1042,(R Z6488 u123 123),Z1042,Z1042⟩,⟨Z1967,Z7201,Z1967,Z1967⟩,Z3073,Z5167⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5583,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1340,(R (R Z6802 u4 4) u119 119),Z1340,Z1340⟩,⟨(R u35 Z2203 35),Z7463,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3437⟩,⟨⟨Z505,Z5856,Z505,Z505⟩,⟨Z1513,(R Z6974 u70 70),Z1513,Z1513⟩,⟨(R u112 Z2388 112),Z7638,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3756⟩,⟨⟨Z720,(R Z6166 u7 7),Z720,Z720⟩,⟨Z1723,(R Z7117 u7 7),Z1723,Z1723⟩,⟨Z2754,(R Z7744 u119 119),Z2754,Z2754⟩,Z4916⟩,⟨⟨Z1119,Z6552,Z1119,Z1119⟩,⟨(R u48 Z2039 48),Z7233,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u53 Z3125 53),Z5217⟩⟩,⟨⟨⟨Z335,Z5697,Z335,Z335⟩,⟨Z1360,(R Z6832 u4 4),Z1360,Z1360⟩,⟨(R u112 Z2279 112),(R Z7488 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3512⟩,⟨⟨(R u75 (R Z560 u67 67) 75),(R (R Z5958 u4 4) u7 7),(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1547 96),(R (R Z7018 u70 70) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),Z7664,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u35 Z1821 35),(R Z7136 u7 7),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2864,(R Z7810 u123 123),Z2864,Z2864⟩,Z5064⟩,⟨⟨(R u83 Z1185 83),Z6644,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2083,Z7265,Z2083,Z2083⟩,Z3192,Z5304⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5757,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1440 96),(R (R Z6865 u4 4) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2330,Z7524,Z2330,Z2330⟩,Z3613⟩,⟨⟨Z622,(R Z6044 u70 70),Z622,Z622⟩,⟨(R u32 Z1582 32),(R Z7048 u7 7),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),Z7681,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3874⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6384,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7163 u7 7) u119 119),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2988,(R Z7843 u119 119),Z2988,Z2988⟩,Z5116⟩,⟨⟨(R u96 Z1235 96),(R (R Z6720 u4 4) u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2142,(R Z7283 u119 119),Z2142,Z2142⟩,(R u48 (R u32 Z3284 32) 48),Z5417⟩⟩⟩,⟨⟨⟨⟨Z179,Z5529,Z179,Z179⟩,⟨Z1307,(R Z6779 u4 4),Z1307,Z1307⟩,⟨Z2181,(R Z7432 u123 123),Z2181,Z2181⟩,Z3395⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5827,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1500,(R (R Z6900 u7 7) u70 70),Z1500,Z1500⟩,⟨(R u48 Z2352 48),(R Z7557 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3665⟩,⟨⟨Z669,(R Z6124 u7 7),Z669,Z669⟩,⟨(R u96 Z1648 96),(R Z7092 u7 7),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7713,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z4848⟩,⟨⟨Z1071,Z6506,Z1071,Z1071⟩,⟨Z1977,Z7208,Z1977,Z1977⟩,Z3078,Z5179⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5624,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1347,(R Z6818 u4 4),Z1347,Z1347⟩,⟨Z2242,Z7467,Z2242,Z2242⟩,Z3452⟩,⟨⟨Z509,Z5862,Z509,Z509⟩,⟨Z1517,(R (R Z6978 u70 70) u119 119),Z1517,Z1517⟩,⟨(R u48 Z2403 48),Z7642,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3762⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z6192,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨Z1749,(R (R Z7122 u7 7) u116 116),Z1749,Z1749⟩,⟨Z2780,(R Z7759 u119 119),Z2780,Z2780⟩,Z5001⟩,⟨⟨Z1128,Z6566,Z1128,Z1128⟩,⟨(R u48 Z2047 48),Z7237,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3153 u117 117) u121 121),Z5258⟩⟩,⟨⟨⟨Z346,Z5707,Z346,Z346⟩,⟨(R u75 Z1389 75),(R (R Z6837 u4 4) u123 123),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2286 112),Z7505,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3531⟩,⟨⟨Z565,(R Z5970 u4 4),Z565,Z565⟩,⟨(R u96 Z1557 96),(R (R Z7029 u70 70) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2456 48),Z7668,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3852⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6320,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7148 u7 7) u119 119),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7814 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z5070⟩,⟨⟨(R Z1198 u119 119),(R (R Z6668 u116 116) u123 123),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7269,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3207,Z5311⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5767,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1450 96),(R (R Z6871 u4 4) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R Z7529 u123 123),Z2336,Z2336⟩,Z3617⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6060 u70 70),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7052 u7 7),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z7685 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3878⟩,⟨⟨(R u115 (R u83 Z980 83) 115),Z6398,(R u115 (R u83 Z980 83) 115),(R u115 (R u83 Z980 83) 115)⟩,⟨Z1924,(R (R (R Z7168 u7 7) u119 119) u123 123),Z1924,Z1924⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7850 u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5138⟩,⟨⟨(R u96 Z1242 96),(R (R Z6737 u4 4) u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R Z7287 u119 119),Z2156,Z2156⟩,(R u112 (R u96 Z3310 96) 112),Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R (R Z6744 u4 4) u7 7) u119 119),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,Z7403,Z2165,Z2165⟩,Z3333⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5785,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1458 96),(R (R (R Z6879 u4 4) u119 119) u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R Z7542 u119 119),Z2341,Z2341⟩,Z3633⟩,⟨⟨Z652,(R (R Z6080 u70 70) u116 116),Z652,Z652⟩,⟨(R u96 Z1607 96),(R Z7077 u7 7),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z7693 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4745⟩,⟨⟨(R u83 Z1017 83),Z6464,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1948,Z7194,Z1948,Z1948⟩,Z3009,Z5144⟩⟩,⟨⟨⟨Z185,Z5561,Z185,Z185⟩,⟨Z1329,(R Z6794 u4 4),Z1329,Z1329⟩,⟨Z2186,(R Z7442 u123 123),Z2186,Z2186⟩,Z3417⟩,⟨⟨Z497,Z5834,Z497,Z497⟩,⟨Z1505,(R (R Z6953 u70 70) u116 116),Z1505,Z1505⟩,⟨(R u112 Z2375 112),(R Z7563 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3699⟩,⟨⟨Z680,(R Z6144 u7 7),Z680,Z680⟩,⟨(R u96 Z1653 96),(R Z7110 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 (R u49 Z2700 49) 53),(R (R Z7719 u116 116) u119 119),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z4892⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6520 u119 119),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2007,(R Z7213 u123 123),Z2007,Z2007⟩,Z3105,Z5185⟩⟩,⟨⟨⟨Z263,Z5652,Z263,Z263⟩,⟨Z1353,(R Z6824 u4 4),Z1353,Z1353⟩,⟨(R u48 Z2259 48),(R (R Z7475 u116 116) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3488⟩,⟨⟨(R u75 Z542 75),Z5871,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1523 32),(R (R Z6986 u70 70) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),Z7649,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3823⟩,⟨⟨Z765,Z6222,Z765,Z765⟩,⟨(R Z1760 u97 97),(R Z7127 u7 7),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2786 u114 114),Z7798,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z5045⟩,⟨⟨Z1143,(R Z6616 u119 119),Z1143,Z1143⟩,⟨(R u112 Z2064 112),Z7243,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3163,Z5264⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5743,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),(R Z6856 u4 4),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,Z7511,Z2312,Z2312⟩,Z3560⟩,⟨⟨(R u75 Z594 75),(R (R Z6008 u4 4) u116 116),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1575 32),(R Z7039 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2469 48),(R Z7673 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3860⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6336 u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u53 Z1874 53),(R Z7153 u7 7),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2962,(R Z7827 u119 119),Z2962,Z2962⟩,Z5091⟩,⟨⟨(R u32 Z1215 32),(R (R Z6696 u119 119) u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7275,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3235,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5484,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1281,(R Z6752 u4 4),Z1281,Z1281⟩,⟨Z2171,(R Z7409 u123 123),Z2171,Z2171⟩,Z3341⟩,⟨⟨Z459,Z5794,Z459,Z459⟩,⟨Z1484,(R (R Z6889 u7 7) u70 70),Z1484,Z1484⟩,⟨Z2345,Z7547,Z2345,Z2345⟩,Z3642⟩,⟨⟨Z659,(R Z6098 u70 70),Z659,Z659⟩,⟨(R u32 Z1636 32),(R Z7084 u7 7),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2648,(R Z7706 u116 116),Z2648,Z2648⟩,Z4761⟩,⟨⟨Z1027,Z6476,Z1027,Z1027⟩,⟨Z1956,(R Z7198 u119 119),Z1956,Z1956⟩,(R (R Z3023 u51 51) u57 57),Z5148⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5574,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1337,(R Z6799 u4 4),Z1337,Z1337⟩,⟨(R u35 Z2191 35),Z7452,(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3433⟩,⟨⟨Z502,Z5842,Z502,Z502⟩,⟨Z1510,(R Z6958 u70 70),Z1510,Z1510⟩,⟨(R u112 Z2385 112),Z7635,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3706⟩,⟨⟨Z703,(R (R Z6156 u7 7) u119 119),Z703,Z703⟩,⟨(R u96 Z1657 96),(R (R Z7114 u7 7) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,(R (R Z7728 u119 119) u123 123),Z2748,Z2748⟩,Z4904⟩,⟨⟨Z1102,Z6532,Z1102,Z1102⟩,⟨(R Z2027 u119 119),Z7230,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u53 Z3114 53),Z5192⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5681,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1357,(R Z6828 u4 4),Z1357,Z1357⟩,⟨(R u112 Z2273 112),(R Z7483 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3495⟩,⟨⟨(R u75 Z550 75),Z5942,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1534 32),(R (R Z7010 u70 70) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R Z7661 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3830⟩,⟨⟨Z777,Z6230,Z777,Z777⟩,⟨(R u35 (R u3 Z1774 3) 35),(R (R Z7133 u7 7) u119 119),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨Z2797,(R Z7803 u116 116),Z2797,Z2797⟩,Z5058⟩,⟨⟨(R u83 Z1175 83),(R Z6632 u116 116),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2073 112),Z7249,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3182,Z5280⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5749,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u32 Z1430 32),(R Z6860 u4 4),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2326,Z7517,Z2326,Z2326⟩,Z3572⟩,⟨⟨Z617,(R Z6026 u4 4),Z617,Z617⟩,⟨(R u32 Z1579 32),(R Z7045 u7 7),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2474 112),(R Z7678 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3864⟩,⟨⟨Z926,Z6348,Z926,Z926⟩,⟨Z1901,(R (R Z7158 u7 7) u116 116),Z1901,Z1901⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7837 u116 116) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5100⟩,⟨⟨(R u32 Z1221 32),Z6708,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R Z7280 u116 116),Z2138,Z2138⟩,(R u48 (R u32 Z3274 32) 48),Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5505,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6760 u4 4) u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2178,(R Z7428 u116 116),Z2178,Z2178⟩,Z3380⟩,⟨⟨Z478,Z5816,Z478,Z478⟩,⟨Z1497,(R (R Z6896 u7 7) u70 70),Z1497,Z1497⟩,⟨(R u48 Z2349 48),(R (R Z7553 u116 116) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3656⟩,⟨⟨Z666,(R Z6110 u7 7),Z666,Z666⟩,⟨(R u96 Z1645 96),(R (R Z7089 u7 7) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 (R u49 Z2686 49) 53),(R Z7710 u123 123),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z4779⟩,⟨⟨(R u53 Z1051 53),Z6492,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R Z1972 u70 70),Z7203,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z3074,Z5172⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5585,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1341,(R Z6803 u4 4),Z1341,Z1341⟩,⟨(R u75 Z2219 75),(R Z7464 u119 119),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3439⟩,⟨⟨Z506,Z5857,Z506,Z506⟩,⟨Z1514,(R Z6975 u70 70),Z1514,Z1514⟩,⟨(R u112 Z2389 112),(R Z7639 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3758⟩,⟨⟨(R Z721 u70 70),(R Z6168 u7 7),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7118 u7 7),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2774,Z7745,Z2774,Z2774⟩,Z4926⟩,⟨⟨Z1122,(R Z6556 u119 119),Z1122,Z1122⟩,⟨(R u48 Z2041 48),(R Z7234 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3141,Z5224⟩⟩,⟨⟨⟨Z340,Z5701,Z340,Z340⟩,⟨Z1364,(R (R Z6833 u4 4) u116 116),Z1364,Z1364⟩,⟨(R u112 Z2280 112),Z7501,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3515⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R (R Z5960 u4 4) u7 7),(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1548 96),(R (R Z7022 u70 70) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R Z7665 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3848⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6308,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1844 u4 4),(R Z7145 u7 7),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2866,Z7811,Z2866,Z2866⟩,Z5066⟩,⟨⟨(R u83 Z1186 83),(R Z6648 u123 123),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2084,(R Z7266 u116 116),Z2084,Z2084⟩,Z3193,Z5305⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5759,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1444 96),(R Z6866 u4 4),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,Z7526,Z2332,Z2332⟩,Z3614⟩,⟨⟨Z628,(R Z6046 u70 70),Z628,Z628⟩,⟨(R u96 Z1599 96),(R (R Z7049 u7 7) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z7682 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3875⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6388 u119 119),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7165 u7 7) u123 123),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2991,(R (R Z7844 u119 119) u123 123),Z2991,Z2991⟩,Z5122⟩,⟨⟨(R u96 Z1236 96),(R (R Z6731 u4 4) u7 7),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,Z7284,Z2144,Z2144⟩,(R u112 (R u96 Z3300 96) 112),Z5420⟩⟩⟩,⟨⟨⟨⟨Z181,Z5531,Z181,Z181⟩,⟨Z1315,(R Z6782 u4 4),Z1315,Z1315⟩,⟨Z2182,Z7436,Z2182,Z2182⟩,Z3397⟩,⟨⟨Z486,Z5828,Z486,Z486⟩,⟨Z1501,(R Z6938 u70 70),Z1501,Z1501⟩,⟨(R u48 Z2360 48),(R Z7559 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3672⟩,⟨⟨Z670,(R Z6126 u7 7),Z670,Z670⟩,⟨(R u96 Z1649 96),(R (R Z7093 u7 7) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 (R u49 Z2693 49) 53),(R Z7714 u119 119),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z4854⟩,⟨⟨Z1076,Z6508,Z1076,Z1076⟩,⟨(R u35 Z1978 35),(R Z7209 u116 116),(R u35 Z1978 35),(R u35 Z1978 35)⟩,Z3094,Z5181⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5631,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1348,(R Z6819 u4 4),Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z7469,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3454⟩,⟨⟨Z510,Z5865,Z510,Z510⟩,⟨Z1518,(R (R Z6980 u70 70) u123 123),Z1518,Z1518⟩,⟨(R u48 Z2404 48),Z7644,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3763⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z6208,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨Z1751,(R Z7123 u7 7),Z1751,Z1751⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7763 u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z5007⟩,⟨⟨Z1130,Z6568,Z1130,Z1130⟩,⟨(R u48 Z2048 48),Z7238,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3155 u117 117),Z5259⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5720,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R Z6838 u4 4),(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u112 Z2287 112),(R Z7506 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3553⟩,⟨⟨(R Z588 u11 11),(R Z5986 u4 4),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1558 96),(R Z7030 u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),(R Z7669 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3854⟩,⟨⟨Z883,Z6324,Z883,Z883⟩,⟨(R Z1866 u99 99),(R Z7149 u7 7),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2892 u116 116),(R Z7815 u123 123),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z5071⟩,⟨⟨Z1201,(R Z6670 u116 116),Z1201,Z1201⟩,⟨Z2110,(R Z7270 u123 123),Z2110,Z2110⟩,Z3208,Z5312⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5775,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1451 96),(R (R Z6874 u4 4) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2337,Z7530,Z2337,Z2337⟩,Z3618⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6062 u70 70),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7070 u7 7),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),Z7686,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3879⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z6400,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1930,(R (R Z7169 u7 7) u119 119),Z1930,Z1930⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7851 u119 119) u123 123),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5139⟩,⟨⟨(R u96 Z1244 96),(R (R Z6738 u4 4) u7 7),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2158,(R (R Z7288 u119 119) u123 123),Z2158,Z2158⟩,Z3318,Z5456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5473,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6745 u4 4) u7 7),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2166,Z7404,Z2166,Z2166⟩,Z3335⟩,⟨⟨(R u65 Z449 65),Z5787,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R (R Z6880 u4 4) u119 119),Z1466,Z1466⟩,⟨Z2342,(R Z7544 u123 123),Z2342,Z2342⟩,Z3637⟩,⟨⟨Z653,(R Z6084 u70 70),Z653,Z653⟩,⟨(R u96 Z1608 96),(R (R Z7078 u7 7) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2645,(R Z7695 u123 123),Z2645,Z2645⟩,Z4751⟩,⟨⟨(R u83 Z1018 83),Z6468,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1951,Z7195,Z1951,Z1951⟩,Z3018,Z5145⟩⟩,⟨⟨⟨Z186,Z5564,Z186,Z186⟩,⟨Z1333,(R Z6795 u4 4),Z1333,Z1333⟩,⟨Z2187,Z7443,Z2187,Z2187⟩,Z3418⟩,⟨⟨Z498,Z5836,Z498,Z498⟩,⟨Z1507,(R Z6954 u70 70),Z1507,Z1507⟩,⟨(R u112 Z2376 112),(R Z7564 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3701⟩,⟨⟨Z694,(R (R Z6148 u7 7) u116 116),Z694,Z694⟩,⟨(R u96 Z1654 96),(R Z7111 u7 7),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2734,(R Z7720 u116 116),Z2734,Z2734⟩,Z4900⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6524,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2018,Z7214,Z2018,Z2018⟩,(R u53 Z3107 53),Z5186⟩⟩,⟨⟨⟨Z267,Z5662,Z267,Z267⟩,⟨Z1354,(R (R Z6825 u4 4) u119 119),Z1354,Z1354⟩,⟨(R u48 Z2260 48),(R Z7478 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3489⟩,⟨⟨(R u75 Z544 75),Z5872,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1530 32),(R (R Z6990 u70 70) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),(R Z7650 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3827⟩,⟨⟨(R u75 Z767 75),Z6224,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7129 u7 7),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u53 Z2789 53),(R Z7799 u119 119),(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z5053⟩,⟨⟨(R Z1145 u70 70),Z6620,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2065 112),(R Z7244 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3175,Z5265⟩⟩,⟨⟨⟨Z353,Z5744,Z353,Z353⟩,⟨(R u32 Z1420 32),(R (R Z6857 u4 4) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,Z7512,Z2313,Z2313⟩,Z3561⟩,⟨⟨(R u75 Z595 75),(R Z6012 u4 4),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1576 32),(R Z7041 u7 7),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2471 48),(R (R Z7674 u116 116) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3861⟩,⟨⟨Z920,Z6340,Z920,Z920⟩,⟨(R u53 Z1879 53),(R (R Z7154 u7 7) u119 119),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2965,(R Z7829 u119 119),Z2965,Z2965⟩,Z5092⟩,⟨⟨(R u32 Z1216 32),(R Z6698 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7277,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R Z3260 u123 123),Z5397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1286,(R Z6753 u4 4),Z1286,Z1286⟩,⟨Z2172,Z7424,Z2172,Z2172⟩,Z3373⟩,⟨⟨Z471,Z5801,Z471,Z471⟩,⟨Z1485,(R (R Z6890 u7 7) u70 70),Z1485,Z1485⟩,⟨Z2346,(R Z7548 u119 119),Z2346,Z2346⟩,Z3644⟩,⟨⟨Z660,(R Z6100 u70 70),Z660,Z660⟩,⟨(R u32 Z1642 32),(R Z7085 u7 7),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7707,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z4763⟩,⟨⟨Z1029,(R Z6480 u119 119),Z1029,Z1029⟩,⟨Z1958,Z7199,Z1958,Z1958⟩,Z3052,Z5160⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5576,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1338,(R (R Z6800 u4 4) u116 116),Z1338,Z1338⟩,⟨(R u35 Z2200 35),Z7461,(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3434⟩,⟨⟨Z503,Z5849,Z503,Z503⟩,⟨Z1511,(R Z6971 u70 70),Z1511,Z1511⟩,⟨(R u112 Z2386 112),Z7636,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3708⟩,⟨⟨(R Z718 u70 70),(R Z6160 u7 7),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1658 96),(R Z7115 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R Z7729 u119 119),Z2749,Z2749⟩,Z4910⟩,⟨⟨Z1105,Z6544,Z1105,Z1105⟩,⟨(R (R Z2028 u99 99) u119 119),Z7231,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3115,Z5203⟩⟩,⟨⟨⟨Z329,Z5692,Z329,Z329⟩,⟨Z1358,(R Z6829 u4 4),Z1358,Z1358⟩,⟨(R u112 Z2274 112),(R (R Z7484 u119 119) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3496⟩,⟨⟨(R u75 Z557 75),(R (R Z5954 u4 4) u70 70),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1535 32),(R (R Z7012 u70 70) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),Z7662,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6294,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),(R Z7134 u7 7),(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨Z2807,(R (R Z7804 u116 116) u119 119),Z2807,Z2807⟩,Z5062⟩,⟨⟨Z1177,Z6636,Z1177,Z1177⟩,⟨(R u112 Z2074 112),(R Z7253 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3184,Z5293⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5751,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1431 32),(R (R Z6861 u4 4) u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,(R Z7520 u123 123),Z2327,Z2327⟩,Z3579⟩,⟨⟨Z618,(R (R Z6032 u7 7) u70 70),Z618,Z618⟩,⟨(R u32 Z1580 32),(R Z7046 u7 7),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2475 112),Z7679,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3866⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6356,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1906,(R (R (R Z7159 u7 7) u116 116) u119 119),Z1906,Z1906⟩,⟨Z2984,(R (R (R Z7838 u116 116) u119 119) u123 123),Z2984,Z2984⟩,Z5101⟩,⟨⟨(R u96 Z1229 96),(R (R Z6717 u4 4) u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2139,(R (R Z7281 u116 116) u123 123),Z2139,Z2139⟩,(R u48 (R u32 Z3280 32) 48),Z5414⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z5508,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6761 u4 4),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2179,Z7429,Z2179,Z2179⟩,Z3393⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5824,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1498,(R (R (R Z6897 u7 7) u70 70) u119 119),Z1498,Z1498⟩,⟨(R u48 Z2350 48),(R (R Z7555 u116 116) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3658⟩,⟨⟨Z667,(R Z6112 u7 7),Z667,Z667⟩,⟨(R u96 Z1646 96),(R Z7090 u7 7),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 (R u49 Z2687 49) 53),Z7711,(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z4803⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6494,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1974 u70 70),Z7205,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3075,Z5173⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5597,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z6804 u4 4) u123 123),Z1342,Z1342⟩,⟨(R u75 Z2228 75),Z7465,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3445⟩,⟨⟨Z507,Z5859,Z507,Z507⟩,⟨Z1515,(R (R Z6976 u70 70) u116 116),Z1515,Z1515⟩,⟨(R u112 Z2390 112),Z7640,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3759⟩,⟨⟨(R Z723 u70 70),Z6174,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7120 u7 7),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2775,(R Z7750 u119 119),Z2775,Z2775⟩,Z4932⟩,⟨⟨Z1125,Z6560,Z1125,Z1125⟩,⟨(R u48 Z2044 48),Z7235,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3147,Z5242⟩⟩,⟨⟨⟨Z341,Z5704,Z341,Z341⟩,⟨(R (R Z1385 u11 11) u19 19),(R (R Z6835 u4 4) u119 119),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u112 Z2281 112),Z7502,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3521⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z5962 u4 4),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1549 96),(R (R (R Z7023 u70 70) u116 116) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),Z7666,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3849⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6312,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1857,(R (R Z7146 u7 7) u116 116),Z1857,Z1857⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7812 u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z5068⟩,⟨⟨Z1188,(R Z6656 u116 116),Z1188,Z1188⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7267,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3202,Z5306⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5760,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1445 96),(R (R Z6869 u4 4) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,(R Z7527 u119 119),Z2333,Z2333⟩,Z3615⟩,⟨⟨Z634,(R Z6048 u70 70),Z634,Z634⟩,⟨(R u96 Z1600 96),(R Z7050 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R (R Z7683 u119 119) u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3876⟩,⟨⟨(R u115 (R u83 Z969 83) 115),Z6392,(R u115 (R u83 Z969 83) 115),(R u115 (R u83 Z969 83) 115)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7166 u7 7),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7845 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5124⟩,⟨⟨(R u96 Z1238 96),(R (R Z6734 u4 4) u7 7),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,(R Z7285 u123 123),Z2145,Z2145⟩,(R u112 (R u96 Z3306 96) 112),Z5427⟩⟩⟩,⟨⟨⟨⟨Z182,Z5543,Z182,Z182⟩,⟨Z1316,(R Z6783 u4 4),Z1316,Z1316⟩,⟨Z2183,Z7437,Z2183,Z2183⟩,Z3399⟩,⟨⟨Z488,Z5830,Z488,Z488⟩,⟨Z1502,(R (R Z6942 u70 70) u119 119),Z1502,Z1502⟩,⟨(R u48 Z2361 48),Z7560,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3675⟩,⟨⟨Z671,(R Z6128 u7 7),Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z7094 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 (R u49 Z2694 49) 53),Z7715,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z4859⟩,⟨⟨Z1082,(R Z6510 u116 116),Z1082,Z1082⟩,⟨(R u35 Z1988 35),Z7210,(R u35 Z1988 35),(R u35 Z1988 35)⟩,(R (R Z3099 u116 116) u123 123),Z5182⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5640,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,(R Z6821 u4 4),Z1349,Z1349⟩,⟨(R u48 Z2248 48),(R Z7470 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456⟩,⟨⟨Z511,Z5867,Z511,Z511⟩,⟨(R u32 Z1520 32),(R Z6981 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2405 48),Z7645,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3764⟩,⟨⟨(R Z747 u11 11),(R Z6210 u116 116),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1753,(R (R Z7124 u7 7) u119 119),Z1753,Z1753⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7764 u119 119) u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z5015⟩,⟨⟨Z1134,Z6604,Z1134,Z1134⟩,⟨(R u48 Z2050 48),Z7240,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3156 u117 117) u121 121),Z5260⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5727,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u83 Z1397 83),(R Z6840 u4 4),(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2295,Z7507,Z2295,Z2295⟩,Z3555⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R Z5990 u4 4),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1559 96),(R (R Z7031 u70 70) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2458 48),Z7670,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3856⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6328 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z7150 u7 7) u123 123),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2946,(R (R Z7819 u116 116) u119 119),Z2946,Z2946⟩,Z5072⟩,⟨⟨(R u32 Z1209 32),Z6680,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,Z7271,Z2113,Z2113⟩,Z3210,Z5334⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5777,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1452 96),(R (R Z6876 u4 4) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,Z7539,Z2338,Z2338⟩,Z3619⟩,⟨⟨Z646,(R Z6064 u70 70),Z646,Z646⟩,⟨(R u96 Z1604 96),(R Z7072 u7 7),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z7687 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3880⟩,⟨⟨Z989,Z6450,Z989,Z989⟩,⟨Z1931,Z7188,Z1931,Z1931⟩,(R Z2998 u114 114),Z5141⟩,⟨⟨(R u96 Z1245 96),(R (R Z6740 u4 4) u7 7),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R Z7289 u119 119),Z2159,Z2159⟩,Z3326,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5477,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6747 u4 4) u7 7),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2167,(R Z7405 u116 116),Z2167,Z2167⟩,Z3337⟩,⟨⟨(R u65 Z450 65),Z5788,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1472,(R (R Z6881 u4 4) u123 123),Z1472,Z1472⟩,⟨Z2343,Z7545,Z2343,Z2343⟩,Z3639⟩,⟨⟨Z654,(R (R Z6088 u70 70) u119 119),Z654,Z654⟩,⟨(R u32 Z1628 32),(R Z7081 u7 7),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2646,Z7696,Z2646,Z2646⟩,Z4757⟩,⟨⟨(R u83 Z1021 83),(R Z6470 u116 116),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1953,(R Z7196 u116 116),Z1953,Z1953⟩,(R (R Z3020 u51 51) u57 57),Z5146⟩⟩,⟨⟨⟨Z187,Z5566,Z187,Z187⟩,⟨Z1335,(R Z6796 u4 4),Z1335,Z1335⟩,⟨Z2188,Z7445,Z2188,Z2188⟩,Z3420⟩,⟨⟨Z499,Z5837,Z499,Z499⟩,⟨Z1508,(R (R Z6955 u70 70) u119 119),Z1508,Z1508⟩,⟨(R u112 Z2377 112),(R Z7566 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3703⟩,⟨⟨Z695,(R Z6152 u7 7),Z695,Z695⟩,⟨(R u96 Z1655 96),(R (R Z7112 u7 7) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u53 Z2736 53),(R Z7723 u119 119),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4902⟩,⟨⟨Z1095,(R Z6528 u123 123),Z1095,Z1095⟩,⟨(R (R Z2024 u99 99) u119 119),Z7227,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3108,Z5189⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5671,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1355,(R Z6826 u4 4),Z1355,Z1355⟩,⟨(R u48 Z2261 48),(R Z7479 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3491⟩,⟨⟨(R u75 Z545 75),(R Z5879 u70 70),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1532 32),(R (R Z6997 u70 70) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),Z7651,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3828⟩,⟨⟨(R u75 Z768 75),(R Z6226 u123 123),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7130 u7 7),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2795,Z7800,Z2795,Z2795⟩,Z5055⟩,⟨⟨(R Z1147 u70 70),(R Z6622 u123 123),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2067 112),Z7245,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3179,Z5266⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5745,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨(R u32 Z1425 32),(R Z6858 u4 4),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z7514,Z2314,Z2314⟩,Z3564⟩,⟨⟨(R u75 Z599 75),(R Z6020 u4 4),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1577 32),(R Z7042 u7 7),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2472 112),(R (R Z7676 u116 116) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3862⟩,⟨⟨Z921,(R Z6344 u123 123),Z921,Z921⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7155 u7 7),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7831,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z5096⟩,⟨⟨(R u32 Z1218 32),(R Z6700 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7278 u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R (R Z3262 u119 119) u123 123),Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5497,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1301 u81 81),(R Z6756 u4 4),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2176,Z7426,Z2176,Z2176⟩,Z3375⟩,⟨⟨Z472,Z5813,Z472,Z472⟩,⟨Z1486,(R (R Z6891 u7 7) u70 70),Z1486,Z1486⟩,⟨Z2347,Z7549,Z2347,Z2347⟩,Z3652⟩,⟨⟨Z663,(R Z6102 u7 7),Z663,Z663⟩,⟨(R u96 Z1643 96),(R Z7087 u7 7),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7708 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4767⟩,⟨⟨(R Z1041 u116 116),Z6484,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1962,(R Z7200 u123 123),Z1962,Z1962⟩,Z3054,Z5164⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5582,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1339,(R Z6801 u4 4),Z1339,Z1339⟩,⟨Z2201,(R Z7462 u116 116),Z2201,Z2201⟩,Z3436⟩,⟨⟨Z504,Z5852,Z504,Z504⟩,⟨Z1512,(R Z6972 u70 70),Z1512,Z1512⟩,⟨(R u112 Z2387 112),(R Z7637 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3710⟩,⟨⟨(R Z719 u70 70),(R (R Z6164 u7 7) u123 123),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1712,(R (R Z7116 u7 7) u123 123),Z1712,Z1712⟩,⟨Z2750,(R Z7730 u123 123),Z2750,Z2750⟩,Z4915⟩,⟨⟨Z1114,(R Z6548 u116 116),Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R Z7232 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3121,Z5211⟩⟩,⟨⟨⟨Z334,Z5694,Z334,Z334⟩,⟨Z1359,(R Z6831 u4 4),Z1359,Z1359⟩,⟨(R u112 Z2275 112),(R Z7485 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3510⟩,⟨⟨(R u75 (R Z559 u67 67) 75),(R (R Z5956 u4 4) u70 70),(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1546 96),(R (R Z7014 u70 70) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R Z7663 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3842⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6302,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R (R Z7135 u7 7) u123 123),Z1818,Z1818⟩,⟨Z2841,(R Z7808 u119 119),Z2841,Z2841⟩,Z5063⟩,⟨⟨(R u83 Z1180 83),(R Z6640 u119 119),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2076 112),Z7256,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3189,Z5303⟩⟩,⟨⟨⟨Z386,Z5752,Z386,Z386⟩,⟨(R u32 Z1432 32),(R Z6862 u4 4),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2329,Z7523,Z2329,Z2329⟩,Z3589⟩,⟨⟨Z621,(R Z6036 u70 70),Z621,Z621⟩,⟨(R u32 Z1581 32),(R (R Z7047 u7 7) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R Z7680 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3868⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6380 u116 116),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1912,(R (R Z7162 u7 7) u116 116),Z1912,Z1912⟩,⟨Z2985,(R (R Z7839 u116 116) u119 119),Z2985,Z2985⟩,Z5109⟩,⟨⟨(R u96 Z1232 96),(R (R Z6719 u4 4) u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2141,(R Z7282 u116 116),Z2141,Z2141⟩,(R u48 (R u32 Z3283 32) 48),Z5416⟩⟩⟩,⟨⟨⟨⟨Z178,Z5526,Z178,Z178⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6762 u4 4) u123 123),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2180,(R Z7430 u119 119),Z2180,Z2180⟩,Z3394⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5825,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1499,(R (R (R Z6899 u7 7) u70 70) u123 123),Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z7556 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3660⟩,⟨⟨Z668,(R Z6114 u7 7),Z668,Z668⟩,⟨(R u96 Z1647 96),(R (R Z7091 u7 7) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 (R u49 Z2688 49) 53),(R Z7712 u116 116),(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩,Z4812⟩,⟨⟨Z1070,Z6502,Z1070,Z1070⟩,⟨(R Z1976 u70 70),Z7207,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3077,Z5175⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5610,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z6805 u4 4),Z1343,Z1343⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z7466 u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3447⟩,⟨⟨Z508,Z5861,Z508,Z508⟩,⟨Z1516,(R Z6977 u70 70),Z1516,Z1516⟩,⟨(R u48 Z2402 48),(R Z7641 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3760⟩,⟨⟨Z724,Z6190,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7121 u7 7),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2776,Z7753,Z2776,Z2776⟩,Z4960⟩,⟨⟨Z1126,(R Z6564 u123 123),Z1126,Z1126⟩,⟨(R u48 Z2045 48),(R Z7236 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3152 u117 117) u121 121),Z5257⟩⟩,⟨⟨⟨Z342,Z5706,Z342,Z342⟩,⟨(R u83 Z1388 83),(R Z6836 u4 4),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u112 Z2285 112),Z7504,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3528⟩,⟨⟨(R u75 (R Z564 u67 67) 75),(R Z5964 u4 4),(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1556 96),(R (R Z7027 u70 70) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),(R Z7667 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3850⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6318,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1859,(R Z7147 u7 7),Z1859,Z1859⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7813 u119 119) u123 123),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z5069⟩,⟨⟨(R u83 Z1191 83),(R Z6664 u116 116),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7268 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3206,Z5309⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z5764,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1446 96),(R (R (R Z6870 u4 4) u116 116) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z7528,Z2335,Z2335⟩,Z3616⟩,⟨⟨(R Z641 u9 9),(R Z6056 u70 70),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z7051 u7 7) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R Z7684 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3877⟩,⟨⟨(R u115 (R u83 Z971 83) 115),(R Z6396 u123 123),(R u115 (R u83 Z971 83) 115),(R u115 (R u83 Z971 83) 115)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7167 u7 7) u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7849 u119 119) u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5137⟩,⟨⟨(R u96 Z1241 96),(R (R Z6736 u4 4) u7 7),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,Z7286,Z2146,Z2146⟩,(R u112 (R u96 Z3309 96) 112),Z5429⟩⟩⟩,⟨⟨⟨⟨Z183,Z5548,Z183,Z183⟩,⟨Z1317,(R Z6785 u4 4),Z1317,Z1317⟩,⟨Z2184,(R Z7438 u116 116),Z2184,Z2184⟩,Z3412⟩,⟨⟨Z495,Z5831,Z495,Z495⟩,⟨Z1503,(R Z6951 u70 70),Z1503,Z1503⟩,⟨(R u48 Z2362 48),(R Z7561 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3677⟩,⟨⟨Z676,(R Z6138 u7 7),Z676,Z676⟩,⟨(R u96 Z1651 96),(R Z7107 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z7716 u123 123),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z4867⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6512 u116 116),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u35 Z1989 35),(R Z7211 u119 119),(R u35 Z1989 35),(R u35 Z1989 35)⟩,(R Z3101 u123 123),Z5183⟩⟩,⟨⟨⟨Z261,Z5649,Z261,Z261⟩,⟨Z1351,(R Z6822 u4 4),Z1351,Z1351⟩,⟨(R u48 Z2254 48),Z7473,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3460⟩,⟨⟨(R u75 Z539 75),Z5868,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1521 32),(R Z6984 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),Z7647,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3793⟩,⟨⟨(R (R Z749 u7 7) u11 11),(R Z6212 u116 116),(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1756,(R Z7125 u7 7),Z1756,Z1756⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7765 u119 119),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z5028⟩,⟨⟨Z1139,(R Z6606 u116 116),Z1139,Z1139⟩,⟨(R u112 Z2058 112),Z7241,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3157 u117 117) u121 121),Z5261⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5730,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u83 (R u75 Z1400 75) 83),(R (R Z6844 u4 4) u119 119),(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨Z2307,(R Z7508 u119 119),Z2307,Z2307⟩,Z3557⟩,⟨⟨(R Z591 u4 4),(R Z5992 u4 4),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1560 96),(R (R (R Z7032 u70 70) u119 119) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2462 48),(R Z7671 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3857⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6330,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1870 u116 116),(R Z7151 u7 7),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2958,(R Z7823 u119 119),Z2958,Z2958⟩,Z5082⟩,⟨⟨(R u32 Z1210 32),(R Z6684 u123 123),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2116,Z7273,Z2116,Z2116⟩,Z3211,Z5362⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z5778,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1456 96),(R Z6877 u4 4),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,(R Z7540 u116 116),Z2339,Z2339⟩,Z3620⟩,⟨⟨Z647,(R Z6072 u70 70),Z647,Z647⟩,⟨(R u96 Z1605 96),(R Z7074 u7 7),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),Z7689,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3881⟩,⟨⟨(R Z1015 u4 4),Z6452,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1934,Z7190,Z1934,Z1934⟩,Z3005,Z5142⟩,⟨⟨(R u96 Z1247 96),(R (R Z6741 u4 4) u7 7),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z7290 u123 123),Z2162,Z2162⟩,Z3328,Z5462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24280 ok24280)

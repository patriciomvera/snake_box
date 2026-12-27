import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36614 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227973) (lf 9076536757075279380502) (lf 286725)) (node (lf 11289668611578937106466) (lf 9298239960631389061144) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436465169) (lf 9372081006510169096264) (lf 5436465169) (lf 5436465169)) (node (lf 1648386740367253582) (lf 1157559258746617938) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 12147990681) (lf 3539313) (lf 1062964968028782618) (lf 12147990681)) (node (lf 3825639465) (lf 8855392004271011168284) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 801729253485199368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 7305649318299359805448) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122056529404054) (lf 1116979577059827742) (lf 9076680881059448520742) (lf 122056529404054)) (node (lf 8523341855) (lf 9298140884738121613342) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 134151224066062) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186097745982) (lf 801730896981164044) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416524453) (lf 7895918111459421437968) (lf 9224480031222948347974) (lf 12416524453)) (node (lf 1035945575865450695) (lf 8043708253324154880046) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577847527) (lf 1157555957124677668) (lf 16577847527) (lf 16577847527)) (node (lf 3195163) (lf 137447140966414) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 9076680872263355498518) (lf 40134926016521)) (node (lf 93091568025198314593337380) (lf 9150296715071022415900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033618231379) (lf 9298276018015710412876) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017742) (lf 1157562559697469558) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1252047979033067543) (lf 3187075) (lf 7305658340891777351716) (lf 1252047979033067543)) (node (lf 1531963) (lf 8855193846986918133790) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 17247092748) (lf 16711885015) (lf 16711885015)) (node (lf 16712130805) (lf 7748515291257270468616) (lf 16712130805) (lf 16712130805))) (node (node (lf 1351717) (lf 927841584031383587) (lf 9003083055948826001446) (lf 1351717)) (node (lf 499769) (lf 7527109343968265453608) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 945844442500841494) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 1125991174495322124) (lf 2105597) (lf 2105597))) (node (node (lf 59926403915789) (lf 7527091316375616405520) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 9298086853637220974644) (lf 14564270279) (lf 14564270279)) (node (lf 16712081609) (lf 1157540564095877158) (lf 16712081609) (lf 16712081609)) (node (lf 3309861) (lf 1071947978161569806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3359063) (lf 1062939679260966938) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 7600842270470639566876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368595) (lf 9372081009808703979598) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867093) (lf 738665108095483912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893321) (lf 3441023) (lf 8707745998485074772004) (lf 10268893321)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 141301337702412) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578660539) (lf 9076870015751124008968) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1368103) (lf 1135020364117164067) (lf 8781596032871411892274) (lf 1368103)) (node (lf 1515697) (lf 8855401018067335692328) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 97867339808794) (lf 1827025) (lf 1827025)) (node (lf 3449251) (lf 1098987168514752524) (lf 3449251) (lf 3449251))) (node (node (lf 11142112670088899641358) (lf 9298077826646756917264) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448781) (lf 8855392018564662329398) (lf 5436448781) (lf 5436448781)) (node (lf 1941613) (lf 1157540564901183538) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 945864778902454286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9346855575561) (lf 3342691) (lf 945853783786012698) (lf 9346855575561)) (node (lf 135801968418983) (lf 8043618171436002656284) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 10805583898) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982748852) (lf 8781325793804024987656) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 85837127663781805736280076) (lf 981868287690563608) (lf 9076870031144286797860) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 7600959365160463040542) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 90170758299662) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658288700) (lf 801723200399654924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920724719606218145828) (lf 8043465042451602014224) (lf 9076861041537218084932) (lf 10920724719606218145828)) (node (lf 117111747322053) (lf 9298140892434703007788) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 747687700647411745) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 891795194289242126) (lf 3408145) (lf 3408145))) (node (node (lf 7583703085) (lf 6198817661073102192664) (lf 7583703085) (lf 7583703085)) (node (lf 5302181903) (lf 9298086856935755857978) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 1157559257807093828) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473719) (lf 1108019656671526926) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 4630585349) (lf 3211591) (lf 7748380190965030502422) (lf 4630585349)) (node (lf 102816619602099) (lf 6346391615862070296604) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 9150512914241415659596) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735787) (lf 1157555961956515948) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12080873624) (lf 3162487) (lf 1126015363751493658) (lf 12080873624)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 1157533965012746248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 9224110701968642834440) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1318945) (lf 981877083783626787) (lf 8781541983078813581350) (lf 1318945)) (node (lf 17114325179) (lf 9298275992726942973982) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 137449758998542) (lf 8523604047) (lf 8523604047)) (node (lf 140204578824383) (lf 1062939679260966924) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6789194545579406164104) (lf 6862945479326081286160) (lf 9076870070726705397868) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9298113871936450363438) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1125990077601628196) (lf 16577781927) (lf 16577781927)) (node (lf 3326235) (lf 891802890870751246) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083657170948) (lf 3162451) (lf 8781541974282720559126) (lf 9740205152083657170948)) (node (lf 101716973740197) (lf 6862945485923151052828) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505596499) (lf 8043744299713359953998) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372026984762097385646) (lf 738665108095467528) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118209782161559) (lf 3277179) (lf 9002758795676143108132) (lf 118209782161559)) (node (lf 67623924949019) (lf 8043555122140730982430) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 17247191052) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9076680864566774104072) (lf 2056315) (lf 2056315))) (node (node (lf 10773096719422698307588) (lf 927843783054671907) (lf 7305793456577180106802) (lf 10773096719422698307588)) (node (lf 401441) (lf 8855337967672552390696) (lf 401441) (lf 401441)) (node (lf 778321) (lf 1071945232067444758) (lf 778321) (lf 778321)) (node (lf 3187075) (lf 1062947375842476044) (lf 3187075) (lf 3187075))) (node (node (lf 11068532865974057410572) (lf 7600896307069098344464) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502109321) (lf 9371927873127721943092) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664420122824) (lf 1071947981584711718) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3227943) (lf 882803388063301646) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887797112474236461060) (lf 3375457) (lf 1125990074983677978) (lf 9887797112474236461060)) (node (lf 65424633258007) (lf 8043591149838238384156) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 9372081013107238862932) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768820) (lf 891787497707782152) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437673631771) (lf 702640709056036880) (lf 7748524313849688014884) (lf 32437673631771)) (node (lf 8389107771) (lf 9297978755151535980574) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 141303216979980) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1144052860663316666) (lf 90162369511436) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1324087979945549858) (lf 1144031961552699427) (lf 9076897060438632464434) (lf 1324087979945549858)) (node (lf 2105521) (lf 9372026945722454507560) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 108862456250394) (lf 1810641) (lf 1810641)) (node (lf 3178761) (lf 1071972167417741324) (lf 3178761) (lf 3178761))) (node (node (lf 16040468655) (lf 9298086833846011674640) (lf 16040468655) (lf 16040468655)) (node (lf 59928551661581) (lf 9298140897932261146678) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1157555958064201778) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506479) (lf 1107994367903711246) (lf 3506479) (lf 3506479)))) (node (node (node (lf 44531361898505) (lf 3162479) (lf 891820483057057818) (lf 44531361898505)) (node (lf 135801968320663) (lf 9371783744745506291740) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 134151224172660) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 801715503818293256) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 981870486713819164) (lf 7305712385186817523750) (lf 1302559)) (node (lf 16980091037) (lf 9298059819944828796958) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 91268122460174) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 1107967979624251404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97318121824421) (lf 7526974222785304559632) (lf 8781596043866528170054) (lf 97318121824421)) (node (lf 125358017413317) (lf 7379517380278345973806) (lf 125358017413317) (lf 125358017413317)) (node (lf 1876165) (lf 801730896981164065) (lf 1876165) (lf 1876165)) (node (lf 3522833) (lf 1107967979624251406) (lf 3522833) (lf 3522833))) (node (node (lf 11879702701) (lf 9297870665461944008728) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 8855419042361449857082) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127393965) (lf 945864784204152902) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473723) (lf 882787994900316182) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1122313) (lf 3342663) (lf 7305712376390724501526) (lf 1122313)) (node (lf 12483723443) (lf 6862900449926877265948) (lf 12483723443) (lf 12483723443)) (node (lf 16174948559) (lf 8855401037858544992332) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735727) (lf 1126029660020228204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116560313417880) (lf 3309943) (lf 1126029657402867738) (lf 116560313417880)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 1071945231127920648) (lf 5973385289) (lf 5973385289)) (node (lf 1117028512710705334) (lf 9002758780282980319240) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 270353) (lf 1135001672419213347) (lf 8707809049979369701414) (lf 270353)) (node (lf 12819226783) (lf 7822203205952626606120) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 738672810918182934) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 801731996492808204) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1925293) (lf 8855193839290336739344) (lf 1925293) (lf 1925293)) (node (lf 12101460473106039095304) (lf 9372080992216517935150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175128745) (lf 1157522971909570598) (lf 16175128745) (lf 16175128745)) (node (lf 3473693) (lf 1098968476816801806) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110512261243017) (lf 3293523) (lf 9003083047152732979222) (lf 110512261243017)) (node (lf 12685058227) (lf 9297915703657241051164) (lf 12685058227) (lf 12685058227)) (node (lf 14363033811) (lf 9371909873022863589454) (lf 14363033811) (lf 14363033811)) (node (lf 13577380161132323012656) (lf 891787497707765768) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963870386419859607) (lf 3416479) (lf 7305712384087305895972) (lf 963870386419859607)) (node (lf 12685107379) (lf 7600842271570151194654) (lf 12685107379) (lf 12685107379)) (node (lf 51133398278171) (lf 141298384551948) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 8781541966586139164680) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125905692598437) (lf 981896874993221667) (lf 9076680887656518287410) (lf 125905692598437)) (node (lf 1564857) (lf 7896134297435675148328) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1157560354231730198) (lf 729169) (lf 729169)) (node (lf 3252619) (lf 945863679390810124) (lf 3252619) (lf 3252619))) (node (node (lf 15906218149) (lf 7600959357463881646096) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 9297996782744185028662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664419893416) (lf 1157560355305472038) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3375401) (lf 1125997771565187086) (lf 3375401) (lf 3375401)))) (node (node (node (lf 43432789811215) (lf 3490145) (lf 945847186716147738) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449557) (lf 9298239996915272777818) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 1098953083653832712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270046982769180699) (lf 837748699420712976) (lf 9076689887159191650340) (lf 1270046982769180699)) (node (lf 4094009373) (lf 7600896314765679738910) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 141303753916428) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 108856348885004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100067236446375) (lf 1144034160575987747) (lf 9002902928456405270596) (lf 100067236446375)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 129753177489434) (lf 2105561) (lf 2105561)) (node (lf 3178765) (lf 1099008059235991564) (lf 3178765) (lf 3178765))) (node (node (lf 16040583343) (lf 9298239956233342550032) (lf 16040583343) (lf 16040583343)) (node (lf 120960239378628) (lf 9372062982216054931510) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507057873101) (lf 1157562555134066738) (lf 132507057873101) (lf 132507057873101)) (node (lf 3277107) (lf 1098993765584617486) (lf 3277107) (lf 3277107)))) (node (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 1098986069003108378) (lf 82209907429036952849072136)) (node (lf 9076626847213796245654) (lf 8043699236229295472668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 88519812956168) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975031351) (lf 1062924286098096136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 810734797835231262) (lf 9002812839971183280166) (lf 34636696870927)) (node (lf 4228341807) (lf 8855364983772758523934) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 107762944606222) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 97859890528268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97318121824393) (lf 9297861653864642740240) (lf 9003074066341757288518) (lf 97318121824393)) (node (lf 47834058006599) (lf 9371783754641110941742) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 882795697723179044) (lf 15906676901) (lf 15906676901)) (node (lf 3293463) (lf 97859890528270) (lf 3293463) (lf 3293463))) (node (node (lf 11879686313) (lf 9297915701458217795608) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200838) (lf 9372026955618059157562) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9298240007368015970476) (lf 1157554859894734918) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408193) (lf 1107967979624284182) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 40133852209157) (lf 3162443) (lf 7305793441184017317910) (lf 40133852209157)) (node (lf 33538661834789) (lf 7822131141761518780444) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 9371927886321861476428) (lf 14027399313) (lf 14027399313)) (node (lf 131407411798191) (lf 1157562559160598638) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47832447000599) (lf 3449251) (lf 1126034055449444378) (lf 47832447000599)) (node (lf 16711622837) (lf 7600815249972386922526) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 1107974028146950152) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 7305712368694143107080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319057) (lf 981880382318559267) (lf 9224317884044176670758) (lf 1319057)) (node (lf 516157) (lf 7822239234749645635624) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1157522970835828758) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 1062940778772611084) (lf 1056893) (lf 1056893))) (node (node (lf 1925307) (lf 7600842263873569800208) (lf 1925307) (lf 1925307)) (node (lf 13490512069) (lf 7600977391653600460852) (lf 13490512069) (lf 13490512069)) (node (lf 16175112361) (lf 1157533967026012198) (lf 16175112361) (lf 16175112361)) (node (lf 3490079) (lf 882796790993436686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109962438312073) (lf 3424597) (lf 801730896981164058) (lf 109962438312073)) (node (lf 16443154611) (lf 8043555121041219354652) (lf 16443154611) (lf 16443154611)) (node (lf 64327135158341) (lf 9371927887421373104206) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194321) (lf 1107960283042775048) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 9076599815166644076580) (lf 10330428900450345598984)) (node (lf 138001528610995) (lf 6862999530218191224862) (lf 138001528610995) (lf 138001528610995)) (node (lf 8255135827) (lf 141300398063628) (lf 8255135827) (lf 8255135827)) (node (lf 140204713140459) (lf 8781596009781667708936) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1026919682631073957) (lf 963883575726948387) (lf 8781541989675883348018) (lf 1026919682631073957)) (node (lf 1548473) (lf 7896161319033439420456) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 90168610816026) (lf 663585) (lf 663585)) (node (lf 3318163) (lf 1126007667169984524) (lf 3318163) (lf 3318163))) (node (node (lf 1062952877965025444) (lf 9298059812248247402512) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 22146564172) (lf 7896134305132256542774) (lf 22146564172) (lf 22146564172)) (node (lf 1941739) (lf 1157532868319674418) (lf 1941739) (lf 1941739)) (node (lf 3522857) (lf 1071964470836232206) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1216014782356914191) (lf 3195235) (lf 1107976775717404698) (lf 1216014782356914191)) (node (lf 101717107859607) (lf 7527109337371195686940) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 6124994647185017716744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 981863889644052496) (lf 9076743930354720194596) (lf 1286173)) (node (lf 12685107373) (lf 8855274911780210950174) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 141297310679054) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 134148203331596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 126456052433063) (lf 5756068777307456864272) (lf 8781596042767016542276) (lf 126456052433063)) (node (lf 1459212463857270853) (lf 8043699245025388494892) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 134151224066074) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211535) (lf 738672804676943886) (lf 3211535) (lf 3211535))) (node (node (lf 3288719401) (lf 6198808653873847435288) (lf 3288719401) (lf 3288719401)) (node (lf 1062970472298815684) (lf 8043699252721969889338) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307900154029) (lf 1062957275004371012) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424565) (lf 1126029657402867726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 114359947894920) (lf 3441009) (lf 1062958370958917658) (lf 114359947894920)) (node (lf 3825655861) (lf 8043708243428550230044) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 738678858701897736) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672231) (lf 1125974681820807176) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 86441664369572614550798358) (lf 927828389891694622) (lf 7748515307749944885286) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 8855392005370522796062) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 141301337702414) (lf 1826911) (lf 1826911)) (node (lf 69827243729007) (lf 129749620047884) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11342766217) (lf 6862900443329807499280) (lf 9076870049835984470086) (lf 11342766217)) (node (lf 179226167328839) (lf 7600977388355065577518) (lf 179226167328839) (lf 179226167328839)) (node (lf 1958119) (lf 891802894830452772) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 129749620047886) (lf 3424537) (lf 3424537))) (node (node (lf 16174686377) (lf 8043618169236979400728) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065200838) (lf 9371873840927309676616) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574799) (lf 1126008769299300422) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522881) (lf 7231862349700968775702) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 17314365444) (lf 3293509) (lf 9224110709665224228886) (lf 17314365444)) (node (lf 1378131176279400482) (lf 9372026936926361485336) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7583965261) (lf 7822347340931912024140) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740367253550) (lf 1157560358258262098) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14295474329) (lf 3178869) (lf 1071972167417741338) (lf 14295474329)) (node (lf 3825639449) (lf 8043744272225569259548) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 882794046778015752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 7748371176069194350600) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 999903581619609750) (lf 1134993975837745182) (lf 9224254833649393369126) (lf 999903581619609750)) (node (lf 12819325111) (lf 9371927861033094037534) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 141303619682318) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711701987074490430) (lf 882795691481792524) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11342749833) (lf 8043492064049366286352) (lf 8781713144053909782610) (lf 11342749833)) (node (lf 126457663258823) (lf 9150512897748741242926) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040911047) (lf 1157559255659610148) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 747687700647411726) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 9224254824853300346902) (lf 40134926082057)) (node (lf 11363716799950966136882) (lf 9297870667660967264284) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157846528083) (lf 9372062994310682837068) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762366017710) (lf 74767730311176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047979033116695) (lf 3195259) (lf 7748380198661611896868) (lf 1252047979033116695)) (node (lf 67624059232283) (lf 9297915704756752678942) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 88520752545804) (lf 14564384921) (lf 14564384921)) (node (lf 16712130745) (lf 8707745983091911983112) (lf 16712130745) (lf 16712130745))) (node (node (lf 29140078370853) (lf 981884780365135907) (lf 9224443984833743274022) (lf 29140078370853)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 9371950412022486253726) (lf 1157540563022135318) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105593) (lf 882803388063301644) (lf 2105593) (lf 2105593))) (node (node (lf 59927477723149) (lf 7896026197850478526480) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 9371873829932193398836) (lf 13490512009) (lf 13490512009)) (node (lf 16712081577) (lf 1062940782329954342) (lf 16712081577) (lf 16712081577)) (node (lf 3326245) (lf 1098969576328445966) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42333143965709) (lf 3424599) (lf 1071946878649925658) (lf 42333143965709)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 9298140914424935563348) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 747672307484442632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877015) (lf 3473791) (lf 8781532974780047196196) (lf 14563877015)) (node (lf 4094124085) (lf 7527091324072197799966) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 129753177489420) (lf 138003676356819) (lf 138003676356819)) (node (lf 138004481663163) (lf 9224443968341068857352) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 30239724216359) (lf 1144027563506122787) (lf 8781713126461723738162) (lf 30239724216359)) (node (lf 1515681) (lf 9298122875837170237480) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 141299189956634) (lf 2105567) (lf 2105567)) (node (lf 3482023) (lf 1107994367903711244) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567662002214) (lf 9371864802941729341456) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315497029) (lf 9298113876334496874550) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 1062947379399721010) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408175) (lf 1062958370958917646) (lf 3408175) (lf 3408175)))) (node (node (node (lf 26939175854093) (lf 3178861) (lf 1062947375842476058) (lf 26939175854093)) (node (lf 135801968418967) (lf 8855274910680699322396) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 141300398063649) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982617780) (lf 9224047651573859532808) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164998020239958028) (lf 711654505380560924) (lf 9224443983734231646244) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 7896107270340352737310) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 90168610816014) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 882787994900283404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10920688686960707141640) (lf 5829873768000938803216) (lf 9076870048736472842308) (lf 10920688686960707141640)) (node (lf 125907840344261) (lf 9372026947921477763116) (lf 125907840344261) (lf 125907840344261)) (node (lf 15705358564) (lf 747687708901818404) (lf 15705358564) (lf 15705358564)) (node (lf 3440913) (lf 1062931982679457806) (lf 3440913) (lf 3440913))) (node (node (lf 3288670225) (lf 6862900447727854010392) (lf 3288670225) (lf 3288670225)) (node (lf 6375989263) (lf 9371873833230728282170) (lf 6375989263) (lf 6375989263)) (node (lf 132507057627309) (lf 1157560357318737988) (lf 132507057627309) (lf 132507057627309)) (node (lf 3522871) (lf 1126034055449444366) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 2483134469) (lf 3227975) (lf 8707610882799672016918) (lf 2483134469)) (node (lf 102266796671155) (lf 6420178592157042720796) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 9298086866831360507980) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 1099008062255956076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14228357272) (lf 3211639) (lf 1071986461069115418) (lf 14228357272)) (node (lf 8120639513) (lf 9371927859933582409756) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 945844441561317384) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371723990) (lf 6567788562548890320904) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270367) (lf 918828887084204067) (lf 9002902911963730853926) (lf 270367)) (node (lf 12819292335) (lf 9372080983420424912926) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 141304022384654) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106334) (lf 1071946878649925644) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550791341) (lf 7379454313390888255504) (lf 9224444023316650246252) (lf 12550791341)) (node (lf 44535120453701) (lf 9371927869829187059758) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1125990075454144548) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 945846087204503566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001391241) (lf 3195219) (lf 9002902903167637831702) (lf 92919001391241)) (node (lf 12416622771) (lf 7600815248872875294748) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 8855401038958056620110) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372022478413690945710) (lf 747672307484426248) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 118209782210711) (lf 3309947) (lf 9076545771971115532324) (lf 118209782210711)) (node (lf 11584834534455804051482) (lf 6862972508620426952734) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564270233) (lf 90170758299660) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 9224254817156718952456) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10773132748219717271556) (lf 981886979388424227) (lf 7748515314347014651954) (lf 10773132748219717271556)) (node (lf 1056817) (lf 9298059825442386935848) (lf 1056817) (lf 1056817)) (node (lf 778273) (lf 1098966829831716886) (lf 778273) (lf 778273)) (node (lf 3195139) (lf 1071954575231434764) (lf 3195139) (lf 3195139))) (node (node (lf 11879686309) (lf 8043618164838932889616) (lf 11879686309) (lf 11879686309)) (node (lf 13490495625) (lf 9372026952319524274228) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664420122792) (lf 1157555957258895398) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3260711) (lf 891810587452260366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797121270329483268) (lf 3408225) (lf 801731996492808218) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 6863008536317934354460) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 9372026971011221946454) (lf 14295916741) (lf 14295916741)) (node (lf 1675405039931916340) (lf 945830694041534472) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029859676187) (lf 711647908310794256) (lf 8707755005684329529380) (lf 50029859676187)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 137453853442267) (lf 134151224066060) (lf 137453853442267) (lf 137453853442267)) (node (lf 1135045110511911098) (lf 91262015356940) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1324087980348203042) (lf 1080983764853276707) (lf 7748524331441874059332) (lf 1324087980348203042)) (node (lf 2105505) (lf 9372080988917983051816) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 141300532297754) (lf 2105565) (lf 2105565)) (node (lf 3211529) (lf 1108000964973576204) (lf 3211529) (lf 3211529))) (node (node (lf 131403519221927) (lf 9371873810140984098832) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 9371927874227233570870) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441600868428) (lf 1157559256599134258) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162419) (lf 1126008766681628686) (lf 3162419) (lf 3162419)))) (node (node (node (lf 26939175837705) (lf 3211631) (lf 945863679390810138) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 8043681221830785957916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 137449759055994) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511255) (lf 882780298318921736) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 1134992876326117404) (lf 7748434242956652068902) (lf 17044242358287)) (node (lf 9298010295745849426076) (lf 7600977379558972555294) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853149) (lf 141298384551950) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 1125982378402168844) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101716168335525) (lf 7600761199080276983824) (lf 9076743949046417866822) (lf 101716168335525)) (node (lf 125358554284229) (lf 9371765740242601426990) (lf 125358554284229) (lf 125358554284229)) (node (lf 1876133) (lf 801730904430362660) (lf 1876133) (lf 1876133)) (node (lf 3211543) (lf 1125982378402168846) (lf 3211543) (lf 3211543))) (node (node (lf 11879702697) (lf 6862945483724127797272) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 9150566947541339553850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167116) (lf 945864782056669254) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506491) (lf 891795194289274902) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 13745036271621) (lf 3408201) (lf 8781451902290172985366) (lf 13745036271621)) (node (lf 12483739827) (lf 7379409283991684235292) (lf 12483739827) (lf 12483739827)) (node (lf 14027448465) (lf 9298122895628379537484) (lf 14027448465) (lf 14027448465)) (node (lf 132507191861423) (lf 1157562559026380908) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1237015) (lf 3375481) (lf 1108016358136594458) (lf 1237015)) (node (lf 16711622839) (lf 6420223629252828135454) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 1157555955245629448) (lf 8120901717) (lf 8120901717)) (node (lf 1144050110474928310) (lf 9076545756577952743432) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319071) (lf 918829986595848227) (lf 8781596026274342125606) (lf 1319071)) (node (lf 17114325167) (lf 9297942731852075089960) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 747686058896179222) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 882796790993436684) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1532079) (lf 8043555114444149587984) (lf 1532079) (lf 1532079)) (node (lf 12101460473106039078920) (lf 9371765743541136310324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999689) (lf 882796797234806822) (lf 16711999689) (lf 16711999689)) (node (lf 3490077) (lf 1107975676205760526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92369178460297) (lf 3342675) (lf 9224443976037650251798) (lf 92369178460297)) (node (lf 134702859460787) (lf 9371702679952213475356) (lf 134702859460787) (lf 134702859460787)) (node (lf 14631469267) (lf 8855419053356566134862) (lf 14631469267) (lf 14631469267)) (node (lf 13577380161132188794928) (lf 945830694041518088) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117659959230615) (lf 3441021) (lf 7748434241857140441124) (lf 117659959230615)) (node (lf 138001394393267) (lf 8043564129339985739806) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 97867339808780) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702429936701104218) (lf 9076689871766028861448) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 125906229469349) (lf 1080976068271767587) (lf 9224254840246463135794) (lf 125906229469349)) (node (lf 1564849) (lf 8855364989270316662824) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1125988427595989014) (lf 1056857) (lf 1056857)) (node (lf 3260675) (lf 1062957271447273484) (lf 3260675) (lf 3260675))) (node (node (lf 15906349229) (lf 7896107262643771342864) (lf 15906349229) (lf 15906349229)) (node (lf 6107553869) (lf 9371846809433940754486) (lf 6107553869) (lf 6107553869)) (node (lf 1117024664285675688) (lf 1125991177113255974) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3424553) (lf 891820483057057806) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43433863553039) (lf 3514795) (lf 1062940778772611098) (lf 43433863553039)) (node (lf 101717107957927) (lf 9297978754052024352796) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 9372026973210245202010) (lf 14832804037) (lf 14832804037)) (node (lf 136905641205941) (lf 1125974681820708872) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1270064574955225115) (lf 918813493921341456) (lf 9224263839749136498724) (lf 1270064574955225115)) (node (lf 8389107757) (lf 7822257243650597011486) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 137449758998540) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 115454223958028) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1035927981531660455) (lf 1135039055815114787) (lf 9076689904751377694788) (lf 1035927981531660455)) (node (lf 42336097181701) (lf 7527109346167288709164) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777825) (lf 141303082745882) (lf 1777825) (lf 1777825)) (node (lf 3244301) (lf 1126029657402867724) (lf 3244301) (lf 3244301))) (node (node (lf 131404458746023) (lf 9372026932528314974224) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756332400836) (lf 9372080996614564446262) (lf 129756332400836) (lf 129756332400836)) (node (lf 132507057873069) (lf 891820489163980868) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309875) (lf 1126015363751493646) (lf 3309875) (lf 3309875)))) (node (node (node (lf 82209907429036952849055752) (lf 3309935) (lf 1107993268392067098) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 725162012505718792) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923154006) (lf 1071931485487054856) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52228882915343) (lf 819741997224189982) (lf 9076599816266155704358) (lf 52228882915343)) (node (lf 4228341791) (lf 9298086841542593069086) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 141300398063630) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 107756703137804) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879653543) (lf 9371648630159615164432) (lf 9076861042636729712710) (lf 11879653543)) (node (lf 1468220762757857351) (lf 7600959373956556062766) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547845) (lf 1157532867380150308) (lf 16443547845) (lf 16443547845)) (node (lf 3326231) (lf 107756703137806) (lf 3326231) (lf 3326231))) (node (node (lf 11879686289) (lf 7600842268271616311320) (lf 11879686289) (lf 11879686289)) (node (lf 122059751022790) (lf 9371864833728054919240) (lf 122059751022790) (lf 122059751022790)) (node (lf 9298226494919463764140) (lf 1157555959406379078) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440961) (lf 1125982378402201622) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 40134925950981) (lf 3195211) (lf 7748515298953851863062) (lf 40134925950981)) (node (lf 64325524299827) (lf 7895918118056491204636) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 9150666036628746534988) (lf 16174948497) (lf 16174948497)) (node (lf 140203773452495) (lf 1157560360539963508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447049751) (lf 3473785) (lf 1126035154961088538) (lf 47832447049751)) (node (lf 12416524441) (lf 7822176178857304195102) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 1157560353292206088) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 7748434226463977652232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 1080959575597105187) (lf 8781713119864653971494) (lf 303139)) (node (lf 516153) (lf 8855256902879259574312) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 882794047717539862) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 1071947978161569804) (lf 1056889) (lf 1056889))) (node (node (lf 128655344124076) (lf 8043564121643404345360) (lf 128655344124076) (lf 128655344124076)) (node (lf 110514274869385) (lf 9298077846437966217268) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711983305) (lf 945847186716147745) (lf 16711983305) (lf 16711983305)) (node (lf 3522847) (lf 891803990382395406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294652559497) (lf 3473749) (lf 882795691481792538) (lf 900812294652559497)) (node (lf 12416622757) (lf 9297933718055750565916) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 9150666037728258162766) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175177937) (lf 1125974681820692488) (lf 16175177937) (lf 16175177937))) (node (node (lf 10330573028833030774806) (lf 3359103) (lf 9224173767756588924964) (lf 10330573028833030774806)) (node (lf 16845889723) (lf 7600869293167915466782) (lf 16845889723) (lf 16845889723)) (node (lf 6107586587) (lf 108862456250380) (lf 6107586587) (lf 6107586587)) (node (lf 139105067163867) (lf 9076743914961557405704) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 125355869667493) (lf 981897974504865827) (lf 9002902918560800620594) (lf 125355869667493)) (node (lf 1548465) (lf 8855392010868080934952) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 141298250317850) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326211) (lf 945864778902454284) (lf 3326211) (lf 3326211))) (node (node (lf 1433647) (lf 7600977371862391160848) (lf 1433647) (lf 1433647)) (node (lf 22146662476) (lf 8855364996966898057270) (lf 22146662476) (lf 22146662476)) (node (lf 16846282987) (lf 891810593559330866) (lf 16846282987) (lf 16846282987)) (node (lf 3375405) (lf 1098986069003108366) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1216014783430656015) (lf 3228003) (lf 1125991174495322138) (lf 1216014783430656015)) (node (lf 105015642841255) (lf 7600896313666168111132) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003847) (lf 9372081032898448162936) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 6567716504954852261896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 33537051025421) (lf 1080943082922598416) (lf 9224317882944665042980) (lf 33537051025421)) (node (lf 12685107357) (lf 9150422816960100646942) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 10804740110) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 82465117093900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1384489) (lf 5829855753602429288464) (lf 9076743947946906239044) (lf 1384489)) (node (lf 1459208065542299652) (lf 9298077842039919706156) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2900002) (lf 135250735710234) (lf 2900002) (lf 2900002)) (node (lf 3244303) (lf 747680004065902606) (lf 3244303) (lf 3244303))) (node (node (lf 3288719377) (lf 6862891440528599253016) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9298077849736501100602) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 1157554859760517188) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 1099009158747635726) (lf 3359031) (lf 3359031)))) (node (node (node (lf 114361021759633) (lf 3457393) (lf 1071965570347876378) (lf 114361021759633)) (node (lf 3825655849) (lf 8855364982673246896156) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068439) (lf 1157515273314795528) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672215) (lf 6125057697579801018376) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798350) (lf 963857187447529502) (lf 8707745999584586399782) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 8043744273325080887326) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 129753177489422) (lf 6376087639) (lf 6376087639)) (node (lf 69826975227999) (lf 130849265893388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318121808009) (lf 7379409277394614468624) (lf 9224444002425929318470) (lf 97318121808009)) (node (lf 118211393167559) (lf 8043699246124900122670) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023655) (lf 1157533966891794468) (lf 2023655) (lf 2023655)) (node (lf 3473689) (lf 130849265893390) (lf 3473689) (lf 3473689))) (node (node (lf 16174686353) (lf 9298059816646293913624) (lf 16174686353) (lf 16174686353)) (node (lf 130856783569094) (lf 9298113886230101524552) (lf 130856783569094) (lf 130856783569094)) (node (lf 69826572574767) (lf 1157562556476244038) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 872488965) (lf 3342661) (lf 6567788570245471715350) (lf 872488965)) (node (lf 1378133375302656034) (lf 9372080980121890029592) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436448785) (lf 8043708269816829296716) (lf 5436448785) (lf 5436448785)) (node (lf 1648379043718479918) (lf 1126015366369067090) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14295670937) (lf 3277173) (lf 1098993765584617498) (lf 14295670937)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 1157532865501102088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 8781388844198808289288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122058542678175) (lf 1144001175226703902) (lf 7748524314949199642662) (lf 122058542678175)) (node (lf 12819325103) (lf 9298239963929923944478) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 135250735710222) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889967) (lf 891802890870751244) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879653513) (lf 8855148803294062952464) (lf 9003074072938827055186) (lf 11879653513)) (node (lf 126458200129735) (lf 9298086850338686091310) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911015) (lf 1157560355171254308) (lf 16040911015) (lf 16040911015)) (node (lf 3277083) (lf 801730896981164046) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098951421956) (lf 3359055) (lf 7748524306153106620438) (lf 9740061028098951421956)) (node (lf 11363716797751741530148) (lf 9371657643955939688476) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 185823237144659) (lf 9372081008709192351820) (lf 185823237144659) (lf 185823237144659)) (node (lf 8855513644349823500462) (lf 675614712372756488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615985504407) (lf 3219847) (lf 8707610890496253411364) (lf 100615985504407)) (node (lf 34638576115739) (lf 6862963501421172195358) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368585) (lf 141297310679052) (lf 14564368585) (lf 14564368585)) (node (lf 16712114393) (lf 8781532959386884407304) (lf 16712114393) (lf 16712114393))) (node (node (lf 29139809902597) (lf 1144014369366392867) (lf 9076897053841562697766) (lf 29139809902597)) (node (lf 466993) (lf 7600959370658021179432) (lf 466993) (lf 466993)) (node (lf 778333) (lf 1062938032812687382) (lf 778333) (lf 778333)) (node (lf 2105585) (lf 891810587452260364) (lf 2105585) (lf 2105585))) (node (node (lf 11068316686594672459788) (lf 9371765723749927010320) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399365) (lf 9150566944242804670516) (lf 14027399365) (lf 14027399365)) (node (lf 16174882985) (lf 1157554857747251238) (lf 16174882985) (lf 16174882985)) (node (lf 3162407) (lf 1107976775717404686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3539287) (lf 1098968476816801818) (lf 42334217707533)) (node (lf 30239992635415) (lf 8043564128240474112028) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206611) (lf 9298239993616737894484) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 801715503818194952) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416393353) (lf 3506559) (lf 9076680879959936892964) (lf 12416393353)) (node (lf 4094124077) (lf 7896026205547059920926) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051474) (lf 141303082745868) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1144052860663447770) (lf 9224479997138087886856) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10846928735012546469922) (lf 981902372551442467) (lf 9224434984231558283314) (lf 10846928735012546469922)) (node (lf 2105529) (lf 9371909852132142661672) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 107762944606234) (lf 1826977) (lf 1826977)) (node (lf 3514795) (lf 1126008766681628684) (lf 3514795) (lf 3514795))) (node (node (lf 11142328850567662002190) (lf 8043708236831480463376) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5167947789) (lf 9371900852629469298742) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930605) (lf 1157554858552557618) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440943) (lf 1071965570347876366) (lf 3440943) (lf 3440943)))) (node (node (node (lf 44531361898509) (lf 3309933) (lf 1107983372787269658) (lf 44531361898509)) (node (lf 105015642742935) (lf 9150422815860589019164) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 141303082745889) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027413064843444) (lf 738665108095582216) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14832607389) (lf 774704900767768604) (lf 9224480012531250675748) (lf 14832607389)) (node (lf 12684992669) (lf 8043681222930297585694) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 141298250317838) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792886373586534460) (lf 891795194289242124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10920724719606218145800) (lf 6198808649475800924176) (lf 9224480030123436720196) (lf 10920724719606218145800)) (node (lf 1026937276964864197) (lf 9372080991117006307372) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941733) (lf 747687706754334756) (lf 1941733) (lf 1941733)) (node (lf 3457297) (lf 1071939182068416526) (lf 3457297) (lf 3457297))) (node (node (lf 7583703081) (lf 7895918115857467949080) (lf 7583703081) (lf 7583703081)) (node (lf 7449731087) (lf 8043735281518988918842) (lf 7449731087) (lf 7449731087)) (node (lf 139104127590605) (lf 1126007669787672644) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359035) (lf 738672804676976662) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 4630618117) (lf 3260743) (lf 9224119716864478986262) (lf 4630618117)) (node (lf 102266796671155) (lf 6641539521041959993372) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 8043735291414593568844) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 1157559260491448428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14228553880) (lf 3252619) (lf 1099008059235991578) (lf 14228553880)) (node (lf 12416639157) (lf 9298239962830412316700) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1157540562082611208) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371723958) (lf 7231871349203642138632) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 270365) (lf 981879282806915107) (lf 9076689888258703278118) (lf 270365)) (node (lf 12819292319) (lf 6715398561528040243240) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 88520752578582) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106302) (lf 1107975676205760524) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433773) (lf 7600815242275805528080) (lf 9224471046013926146158) (lf 1433773)) (node (lf 40136939708425) (lf 9298239972726016966702) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 1157562554194542628) (lf 16712081639) (lf 16712081639)) (node (lf 3391773) (lf 1062939679260966926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187435657) (lf 3227987) (lf 9076689879462610255894) (lf 110511187435657)) (node (lf 134702591025331) (lf 7822176177757792567324) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 9150548944137946316878) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 801715503818178568) (lf 1974385) (lf 1974385))) (node (node (lf 100066162573463) (lf 3375485) (lf 9224119724561060380708) (lf 100066162573463)) (node (lf 11585104751533025091634) (lf 7379481342685233922078) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711884953) (lf 141298250317836) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 7748524298456525225992) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10773132750418740527108) (lf 981894675969933347) (lf 8707746006181656166450) (lf 10773132750418740527108)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1157559254720086038) (lf 761945) (lf 761945)) (node (lf 3219847) (lf 1125997771565187084) (lf 3219847) (lf 3219847))) (node (node (lf 15906250925) (lf 9297996761853464100880) (lf 15906250925) (lf 15906250925)) (node (lf 14027399305) (lf 9372080995515052818484) (lf 14027399305) (lf 14027399305)) (node (lf 1080990369708572840) (lf 1098969579348983846) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3309863) (lf 945853783786012686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887797121271134789636) (lf 3440993) (lf 882796790993436698) (lf 9887797121271134789636)) (node (lf 93694038668630720082395158) (lf 7896026204447548293148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416787) (lf 9298276023513268551766) (lf 16443416787) (lf 16443416787)) (node (lf 1675407238955171892) (lf 1062924286097997832) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738724379) (lf 774698303698001936) (lf 8781541981979301953572) (lf 50031738724379)) (node (lf 4094074909) (lf 7379535385880762466334) (lf 4094074909) (lf 4094074909)) (node (lf 137453719216338) (lf 141303619682316) (lf 137453719216338) (lf 137453719216338)) (node (lf 1144052309766652090) (lf 97859890429964) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 100617059377319) (lf 1117012562409111587) (lf 8707755023276515573828) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 8855220876281263800364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 115459526115354) (lf 1810593) (lf 1810593)) (node (lf 3293449) (lf 1126015363751493644) (lf 3293449) (lf 3293449))) (node (node (lf 12819226791) (lf 8855391997673941401616) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 9298239977124063477814) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639371844329504812) (lf 1107983375673507890) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3195187) (lf 1062964968028782606) (lf 3195187) (lf 3195187)))) (node (node (node (lf 44533509398537) (lf 3244399) (lf 1062957271447273498) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 9298059818845317169180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 88519812939784) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511223) (lf 891787497707880456) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 774706000279396382) (lf 8707664934791293583398) (lf 34636696870935)) (node (lf 1564735) (lf 8043699237328807100446) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 97867339808782) (lf 14832804045) (lf 14832804045)) (node (lf 139105067049149) (lf 90162369609740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 92919941079177) (lf 8043483056850111528976) (lf 9224317901636362715206) (lf 92919941079177)) (node (lf 125358554316997) (lf 8043618181331607306286) (lf 125358554316997) (lf 125358554316997)) (node (lf 16443613413) (lf 801730902282879012) (lf 16443613413) (lf 16443613413)) (node (lf 3227927) (lf 90162369609742) (lf 3227927) (lf 3227927))) (node (node (lf 11879702673) (lf 8043537104443686584344) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 9298140900131284402234) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167084) (lf 1157540566243360838) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3350935) (lf 945838390623027222) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 22541129293829) (lf 3457353) (lf 9002812831175090257942) (lf 22541129293829)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8855419052257054507084) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485263) (lf 1157559260625666158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 30238650343447) (lf 3408249) (lf 1126030756914511898) (lf 30238650343447)) (node (lf 12416622761) (lf 6862945487022662680606) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 1098966828892192776) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 9224119709167897591816) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 927837185984806947) (lf 9002956955159259398182) (lf 1319069)) (node (lf 17114325151) (lf 9371729708147047514152) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1157516373765963798) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 891803990382395404) (lf 2105473) (lf 2105473))) (node (node (lf 15772115119) (lf 7379481334988652527632) (lf 15772115119) (lf 15772115119)) (node (lf 114912455614661) (lf 7600896326860307644468) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999657) (lf 1157532867514368038) (lf 16711999657) (lf 16711999657)) (node (lf 3359007) (lf 1125990074983677966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109961364504713) (lf 3375445) (lf 9224480004834669281302) (lf 109961364504713)) (node (lf 12148170917) (lf 6862963500321660567580) (lf 12148170917) (lf 12148170917)) (node (lf 14631485651) (lf 9150566958536455831630) (lf 14631485651) (lf 14631485651)) (node (lf 16175194349) (lf 1062924286097981448) (lf 16175194349) (lf 16175194349))) (node (node (lf 117659959279767) (lf 3473789) (lf 8707664933691781955620) (lf 117659959279767)) (node (lf 16845873339) (lf 8855220868584682405918) (lf 16845873339) (lf 16845873339)) (node (lf 6376087579) (lf 141299189956620) (lf 6376087579) (lf 6376087579)) (node (lf 1702428837122097210) (lf 9224263824355973709832) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125906229502117) (lf 1135019264605519907) (lf 7748524321546269409330) (lf 125906229502117)) (node (lf 1564833) (lf 9298086847040151207976) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 90162369667098) (lf 729121) (lf 729121)) (node (lf 3285391) (lf 1071964470836232204) (lf 3285391) (lf 3285391))) (node (node (lf 130304007577765) (lf 8043681215233716191248) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459019852) (lf 9298077847537477845046) (lf 181425459019852) (lf 181425459019852)) (node (lf 16040960235) (lf 1157562554328760358) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 945863679390810126) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863667727) (lf 3539297) (lf 1071947978161569818) (lf 43433863667727)) (node (lf 101717107957911) (lf 9371765730346996776988) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416773) (lf 9298276025712291807322) (lf 16443416773) (lf 16443416773)) (node (lf 136905641074869) (lf 675614712641273864) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270064576834273307) (lf 927820693310300176) (lf 8707809048879858073636) (lf 1270064576834273307)) (node (lf 8389107741) (lf 7896044219945569435678) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 141304022384652) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 129749619949580) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 126455515512999) (lf 1144046255204073507) (lf 9224263857341322543172) (lf 126455515512999)) (node (lf 46734143692805) (lf 8043618180232095678508) (lf 46734143692805) (lf 46734143692805)) (node (lf 2105553) (lf 130852689133594) (lf 2105553) (lf 2105553)) (node (lf 3293453) (lf 1108016358136594444) (lf 3293453) (lf 3293453))) (node (node (lf 1071961176731410598) (lf 9372080975723843518480) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137731789) (lf 8043681238323460374586) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104127639757) (lf 1157533969039278148) (lf 139104127639757) (lf 139104127639757)) (node (lf 3326259) (lf 1071986461069115406) (lf 3326259) (lf 3326259)))) (node (node (node (lf 114910844559497) (lf 3375473) (lf 1126007667169984538) (lf 114910844559497)) (node (lf 9076653868811560468630) (lf 9371864809538799108124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1157507576733286408) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684412239320891446) (lf 1098953083653931016) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431771) (lf 837756396002107422) (lf 9224173768856100552742) (lf 52231030431771)) (node (lf 8523341883) (lf 9371873817837565493278) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 141300532297742) (lf 14832738461) (lf 14832738461)) (node (lf 9445872510601273245884) (lf 108856348983308) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101716168335497) (lf 6198817656675055681552) (lf 9224434995226674561094) (lf 101716168335497)) (node (lf 179225630408775) (lf 8855337970971087274030) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 891802890870751265) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 108856348983310) (lf 3375385) (lf 3375385))) (node (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 130855844044998) (lf 8855365006862502707272) (lf 130855844044998) (lf 130855844044998)) (node (lf 9298240007367613317292) (lf 1157559257941311558) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473729) (lf 6125057705276382412822) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 22541666230281) (lf 3244363) (lf 8707745990788493377558) (lf 22541666230281)) (node (lf 64324987412517) (lf 8043492070646436053020) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 9298239989218691383372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203773452463) (lf 1157562559563251828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252030385236410391) (lf 3506553) (lf 6567788577942053109796) (lf 1252030385236410391)) (node (lf 16711622825) (lf 7895963155152276619294) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 1125988426656464904) (lf 14564384981) (lf 14564384981)) (node (lf 13872528070710259286072) (lf 9224173752363426136072) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 319523) (lf 1144009971319816227) (lf 9003074048749571244070) (lf 319523)) (node (lf 516145) (lf 9297978760649094119464) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 891801246972297238) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 1098969576328445964) (lf 1056881) (lf 1056881))) (node (node (lf 1417261) (lf 8855220860888101011472) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 9371864822732938641460) (lf 14027399367) (lf 14027399367)) (node (lf 16711983273) (lf 945847192018108454) (lf 16711983273) (lf 16711983273)) (node (lf 3178789) (lf 945847186716147726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 15944059559941) (lf 3490133) (lf 891802890870751258) (lf 15944059559941)) (node (lf 12685058213) (lf 6715398554930970476572) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 9298239990318203011150) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445818464107209818288) (lf 675614712372772872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 7305793448880598712356) (lf 84628054252200188107210760)) (node (lf 16845856947) (lf 8043591150937750011934) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694811) (lf 141300532297740) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578791643) (lf 9224317867551502254088) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 125356406538405) (lf 1080977167783411747) (lf 9224263847445717893170) (lf 125356406538405)) (node (lf 1548449) (lf 9298113868637915480104) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 91270269943834) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1062958370958917644) (lf 3350935) (lf 3350935))) (node (node (lf 61026184060967) (lf 7896125277042280857616) (lf 61026184060967) (lf 61026184060967)) (node (lf 22146662478) (lf 9150512902146787754038) (lf 22146662478) (lf 22146662478)) (node (lf 1958123) (lf 1157533967831318578) (lf 1958123) (lf 1958123)) (node (lf 3391789) (lf 1107993268392067086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1216014783430770703) (lf 3260771) (lf 882803388063301658) (lf 1216014783430770703)) (node (lf 105015642841239) (lf 7822257242551085383708) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 10805583884) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705544077493) (lf 7231799291609604079624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 51129237069837) (lf 1134986279256350736) (lf 9003074047650059616292) (lf 51129237069837)) (node (lf 16980091067) (lf 9297996769550045495326) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 17247191054) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419804) (lf 738672804676943884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 22542605918217) (lf 6198790635077291409424) (lf 9224317900536851087428) (lf 22542605918217)) (node (lf 1459212463588810756) (lf 9371864818334892130348) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1892581) (lf 137449758998554) (lf 1892581) (lf 1892581)) (node (lf 3293455) (lf 801723200399654926) (lf 3293455) (lf 3293455))) (node (node (lf 7583703087) (lf 7526974227183351070744) (lf 7583703087) (lf 7583703087)) (node (lf 5436465167) (lf 9371864826031473524794) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823917) (lf 1071964474259128388) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408183) (lf 1108016358136594446) (lf 3408183) (lf 3408183)))) (node (node (node (lf 936845490254913672) (lf 3482023) (lf 1107994367903711258) (lf 936845490254913672)) (node (lf 3825655833) (lf 9371873816738053865500) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 747686057956655112) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672183) (lf 6567779555349635563528) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550765582) (lf 981871586225446942) (lf 8781532975879558823974) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 8855419026968287068190) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 141303082745870) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186634747966) (lf 135247849275404) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11879653541) (lf 7526983229984559317008) (lf 9076897071433748742214) (lf 11879653541)) (node (lf 127008023060679) (lf 9298077843139431333934) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892551) (lf 945846092506480676) (lf 1892551) (lf 1892551)) (node (lf 3490073) (lf 134148203429902) (lf 3490073) (lf 3490073))) (node (node (lf 1466419) (lf 8043699234030272217112) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9298239987019668127816) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1157554860700041298) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178821) (lf 7748371183765775745046) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 2483101701) (lf 3162439) (lf 7231871356900223533078) (lf 2483101701)) (node (lf 1378133375436873762) (lf 6198817663272125448220) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7583965257) (lf 8855365009061525962828) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740299874350) (lf 1157562557281550418) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14295670941) (lf 3309941) (lf 1108000964973576218) (lf 14295670941)) (node (lf 3825541145) (lf 9150566931048665137180) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 891801246032773128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 9076536749378697986056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 927833887449874467) (lf 8707755006783841157158) (lf 999903581619609750)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 141303753916430) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889919) (lf 945846087204503564) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12416524425) (lf 9297870661063897497616) (lf 9224444009022999085138) (lf 12416524425)) (node (lf 126458200178887) (lf 9371873826633658515502) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781959) (lf 1125990074983677985) (lf 16577781959) (lf 16577781959)) (node (lf 3293467) (lf 882795691481792526) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083120300036) (lf 3490127) (lf 8707754997987748134934) (lf 9740205152083120300036)) (node (lf 11363716799950966136868) (lf 6715371533333206204444) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505580115) (lf 8855392031758801862734) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372026984762365821102) (lf 74768535617544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118208171548823) (lf 3244411) (lf 8781397866791225835556) (lf 118208171548823)) (node (lf 67624193450011) (lf 7527046288075924013086) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885013) (lf 10804740108) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 9002893888271801679880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88253503491431971867082756) (lf 918836583665713187) (lf 9224471006431507546150) (lf 88253503491431971867082756)) (node (lf 1056825) (lf 7896107275837910876200) (lf 1056825) (lf 1056825)) (node (lf 778329) (lf 1157554856673509398) (lf 778329) (lf 778329)) (node (lf 3162371) (lf 945853783786012684) (lf 3162371) (lf 3162371))) (node (node (lf 11068532865974057410596) (lf 7527109330774125920272) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14564270277) (lf 9298140896832749518900) (lf 14564270277) (lf 14564270277)) (node (lf 16711753897) (lf 1071947978161569825) (lf 16711753897) (lf 16711753897)) (node (lf 3211559) (lf 1125991174495322126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 1107975676205760538) (lf 42334217805837)) (node (lf 65424633258023) (lf 9297942725255005323292) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804051) (lf 9372026969911710318676) (lf 14832804051) (lf 14832804051)) (node (lf 68727329169461) (lf 882780298318823432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 9224254832549881741348) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 8043600158137004769310) (lf 4094124061) (lf 4094124061)) (node (lf 122060556427474) (lf 130852689133580) (lf 122060556427474) (lf 122060556427474)) (node (lf 1144052860663447738) (lf 82464848592908) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1324083581899038754) (lf 1080981565829988387) (lf 9224443991430813040690) (lf 1324083581899038754)) (node (lf 1450145) (lf 9298239969427482083368) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 141300398063642) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 1062964968028782604) (lf 3547567) (lf 3547567))) (node (node (lf 11879702695) (lf 8855364976076177129488) (lf 11879702695) (lf 11879702695)) (node (lf 7315496973) (lf 9371909859828724056118) (lf 7315496973) (lf 7315496973)) (node (lf 62129722466349) (lf 1071954578654478386) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 1098987168514752526) (lf 3457327) (lf 3457327)))) (node (node (node (lf 26939175854089) (lf 3342701) (lf 1125997771565187098) (lf 26939175854089)) (node (lf 135802505322647) (lf 9297996768450533867548) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 141303619682337) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 747672307484540936) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120958896832669) (lf 918820090991108124) (lf 7231925408891845099558) (lf 120958896832669)) (node (lf 16980091053) (lf 8855337962174994251806) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 91270269943822) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245805) (lf 1062931982679457804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10920724719606218129416) (lf 6862891436130552741904) (lf 8707809067571555745862) (lf 10920724719606218129416)) (node (lf 116561924391109) (lf 7600869301964008489006) (lf 116561924391109) (lf 116561924391109)) (node (lf 2007269) (lf 1157516374705487908) (lf 2007269) (lf 2007269)) (node (lf 3490065) (lf 1098960780235292686) (lf 3490065) (lf 3490065))) (node (node (lf 7583703057) (lf 8043492068447412797464) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 8043744288718243676218) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1157562556342026308) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391803) (lf 747680004065935382) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 4630814725) (lf 3293511) (lf 7231925400095752077334) (lf 4630814725)) (node (lf 12215287987) (lf 6715326497336932417564) (lf 12215287987) (lf 12215287987)) (node (lf 14027448521) (lf 9371900864724097204300) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 1157560360003092588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14228553884) (lf 3277175) (lf 1108015258624950298) (lf 14228553884)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 1157554855733985288) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371592886) (lf 7748380183268449107976) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270361) (lf 1080958476085461027) (lf 9224263840848648126502) (lf 270361)) (node (lf 17114325175) (lf 7379481348182792060968) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 738678859641421846) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 1125990074983677964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1532077) (lf 8043537100045640073232) (lf 1532077) (lf 1532077)) (node (lf 12101460473106039095364) (lf 9372026949020989390894) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175128777) (lf 801732003941990438) (lf 16175128777) (lf 16175128777)) (node (lf 3440925) (lf 1071946878649925646) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 9224263832052555104278) (lf 110512261177481)) (node (lf 103915996995749) (lf 8043537106642709839900) (lf 103915996995749) (lf 103915996995749)) (node (lf 119861130461395) (lf 9298122896727891165262) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991998988336) (lf 882780298318807048) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117658348617879) (lf 3391869) (lf 7231925407792333471780) (lf 117658348617879)) (node (lf 11585104751533025091610) (lf 7527055295275178770462) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 91270269943820) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 8707754990291166740488) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 927853678659469347) (lf 8781532982476628590642) (lf 99517413531813)) (node (lf 1564861) (lf 7822347321140702724136) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1107974029086474262) (lf 761937) (lf 761937)) (node (lf 3227907) (lf 891820483057057804) (lf 3227907) (lf 3227907))) (node (node (lf 12684992677) (lf 9371783738148436525072) (lf 12684992677) (lf 12684992677)) (node (lf 14564270217) (lf 8043618185729653817398) (lf 14564270217) (lf 14564270217)) (node (lf 1117019166727536808) (lf 1157559255793827878) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3326247) (lf 1071954575231434766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 25840603766799) (lf 3473761) (lf 891803990382395418) (lf 25840603766799)) (node (lf 93696104730989123407855654) (lf 8043600157037493141532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368581) (lf 9372081014206750490710) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028053) (lf 1071931485486956552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738740763) (lf 783705503086960656) (lf 9002902910864219226148) (lf 50031738740763)) (node (lf 8389107765) (lf 7527109338470707314718) (lf 8389107765) (lf 8389107765)) (node (lf 137453853434066) (lf 135250735710220) (lf 137453853434066) (lf 137453853434066)) (node (lf 2072701) (lf 107756703039500) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 1135026961187029027) (lf 8781541999571487998020) (lf 127005875364007)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 141301337702426) (lf 1777873) (lf 1777873)) (node (lf 3326217) (lf 1071986461069115404) (lf 3326217) (lf 3326217))) (node (node (lf 16040452263) (lf 9298113855443775946768) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472298815684) (lf 9372026953419035902006) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441399271468) (lf 1157560356110778418) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3227955) (lf 1071972167417741326) (lf 3227955) (lf 3227955)))) (node (node (node (lf 82209907429036952849072140) (lf 3260783) (lf 1071964470836232218) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 7600977378459460927516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068499) (lf 141296371073032) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440148023) (lf 945830694041632776) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 783713199668355102) (lf 8781451911086266007590) (lf 52228882915351)) (node (lf 4228341815) (lf 8043708244528061857822) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 141299189956622) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 91262015455244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11342766245) (lf 8855139796094808195088) (lf 8781713137456840015942) (lf 11342766245)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1157522971775352868) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 91262015455246) (lf 3277079) (lf 3277079))) (node (node (lf 16174686383) (lf 8855193843688383250456) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 9371927876426256826426) (lf 131406606491847) (lf 131406606491847)) (node (lf 8855504637150434525356) (lf 1062958374515998790) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375425) (lf 1062931982679490582) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 40133315338245) (lf 3490121) (lf 9224173760060007530518) (lf 40133315338245)) (node (lf 64325255864371) (lf 7600770212876601507868) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432081) (lf 9298140910026889052236) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 1157560360137310318) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836387863) (lf 3424633) (lf 1108019656671526938) (lf 47830836387863)) (node (lf 12416622745) (lf 7379454321087469649950) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 1157559253780561928) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 7231925392399170682888) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319065) (lf 963865983540641827) (lf 9076743931454231822374) (lf 1319065)) (node (lf 9371806279240076607646) (lf 7379517376979811090472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038159) (lf 801729254424723478) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 945847186716147724) (lf 1056895) (lf 1056895))) (node (node (lf 1925295) (lf 7527055287578597376016) (lf 1925295) (lf 1925295)) (node (lf 119310502125765) (lf 8043618184630142189620) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503794345) (lf 891803996489564198) (lf 15503794345) (lf 15503794345)) (node (lf 3408159) (lf 801731996492808206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109962438246537) (lf 3391829) (lf 747687700647411738) (lf 109962438246537)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9298140911126400680014) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 1071931485486940168) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 3506557) (lf 8781451909986754379812) (lf 1253401)) (node (lf 12819325107) (lf 9297942726354516951070) (lf 12819325107) (lf 12819325107)) (node (lf 67626341195803) (lf 107762944606220) (lf 67626341195803) (lf 67626341195803)) (node (lf 1702429936633724986) (lf 8707809033486695284744) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 98967590600869) (lf 1144026463994478627) (lf 8707755013380910923826) (lf 98967590600869)) (node (lf 2105535) (lf 9371873823335123632168) (lf 2105535) (lf 2105535)) (node (lf 1056849) (lf 90170758299674) (lf 1056849) (lf 1056849)) (node (lf 3293443) (lf 1107993268392067084) (lf 3293443) (lf 3293443))) (node (node (lf 130304812884133) (lf 8855337954478412857360) (lf 130304812884133) (lf 130304812884133)) (node (lf 181425459019852) (lf 9371864823832450269238) (lf 181425459019852) (lf 181425459019852)) (node (lf 16846266603) (lf 882803394304573490) (lf 16846266603) (lf 16846266603)) (node (lf 3506473) (lf 1062957271447273486) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1215997190170869775) (lf 3162467) (lf 1098969576328445978) (lf 1215997190170869775)) (node (lf 135802102669491) (lf 7379535384781250838556) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 9372063014101892137072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 6051207670890045292552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1270064576834289691) (lf 963849490866135056) (lf 8781596025174830497828) (lf 1270064576834289691)) (node (lf 12685107381) (lf 8043618172535514284062) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 88520752545806) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 130849265795084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 126456052383911) (lf 1144052852273938467) (lf 8707809066472044118084) (lf 126456052383911)) (node (lf 46734412128261) (lf 7600977387255553949740) (lf 46734412128261) (lf 46734412128261)) (node (lf 1712289) (lf 141303216979994) (lf 1712289) (lf 1712289)) (node (lf 3326221) (lf 1126030756914511884) (lf 3326221) (lf 3326221))) (node (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 129757137707204) (lf 7600977394952135344186) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104127639725) (lf 1157540566109143108) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391797) (lf 1099008059235991566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 96767761850504) (lf 3408241) (lf 945864778902454298) (lf 96767761850504)) (node (lf 1515577) (lf 7822347314543632957468) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 88519813054472) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537855774774) (lf 1107960283042889736) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52231030431767) (lf 918821190502735902) (lf 7305793449980110340134) (lf 52231030431767)) (node (lf 4228309039) (lf 8043735266125826129950) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 115459526115342) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 115454224056332) (lf 2089087) (lf 2089087))) (node (node (lf 12416524455) (lf 6346391609265000529936) (lf 9003083073541012045894) (lf 12416524455)) (node (lf 179226167279687) (lf 9298059828740921819182) (lf 179226167279687) (lf 179226167279687)) (node (lf 15369543845) (lf 891802896977936420) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 115454224056334) (lf 3408153) (lf 3408153))) (node (node (lf 11879653521) (lf 7527109335172172431384) (lf 11879653521) (lf 11879653521)) (node (lf 130856783577295) (lf 9298086864632337252424) (lf 130856783577295) (lf 130856783577295)) (node (lf 1957999) (lf 1157560357452955718) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 6567779563046216957974) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 40133852274697) (lf 3260747) (lf 9002893895968383074326) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 8855148809891132719132) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 140203773255855) (lf 1126035157578367094) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047977422454807) (lf 3539321) (lf 7231871364596804927524) (lf 1252047977422454807)) (node (lf 16711622809) (lf 8043537107742221467678) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 10804641804) (lf 14564384969) (lf 14564384969)) (node (lf 13872528070710125068344) (lf 7305793433487435923464) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 417827) (lf 981883680853491747) (lf 9224434977634488516646) (lf 417827)) (node (lf 516129) (lf 9371765736944066543656) (lf 516129) (lf 516129)) (node (lf 14966972575) (lf 1157533965952270358) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 1107976775717404684) (lf 2105599) (lf 2105599))) (node (node (lf 59927477723173) (lf 7379517363785671557136) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 8043708256622689763380) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369576617) (lf 945847189870624806) (lf 15369576617) (lf 15369576617)) (node (lf 3195173) (lf 1062940778772611086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 24740152582149) (lf 3539285) (lf 945846087204503578) (lf 24740152582149)) (node (lf 16443154597) (lf 6862972507520915324956) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530437) (lf 9372062995410194464846) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 74768535633928) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 3408255) (lf 7748515306650433257508) (lf 10330573028833030774792)) (node (lf 1126004373065261234) (lf 6863008537417445982238) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255135771) (lf 115459526115340) (lf 8255135771) (lf 8255135771)) (node (lf 140204578791611) (lf 9224434961141814099976) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125356406571173) (lf 1117005965339246627) (lf 8707809056576439468082) (lf 125356406571173)) (node (lf 2105533) (lf 9371900844932887904296) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 141298384551962) (lf 1827033) (lf 1827033)) (node (lf 3416479) (lf 1071965570347876364) (lf 3416479) (lf 3416479))) (node (node (lf 61026049777679) (lf 8043699229632225706000) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9298086854736732602422) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 945853789087875122) (lf 2056427) (lf 2056427)) (node (lf 3522861) (lf 1126007667169984526) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187857) (lf 3309923) (lf 891810587452260378) (lf 1187857)) (node (lf 100617327796375) (lf 7896044218846057807900) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 10805583886) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982748884) (lf 7305586267904576503816) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478164998020239958042) (lf 1143993478645309456) (lf 9224434976534976888868) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 9371783745845017919518) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 90162369667086) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419772) (lf 747680004065902604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89462576903014139050622984) (lf 6862873421732043227152) (lf 9003074065242245660740) (lf 89462576903014139050622984)) (node (lf 1459212463857246212) (lf 8043708252224643252268) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925349) (lf 141304022384666) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 882787994900283406) (lf 3375377) (lf 3375377))) (node (node (lf 3288702993) (lf 8043483061248158040088) (lf 3288702993) (lf 3288702993)) (node (lf 7449731143) (lf 8043708259921224646714) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091597) (lf 1157555959272161348) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 1126030756914511886) (lf 3424567) (lf 3424567)))) (node (node (node (lf 936845490254913672) (lf 3506545) (lf 1126008766681628698) (lf 936845490254913672)) (node (lf 8120639543) (lf 8043735265026314502172) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1157516372826439688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 7231862342004387381256) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 104464343359638) (lf 1080950779503992862) (lf 9002893904764476096550) (lf 104464343359638)) (node (lf 8523341871) (lf 9150566932148176764958) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 141303216979982) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634616894) (lf 747687700647411724) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168319113) (lf 7600770206279531741200) (lf 9224471024023693590598) (lf 101716168319113)) (node (lf 127008023109831) (lf 7896134300734210031662) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 1157554857613033508) (lf 1892519) (lf 1892519)) (node (lf 3522841) (lf 135247849275406) (lf 3522841) (lf 3522841))) (node (node (lf 32439284441139) (lf 9298077831044803428376) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 9372026963314640552008) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 1157555960211685458) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195205) (lf 8781388851895389683734) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ace2de862295c31fc41964aad95c2014c0288aac95c32b840278b72a56315fc0ac52a1a5420cb2957c74710a94ab60a6826aa5571d0444b52a98a761e34458884a961b2c7c17f8b0c8f7b22c43de52a7822a13d407352a590964a8e458883690a31d14428853aa5431fbc45dc8bd11751e063c0876b914a1daa94fc4bb21b54a661969299043d4a7645887d6a5370cb494cc7d711621fc294bc303060a49b294ac0d7105a1e0e4468782a52715a41b552918b6e17ca947c45504814a3606c8088a4bf497c3b5528b8572096c10952898aee04fa943c1f105be04bc942ccad19560d32941cd891b1a0d32940c11724ca15441a6527f8b7e158a93ec12f05be090293dc5650ac549e616f81f1069903fe08980fea4ef16dc2b152758a2a131a939c4f30de949c611d816b027949be2dd9254a4db162c0ac526b846a0842934c4a924c9499e11a80888957045c25580c6a4cb045c063526387c2452a930c113060e03fa3acc75924bf229440d525d903a20b292dc8471155496602e92491015495e8cb881aa4ab160c2b152538b7a158a921c2d5248549462de924f8b02158a926c05d24971ea4924c88d0eb51f9645e87e4a48f16ec2b147038e2e142438152458e2e1c0a921c71909c60cb407187f1248322c43c6523f8e3a18c491ec32d10f621f43fa523b889610ca91cc0d70f0a1cd440f83bca46f20b491ac88d114d48ce2ba8562906322f4420482590ea22f441247399062193439c888690c7228443152318e52218c2e5522f847e04fa916d1f5028d48ae42c855a8edf21c43b752298e4a1c8438f8c410bf630f268cc55506960d2403d42018e421c7c10085bb2412346290fd21f06e9203e423880ea39f473c1de472f8e5e000a913c2430169486e1ed8b4ea3e7000c39bc7390e6d1cf639e87aea3d71ebc1bc8d438e7a204268cc2010b760504390871f0a96150c68c85810d8a1cc42634d19840216ec0a087250e421c7c2a5854306960d1419b826d2436157431086230d8a1b1c1ed81bb095e0a8408291eb23e6350c67784c724423464912c0eb01ae01743c09223914a1d628f5c337243605041a2826d1b9e08042dd87210e3e1b1c15087250aba188c0dd814b23d6150c19b834b020a08042dd87210e3e1b14392855d0c42152c26392218aaa150c1f984750169486e10085bb0e4a1c8438f921b0c4e064c363468f87c22d3a0a5c11d0d1e052a8f9c11d048e47cc8f7521f901e211c3d6521d8af216a290dc2010b7615542a185632433160c1f952178a96150c263521588b6484e1bc842924232024452882a903b223440e42018e421c7c2df82010d89483e1af87fd0e521c9e3938002a41b003c096520b801604b28f7c11d23dd1e8e39e87a2a4130af43635207a36a20a28d4c003235204b2100c54b0a8608042634bbb8bfe17ec5dd4cd1823a3342902c6430c8208148d88426a407211c41851ffa3fe156a900c55b084e47fe42e91fb90e220ba8fac55b0f4e229442c51e38852081c8d8c831108e1f4a668c1bf0295080625785bf02820474390871f0d8e0a8415e82010e6233448f191b123aa47ae12391f0a3c747041de91e11c2e0f7c6fb51e1823a091c8eac55b23aa081a668cdc9023a33428eec3db070d334625791bf077a0f9467747318e461c7c1a283370d161a3423b826a840316fc390871f0d8e0af4257811d0e4a157410087311b8a47742f54731895e04748fc8cb4840316fc390871f0d8e0af425791e123d61574100821523f51a3e3d3872d0f9a081a100c5bf0e421c7c36382bd095e1cc48f091eb0d1e157421882a1023a15542a18193031e0fdc09d815b23ea47fc23b8cd1048e478c10051f5823a09148fa51ff994a47e61e391c28d1f12bc39891e123d6157421591f90d1e47ea8fec55d0e4a1c8c2aa85510afa0ec42d951fb831e04fa8fcc18f027547ce0a591970f991a3e10a82a1023a1c8c38f85550a86056c8f983f723f21a3c12191f5a3ea08028fcc11d19a2091c8fbc20323eb1f3439687a7029133462e0854b0aaa0f546838cd107ca06fc1e38b78a3e70a8408e81bb028e1e9c39687cd040947c61228d30a3d7157408e8345067e475c12091eaa3df091c10351ed90ba156a8f5c54b067e0d2c07391c3078e0f0c8ed8cb8a3d31f2c8f3c8a10f3947862ae87250e4247841df85eb198a0f148e58ddaa3cb477c8f1d1d50ab5478608e91c2a3bf08741024731895e04748ee87308ea322843a851dd877e470a8edc44b011d47668cc881c8e631574257811d0e4a1c842f58e090ab6216c398881d07760f1c66451d78e461c84226865ea3ab21748e9c8710fa147461dd91cf800620748e6c88d0e5d472e225836c987f19bc61f51c98e461c8411b8660969f46fc1de4b4d8e4a1c845a78b4ca38f211c41051c587860eea8e1d1bf0775470608e91bfa34220728dec3bd23770de48dcd1a3103546de40c91b591421ff28d9c7230e3e11cc34551b18aaa150c23a83f7070d2d3e39287210b8e17245c64b4d969e170c5a651af847219828d6c12b2357000c8d4c79d11421c9a8d3c55b06f2469642c91a3914a20228d0c7311707216c2ad4b678e461c845b38b830c862e128cfcc390bf630ca8cec68b04c612028cdc47508694666446885aa32f22943d351958e4a1c7c0e78622a3270f7c1de5191823a052a8c7c11f0405) (ReplayFast.packedGroup 6 0x225e1a8871f0e4a2f3c391838f1766101c3908bd30e2a18fc2b38661112e2d440f085c505a618cc43b873f115e1b94271808714a9225e2b387230e421c941c786610b6600b41a4833f112d2b2e0428b9286a30e3c94987210e3e2f4c5e28725179e0e3c5d9802d0aaa152c5e585c306a2376a41bc57306d90e3e38f8837176e0e3c008855506960d2403f8acb134920de01685550a96318c38f872317a22f1c58f8289005a1c845e987150aaa152c5e286410926136c34f88950e7e20dc21e8c8f869e0f3a5e3cbc7005a323c70685550a96167c63192ef8e461c8432f520b80120d6a647c02d0e3e1c8c5e8872117a615542a58641178a318e1b083ce978f00b42aa854b079e1c7c3908bd3178e1c8c5e88715069e0d845e286410926136c34f88950e7e20dc21e4acb8e3e1c945e7872117a6170c016854b06960cfc662804325dd204e03984038ec61d043bc80be81ef024c390871f17a61c542a1834b066e138c16a853b065a03dc0818aca871f00b438f8725179e1c845e985550a96100c2e18bb710260e3c1ec4bc78e3e1c945e7872117a617145a8802d0e462f441a4833f05120a1458f8b93112f04bc0dc48138e3e1c8c5e88bc50e422f4c3208813192e159c32f48138e3e1c845e98725179e100c2e18bb7005a15542a583ab07b1100e016871f0e462f443928bcf0e422f4c38a8c8f07562f1c20188790e82225c6318813178a19046c1c4930d3d204e38f872317a200b46478c6307460eac3928bcf178e100c43c87410f66376c6f88389086e204c246849b13ea00c458f8167001e0ddc1ae8c65a36a201a631c28905162c7c01889f4902700b464783ab0e3e1c945e78bc7080621e43a088970ef231943918bd10e422f4c38a869f0d3a190c4098b93017a482a201c02d0e3e1c945e787150aaa152c319840317970f645db4bc783ca079c58f802f1349204e0498669005a1c7c2a88543074637c42438461178d0e3e016871f0e4a2f3c3908bd306c22edc2e183ab191d00b62b285b90e3e1c8c5e887250e4215442a585eb005a0e3c249849709362f145d989f506c2115c0428660871f00b439287210b7217ac2e0871f0e462f445e987150aa2152c2a18c630c7e19043218bc51726115c0428087069e0d844fa8a551766043c27182d5071e1cfc3c688af01be1b8c26384bf17950e3e38f8725179e101c3918bd10516043c38a85510a861ddc409889501760e3c34e809308c219a42418bc698c7170438f872317a21c945e7872117a61c542aa834b0692318c52a84e305aa2494372832505120a2c4578b1f13ea1cfc43b8633080e102c5d989a5006201fa631c7250b821c7c3918bd1179e1c54631869f112a225c44e873f0e821d1445788790efa360c4fa810f017e00448fe89a525cb079c20586329b071c8438f8bd30e2a020c0408bc51726136c16786e498c70a2c14289f501022e4a492c2d509c61a7c3728531912a06f645888ae805b1c7c3918bd1037a2c7c144841f0e422f4c38a8c63178a2494298802d1b05482e04289f4a3fb15541a5834900fd360e3928723089647f42d5402d8e3e1c945e781e50e462f4414485c10e2a00440b387b30f6a1d043a188790ef618cc29c8407081602fc5d989a5005a27d2298c7150e421c7c5e9872317a2107c0de8b1f0512318c4928bc50e4a2f3c0f285b90bd617042aa85510a62123424b8633178e2ecc43c83610e82158c3d9837d02ce00441d84c638c82124c26d869f08764a8c44a4925837a1c9439085b90bd617b40ce871f178a04843918bd1163e0a241df89250e422f4c39285510b5615ec2be85b307120d8495d801118c6085432186611b05318e38f8bc5124a1c8c5e8872117a62e4c9728de318c6475c04280871bc227d452a8697017e138c16a87770ab61cfc42b878d0e52038c3ce920aa5cb0d6400788050f4604b20ded1d70379228e3d08803908e200a0dec71f0e462f4497b8bb3092e1c945e7840702b61c842dc85ed124a2f4c1a281bd172649f42b182130542228c3208bc5010a27d4390871f0e462f44145810f0b721c942f685c1179e1c541a2857f25a2004405f87790e8221e431981dd25c9228e2bf857b1b5e386c1008e1d02921e9c3d5872d0e6a228c44786b70cee2dae2578459086906f638f872317a22ecc24b8725179e101c39085c117a61c541a483370c860a1434f85a90afe15e444b8daf1c2a1d0443c8633037a07545b552f78b724bd62cb8562a5e7064c0ac52f182b2064c109477f8e8e1dfa977c0e714a922263fe88a111114bb611f86609b0737846c192eb801e4ba61ad92e78ab61ff4314c8a110ad189e31485610c4d4b960c58b6aa5c737ec1ef8e18a39315d48e452e188524b7e001882f10e21cca96ec5810c41350e2c183868f4b009c3d2874991421d223d7c7af1a860dda96dc475070d4b6639287210b7217aa96bc71f0a3a156296ac4eb01cd4b4e1838104a5a307c4097818894774b4416482c514754b4651a82d314cd4b3e246871b04fe0bdc337832d0d3a4aac3f952bb882a4aea954d2a901c54b3619b854302094b2e2b4836ca54b14ec952843ca59314ec37f88bb10914b1e3eb8226a58b045416d830306994b0e185821125594b0621884c6a57f15dc09e52bd8ad604f295dc36107614ae665b8cb906994ade2a1854506994ad61b084ed07a1)) (q (ReplayFast.packedGroup 6 0x47de0938455183d47c6142810d093602ea8ecc7230e3e1624130868c8f6b21f43da488b821e222a8d7c7230e3e1a328d6c7230e42112432f51a5865a02f43f9877991321de28cac7f30659373e3578c529b2315a42d44d6f8e4a1c7c2c192b29027043c4094d278ef222643b14cb58aaa152c09391d70ada323e2b983ce907b1d1441e4c678ad616a2611c7210e3e1c9462c872318ae19043218c47010a2eaa3f1c7470fc51f6e45e87da983f15542a583d09833214c3be4c0f83ba18ca5f9cc97071a37825eec2d501c52f463a2810f0efa02fa53ac7951091269629d87658ef2226442647438e861d924b9c8750f2b22f43ca49378ade0db2093c567024d222e05f887901c52226452888a824f049c977487b86964b340574127934a21ec49b8973106e049c1108889112e29d41c74bc78236047c6b748898b16113421b8ddb1bfa371408f8bc7040622240608bcf07122f440068cc48407047c39187210e3e1a2c346866108b2090c10a84252362080a5e3c44d086e15d46bf800f1bfa371408f8bc701822f3c1c48bd1a5ce0d725e7c55506960d2403d8034978f371408f87230e3e2224345845925be1092399c733000522266938dc5068a0cdc1378e0f049200b243dc93712e6162c2268437106e08842a88543239208e4107825f10f60e3c12182610906225c70783851bb637f46bf8d270712003c22f867711120d724b9c9730ace2f424b9c937178a29d44b987230e3e161c3464a758e461c8453a4973844226944b98596978b1c8c38f8345066e09ac136858708fa1a2a49bc837024e088439287230e421c7c2b3835117a224dc2bd868d0cc216ac1218215047e056c96c838f112e36946e28acb823a47da49bc56717a220dc0938351089a08842a88543068a0cdc23f826d005a2d7449b8acb25b2165a5aec0c101652b2e39287230e3e2d724b9c38f112d049e093897294eb08fc2ba866092e715442aa83b10e4a1c8c390856701ee4bb442e41278e461c842b386610442159c2be87250e4616ac2d4838925b22f3c0938bc71bb5225e39287210e3e225c53a8c58824f047c1a4815b0ace088439187210e3e15541a586610cbe2b2c10a823f086e01fc5e28d7f198a049c023804512e52f3e5e882211b8a2f3c6dc4bd18e461c848d74bcf879232d2093c00f024e228c1ae4bcb823646b22cbcdc51c1e0d1419b8596978f08fc5e2cbc50b86270a5e2c7250e421c7c62c838f112d2ede2ba813c97670f0c6f14b9d89021a2a5aecb510b86315c3378c4a96a31c8c390871f18b619bc6274acb8e461c8433080870cbd29d62e38b6493871c8438f872518b215541a58349067e01fc0dc89d516ca01142e38cc4912f1c9438f8896926f373c8f88db0912f170c2e48b6290bb1c9439185550aa20d241a28189076215fc2d4483788aa20da42bc345067e4a3a417c3ab06d11f5e1af88a302550d4639287230afe05e42d542218442225c38f8721184a1c9460f854b06960d2419f81b916ba34641a847698e8e1da21a8c9c306a2039c53a437386e646942ad47d1893602fa39ac5bd23291ca62ba922e8443225c391871f18461c846128725183e08845ce882f0e5204bc3eb8b5d14ea171470680870c82303a394c72d0e3e08845ce856b112e24dc3918c230e42309439280f70b560e242bd8acb0c82303c1a28337046a09b40168b510e5236941238e0e8e531904368855b10ae217439487350ffa0d645c98d951b62112c3e88da09727091c1008e2096a337146c886d104023742565c7250ad61c8c2d5871f105e08845ce8acb046a372a417c71f044208fc5ce47d78e3e08845ce88970e4230943928c1f0aaa0d2c1a4812f03062d7403f835113851cb62b587250e4615fc0b785aa8b2f20bc6d242218e461c8410a856b0cc21c7c3908c250e46308c14282cf0c8608542b58121126e1c545a882210fae1cfc44a869f092e2fcc2ad813d0b2e1cb25a8c7230e3e308c3908c250c8624dc565872d0ab52b2e0fe8345066e15fc2bd8daf1c3620be13687a7848e00b2396c8590e5a20243d388570e521ff4391871f18461c84612864318ce3334167856b126e1c9460f855506960d242d585a902b6060c0b7838900fe325c6d789c3000a051c0a481e706b64b3c6f08377073237d23e8c7d1105e080c337842494ab215c2ad49f58ab647641dc49a58ada4b6244bc56525b121ee39187210ada198243cc78d11621dda2fac74310f517c65ee86af183116ce2fa855f0be10e3e1a4833f03710d462e28041198903de2d9855d0b6100b638f8725179e0e3c5d984070e462f443908bd3134a2d442e2871503c218cc43d8743109e1fd443c87410ef2225c0168e0d0c862e4c56589f50516043c1a88497010e02ec07b8a54934b1c7c3918bd1071e00b43908bd306920cfc4d28643172606e43928723026a04bc2d94b1f8e8e1ee24d2c71f0e462f4456589f50516225c3928bcf071e2ecc24b8407005a1c845e987150aaa152c706869f0b86226c5db8743102a26946478392934b1c7c56589f5071e2ecc008801f23fa2692565c3510e3e1c8c5e8838f1766125c016872117a61c541a4833f163e2b2c0428b93059e0a1434f889503721cfc09092c695970d4438f872317a21c845658bd2963f225c1a8871f0e4a2f3c3918bd1005a1c845e98b510b8a3834565c6431595) (q (ReplayFast.packedGroup 6 0x15541a4834b005601f44ea87250a861cb45ee85790ecf16f41f986208e8f1c7c390855506920d2c015807d13aa1c94391855107621d1c396856b243a2f723a3c5510aaa0ec439287230e421c7c2a580f710ba1d062b283d913863092017c34b0a960cfc073402b8e421c7c3918c5b00561d04015802f07562a2c38f87211a322754088801117de214c3b3807100e61d1c44087fb0f721df43918c5b183e2d2c01887d114091d1e03187210e3e1c542aa854b0c6218cc5ff85c10e8e375260fc15b0e4a1c8c390871f0aaa152c1a4833f02ca059c0a0812117ba15e42d5856507b206e4612804516c92fbe38f87211a3227540158a8b005e00443918c5b00c61c543db887f0c6217dc5ee814102f22d2c144816495171c8438f8063069615541a4840b00f62752017c0630e421c7c0f281e7169600bc4ea402b8e421c7c0158bef15152ffe390871f0aaa150c2fb83e707f231025eec5550a860d2419b8bdc97df02dc5e7402b979e1c8438f8543066e0d2c0838b0b0216018c600840700221c94391871501ee060c01589d503ce2fbc038876710a621fc5f885c125c92fc667287210e3e0e3c5b28cfd034232825f7c7210e3e15542a1805107e631025eec3f903aa2e3e390871f1882018c5c885fd171d2eae644806119792e3e390871f18821c945c8862700a633fa5b1c87f160f214c3b34a8f83ce102c0374a258e461c7c2bd868a8e8f0f241ec8c248e830a241458b4b00622812093c1270e8e28942ae855f0e8128960938a25183d2a2e0608a04944b1c843918a2494d311541b54a2588aa197a3a3c1270aaa152c3a3845507a11d1e3a392ee9407159c4e9c57b0ac51f662718bdd0fb21b92457c475015d1b0e39287210d86088244ac39b06d1215e2b991ac8f2f1c8438f8b510f2e313a3ecc8b70f27214c3c9479b8e4a1c8c2be85aa8f2f026469847418aaa152c3a0878d991e158a249c493151629a40678a248927124c56f80cb17dd1d1e1a4833f0aea15b40dc47458e8e1e6a3a0c7250e4215b42f64531a47a18ca249c0cd01922c0a113c5730ac5018e392871f0a960d2c19f806301ce2a3a03fc39b0069018e390871f0e4a31643918c570aaa0d2c1a48345067e0cdc0318093044e01fc94089d31406124c110804318de007c00e8bff1692049c6668643175614c4361c5b3112e3312298c349067e04bc2cf92d90371124e38f87230e4a315c1a48337067e0d140318093044e4a04501828b093615541a5807f13a61c8462c82d509c6124c3208c470a624ad45ff801f0d85124e2aa854b07aa170438f87230e4a315c1a48337067e0d140318093044e4a04501828b09361c8462c87151249089e390871f0e4a316416a84e30e46315c0088493188e14c41138a030936215a361c10d0f19089e29887210e3e1c9462c82d509c604343918c570e2a15542a58349067e308c0428bab01be1e3c3c987410e8a1f6445b82270dca04842e081b90f2d14c603180930e4a1c7c2aa854b0a860d2c19b8103160e03240658bf118a6132c26386c30a62280c6118cb5089633346f083d1078a0882249c06301261c8438f872518b20b54271872318ae1c542a5854306960cdc3208493112a040c58380cb18a6132c26386a9083e1b84337c8b30e8219ba44ac71f0e461c9462b84930e42316432082d509c6043438a85550a96037c3c787930e821d1441c88b7087a1b941a783d10442049c1e48ccc90af0434145878d817e21e406f473f84120afa337c839087514c638f8725066e150c03180930696040c583872118b21c8c62b87150aa2152c24d828b012e0254625802d0856120c26486690d121aa42b185310c7e190c22b8bab0aee082442b453185aa138c37085310d35018e390871f0e4a316416a84e30e2a018c39f88af112a1704371866f16c61aa4390871f0e4a31642a58543031e2e3a337c7210e3e1c9462c84e3021a018c39f878d17ba15541a58349008219ba44ac54b0aaa0f5444a4b8f97e2132c6e748958e3e1c943908c5900c61cfc110878d09c604342aa834b06922f74021866e8fe315dc1b5479787aa225c110466f80f6274a113c643050a089a034c0850075019608680e280c71c7c392810d0e46315c3bb80631406126c14580ba80c71c7c392806317561c8c3908065184602146968127183e15cc32f40658e3e1c942aa834b069201944e980c100fd019638f87230e4a315c6528c4b091a212c3cb872118b2138c08687150cde0c6c13f802d014a030458385070a7603f4034806518dd19be44a871f0e4a1c8c62b8ca5189612346c187f10e42316416a810d0e2a0cb4611869b0cde00b40528b0705fa0bcc5c7819317e1360e192871f0e461c9462b871518461a7a652c71f0e4a018c5d588950e46315c38a80a9005a09fc61180851b06311a031c7f10f2e1ddc390871f0e4a316416a810d0e46315c38a855506960d24321828523e2280c8fe8527091a124c24b8c4b188e2ffc8fb80a701522c1c01682f9065a01ec4e98063194947de8fb8d2c80c71c9438f8551068a0c740f18063169203f40188b07014e4992652c71f0e4a1c8c62b91fd092e2ffc2468c4b0a4e1ddc8f88a03050a1fc43cb872118b20b540868715194a029c0548b07005a0be419680fd03c6019c5a4803118dd47f638f87230e4a315c142872118b2190c38a88950d3d) (ReplayFast.packedGroup 6 0xd2c966833f01ce0d242aa807b175a342c6af8bdd031a063c5588bd3135203244b54bdd99aa15842ae87250e4215542a585ed07aa384c1e38b6497a72ac40278a4101962e02558c7250e3e2bd457885fb15612eb65c884bf0972353c91d8bac979f1c8435886ab24522f840c98b84975b12fc65487210aaa152c1e88d47078a08843558c0a97231c94390871f186630dc61c85fb0d5a2e040c98bde971f12fc37c8c3896e7305c60a85c516b12d9611087250e42301c2fc8b570b8a302a5a8cb7317f217ec5fa49b1955a26c23adc0eb00ba000c8e6875a9523043414380be94eb007c0ef80411025195e32b8562940b1c740f28632938707cc03d49578c0a0ee48e38872912f144c389487b8a3211fa42ec25d04260c1c0564841883607ec03e482f85d21bca40ac40d07e51ee620a84e70ab118c638e86308f5f106403d479b83ba18ba3cbc65b09de1bc23bec72105321944353477585aa1b8a3b2c5650a420c5438987110af649da3a7c569105d1d1e2b783688e8314f42a083d48e2b127c28b840f0ab1165e29d8a7501f9038e088804309c2038a24bc10d05a20104071448d889a10ca232c28b0936100e29d8765017509fe3d78148833f0444145849b080601c2017c36706d615bc1ea402b805600bc093c7250e4615f4063c3991b2100be01587210e3e0d2c2aa8349005e275403e80110746067a041c587236500be0178ca10e421c7c1a585550a960cfc0738a9100860f44612402f8696150c19b8105005e00ac13f83a307320d1438f87210aaa0d242a5808303121d043cd40838e421c7c585827f005615541a4834b074601f44ea805118820dec62785070e46316c246802f07320d142a88497018e02d40278b9100c6102c08881270e2a152c19f825f029a09043cd8bad0aca1194041838f15222d94166804125520f3c2708c2488cb00ac13f83a307320d2c38f87210aaa0d2403e89d5024e1c8c62d8c490862191423289c2892f1c7c390855506920d2c015827f074601f44ea8399005e049c2a8854b0a860d1419f8337140a165c4e18457003a125c5a58241031247643a3810709062c2c3cb804f17a605345c84747805e0d141a4802b04fe0e8c38f8721140a15541a5807d13aa0e642cb89c3003a2d2c0c48127067e152c2a88457092e09042a1833704be21022cbc7210e3e2814015834b0a860cdc2cb84750ef9165e38f87210aaa0d241a5802b04fe0e8c03e89d50a860d1419b81071616013c0288b9118820dec6278a25012e1e5c63a8bd3003a09cc0a68b4a892f1c7c3908bad005609fc1d1855506920d2c03e89d5024e1c8c62d8c490c8a325c232c061199909fe232819f8e461c94015857d0b521594390871f07060e1407b80631802101c62d849706de0e4440a887d0ef6205c429887f0fee2274093834b0aa2150c1a283370b2e041c585810b0e8e11cc0cf8c97018e326c5028699017d067e390871f0a860cdc1a581071616042c017872318b6018c38a834502f20e3c1398b6517a6078413f82f90c660cb40d1819f19591d1e390871f0e46316c03187150aaa15442a184830cd21a7419286310bee0fda2cbc7230e4a00ac2be85a90ad20e1423a89c301822f3a232c7210e3e300401581270e461c941a585550aa2152c1a48345002201f44ea8061003e2814063857d070a16a423a856908ae312465c8ccd08723302017c02b0e8e1dd405b8465005e00ac09387210e3e1c8c62d872507121cb42be856b073216ac0ad87b91a0633cc00480290e9e1fb4402835b06ba0efc3228439175a33e411a812f08ea289444b85b30b2d1ee6392856b0e4600ac2be85ab07320e243ba80b70e421c7c017855506920d2c3dc807d13aa0484030815b024e1c8438f872318b60d1419b8cb9199a0024014874f0fda20141ad835d077e1914361928717591dd6390871f08ca00bc2aa834906961ee403e89d50056150c19b8a05003e00746008b4b0eea21ec1bd8b8f029a210608280ac8efb041405747758e3e1c842aa834906961ee403e89d502221194049872318b6126c14580bb0efa214c43f80630816079c38a8543066e21743184465805e1c7c390855506920d2c3dc807d13aa0444015836f0aa2150c1a28337018e041c5028b0b003e00746008b4b08ca0dec6208b8f00a2336404a8bd3255a08d40c992c288cb1c8438f872318b6126c1458345066e313c04b850701761dd445e884108ca19a45a88bd30e5a09ca017c7b900561c8438f872318b60d2c2a8834512ae031c502849b051600ba4abc72d0ad6255c1cc874692af15f44e184750e4a1c8c2d5815b18fe1c8438f8957144a326c5a88a8ba3ea0522430c8610ab5270e6428127192e1c8438f85510a96323422b8439189100be031871f0e4215541a4834b0f7201f44ea840b03ce044405f88130efa214c43f80630e3e1c842aa834906961ee403e89d50816079c01587150c661d1c1cc802e90bb17dc0ea83f7171d00be390871f0aaa152c2e0802f07b22a440218c248fa30a240b347b980560e8c01587478e4a1c8c2be8c6680571f443dc8349066e1c7c3908555069600ac03e89d50a860fe45c78c410e8e15a4392818d032e04142f68b0b00a22fc23e8c7b90fa21cd62bf87348fa31d1c38f87210aaa0d241a5802b00fa27542b487250e460d145ee81890af216aa3dcc71f0e42)))) (q (q (ReplayFast.packedGroup 6 0x12e4512845917f12dfe2d5815b15152086410876718ae1d9c5bf83df0a96150c262855507f22e4e19f8337057e2d32410c8210ece2dfc6118c5696ff152c2a184c50aa211fc5c98e1690431d9c19b834903aa150c2aa83f90aa211fc4108e1918fe0f7c5bf48218a96150c2628767066e0d240ea855507f2154423f882117263122016c02d1b6920862a185550ece0fc45dd811d0ab6217c42388211792464a6a3c7671be637ec67a85430aaa0fe46fb86f91a6337ec6f6871f0a96150c2628ca1097230e2696c3df2379348e08f91e29a330f7c67c4d0384d21a3267cc4b9242532e636187230e3e15442a18cb898af15542a183f125c6315a66ec5bf1969315e2a1854b098e154423f8e0718fe315c6af4cb18d1e33fa5dec6c5095e2d3a5dccbbd0e461c7c5dc4c8f8d6e496c4104c758aa2152c2a18c750426097c2438cdc98eb1b0c2a8854b0a86132c21a848704be4bca5e9c2bf17a530a68dc83bc9777152c2a186a9098a154423f8c8f1775308e2a8854308fe1d9c1a5855507e230a4611825f259a02d2614c54b0a861aa42628bbb87be30a25c9cc7519fd00b67108b93005a386439287230aaa150c1f88bbb25c632c2677c5430a9633762658434914f1be44534bd7801e0d725e9c54b0a861aa426285550ece0fc41ef8b4d969a2f5c5e94cd98d520cfc19b82be97a71c8438f8bd28ecf1b0c392871f0aaa150c3b34ccda3461f32664d24d232130be36187230e3e1a34345824308b230ba3aec8470eb916c636187250e4615542a88349068a06241d885b0997b11841bc4cb9a33a1a3265ac7210e3e482261fcaf5009e272a5dec7230e3e2ef461f802c977b19ac3388bbc996330bc3358bbc995b0de433a880d111f21c44474c3182364832454c87111512ee65dc8c3098ff37ec63f8e20991f323c6d84b9397263742652cd9907ce36aa650c3e507c237ca647cd9908b63682644c6d11be931fe22d8e0698eb150c2aa83f91c3237cc63a83e1185131d66f9845b1bfd081e08f82068f3b229440483748c53156c314879c8faf046c3eb4bc9897212fc6a747a78f4e342a5d8cbb117ae1c840168bb10d5a2f22637c3790c0a316c405485b8da2156c35a923510b530be8f5919096a31c9438f8b5098531c8438f8c2f18621aac6144c67a43e464262dc88d10d9315e25d8c2898931c9438f8e171c060f7c25c8c4898a712ec90a4c4f8b860882520c54b0a86132c39287211c12264c5208b72989712fc1de4c49a33e2e02453c6b72342229a623c11f23a91cde00187370f59310637c888d10da181a616c55b00061cdc42f4c239846311c6fb4c239882308a5f7c11d17f12dfe392871f17de2dfa5dccbb90cda30b2623cded08be347a620c45b08c2348a615c25f0169308e701845d1a61307e35b923708511e9e19b834504da33fc6758d0719de1be43d34c0188b2469a5ffc37900062024452872a97f347fc2144bf58df2181a5f7cc310bf630aa435c8a510d52f8e6d082471b812f8622c837897631c840168baf0d562ec25ebc6b10d5e00aa5e9cb4d18721ab461b4b4d8e421c7c5ef8be30d562f82575c72104422f6c3558bd8948333241e38e0893772d543568b60935333541e38e129327355c25f8e188d8715542a186c324320fda361c71f0ac21c844c986c703261c943138201031e26a42aa854b0aba17b41ea834b259a0d2403d8a41132e26ec6628cc90d862d341f289c78bf6271a4ddc3490696155403d92cd0e3e158439089930d8e064c2a5855d0e4a063c2f683d5040226a45208997078e15fc6d24997932e26ec02a897c94831c7c2b0872113261b1c0c987250c4e08040c789a90aaa152c2ae85ed07aa0d2c9668a41198a332457583e517a62d32520c71f0ac21c844c986c703261c943138201031e26a42aa854b0aba17b41ea85430d8a131c25782bd06964b3419f80e700c22f5c09d8bef07ca2ac40278b79008629025f7cdab02da324a5ebc7250e3e189c2ae85610e4217b41a2833f178e475c12091f91c1238341f28b6717a7013c5584aeb87ca2d924d4c5550a9615742b087250e4217b41ea8543194233ac67e85850b160f1c1fb8cff19ea0f7c5b2499386964b341a4855500f615842ae87250e421c7c2a58543099626a42c2858307e6189c0c681930bda0f545c58bd30a960cfc1a580e717de2f5c57584bf132626fc023896c97a726a4392871f0aaa150c2c183f30c4e06342ae85610e4217b45c5854b07aa064c2c284cb06964b345e94bf1823a48b25e9c54b067e0d2c0738bd317df32a466a8cb1197a2f7625f811d0d1d2f4e5eb8aeb097e2f4c5af8a79008e3012575cdfb1c260f841e38c0514de032c5754bd79abe352c6a983e1078e088460286b117ad2f4e1f080511be20f1c5764b5786920d1419f83371bf6384c94183e1078e06845ab4b8b8aaa152c1ea854309961c943908ca119ba342c67e84bf078e2dca4d4c54b0a86132c1a592cd0692155403d833713522e2c1f283e11aae38646f984bf0b1607544cdcbad130601544cd4bad80a2014c5594b8b8e3e0d2419b8cff19ba342c1ef84bf19ea162c2c381d51a0e1be403185fd171526a62a1855507ee152c265834b259a0cfc073834900f61c8438f89a91aae332467f8e19097e30dc53c8c39138a2bbc3568041009e2f7c5af818b170126a62a585430996) (ReplayFast.packedGroup 6 0x2f608780bc8dc31c6437046e58e321b9236ec7190db91b8e38c86e28c5f1c7431747bf8ff61efa40bc853104d1fb642988168f33214c3cc40038fda000a3eac7ed0fa91e263f687888ee71fb43b947578fda1d5a3c3c8470f0d1dc642387708eab211c3aa474d908e1d323e3c87d0f8d210e44c88429073226441c47df91321f7a3f3c8b10fcd213e43888848f0b21c43c24753911a1d4a3a5c8a50e95213645088828ab7217c2ad453b90aa14ea425c84f0a752126426853a8fef212c29d47f5909214ea196c7f706591cee3fa832c80071cec001472b8e56000a07cc10b01f103ee08580fa80e304440384941823e477a102c11f0409052608e8148828b04740a24147823a051a07ec10b01f9101e2038a04902b144440a48978e3e225a3cbc7210f2d20be390882e917b04644e147af82321eba436c111151d216638e92e490af129495d4841822a4b52410c11325a5202614a92d0882b105495a47fd8e4249ca3fcc29524f901e608c807880ef046403b407d823201f203dc11900f5039e08a80e68207044c081463d8e4a18f237ac7210de91c4e38f87128d4f1c8c353410182260402082c11302091c4638f87108e1f1c7c387470d8e3e1c32385c71f0e151bce39086f28de31c8437846ef8e421bba3f9c11910811fbe6b7802c8f671b0c8d7476785ca4a9a398c32d0fe616c644c87b287f70cb429d92af0ff10fd63f7832c87e30cb43fd87f886a3116c67c434b8ab64664436410787f615041fa402d8d860d2c2aa8543068a0cfc19b8767104200b45128477020e16fc65a8a030ac615ac08183f104820d4468f8dbd1bea352c6bd8cf501d608746508aba86a3041c01685bf0d86158c1a88cb5144a15ac5e38459071d0d462aa87670a86041c01685bf07e21b0c65a85630aca152c2b483cf067e280c1a2856b0482372467f8d811c12377c70a821d19422e62083c1071bf6208401687670e4215542a18345067e0fc42d8872d23b235ec6de83510abe16e48eb8df11bea090410e86d119ea32845d045b1820e1c8c01686c30e3e1a3412187251b3204741a8855f16fd0d4636181070aaa1d9c2a183f11bf61c842a585630aca15a42d88df1079e37541e18c0b194233d2083c02d1042289422c8767020e1cb48ec83510abe16e48eb873107be0de445e88088e630cfc1a282410aaa150c1f887211c32372467f8d811c12385410e8ca10da22e821a8c02d020e47643968bc70ece289422c86c31406158c2b2856906a20e3e1ef91a686a3152c2aa83cf067e0d1412087211c3237246c08e091bbe385410e83c30da22e6a083c5550ece150c1f88723005a1b0c38f88210d1a090c51284590e4a1c8439881070abe16e42d485ab0712056c5ce8db51b5636941ef8379100e202445088a50ffa21641a88daf10ae472432f8d951ace10dc5eb43518ab61b444a041078d8615543b3854b06920cdc2b1856b0aca15a41e781d5104200b451284770a860d2c19b81070aaa1d9c1f8871f0a960d241c784cb1716290403d8b5707ce2e445e78c3f170d00b636187210e3e00b42df8cb50d8a158c257856b0aca15a45e383511be237543d3c3c323850d4601685bf196a1b0c2b1856b178e1c7c39086c50ece12bc1a88cb107be48ac452880917c21d9c38f85bf0e420f7c2a183370696041419f86c30ac615ac65a83450ace09042aa83f10ad2159436387250aa20d2405780c1071e01f41d881930f4e2d445588bf316ce30fc02789c68f4f152c2aa83cf19fa33cc1e18b6486a300b42df871f0e421b1465a86c30ac615ac5e385550ece150c1f884af0aa20d1419b848704de2d341ef8bb90d1e341a016c7670e3e0d2c2aa8543069200b41fc87a719ea37cc6fd8df70df200ac2d8835100fa32845d589ca8f4f00b439687a7178e264c1ef8c0117252e661e18b98972733bc4104b8f889610c24c9c5430aaa1d9c1fc87210a96386467f8ca1132615942b48567079e38246ef8e1507861b4460549938ece1cb46c08dc91042152c2a18345067e475c1208e15043a132c4c98b9e96af0d2419f81b91a162d5c66a4b4d8a8615541fc8e1719fe32845dc47a7904231d4016c7670e3e15542a18349066e00b46f98dfb1bee366437c83f119ea075465081bf170d16c62b28567191237c2016c7670d861c9439185b10abe16a41c48b8f005a12bc3d38ca118520dd2016c767171e00b42d885550a860fc43d38ca103322d325c7c54b0a86132c2d888210d861c8c392855f0b56056c2d483890aaa1d9c2a183f10e3e10d422c8b9304862e746d88db51b5634fc6758ca5171d2e4e2d88199042522f64528bc7245516c63b385550a860fc42d887a7194200b45c9854b099500b619b834504da00b22d8c54b0a86132c36188210ac615ac2b485b10aca1d9c19b834903aa0d2c2a8854b0a860cfc21a8105090e03041c780ad01ce066c10480888f8322f43e048218a86152c26388210b7e1c8438f86c49043208467a8ded177632e46de811f1bf61d9c6f987250e461c842aa854b0a860fc426284b9194234c45a68c33186a30dc15085fb240a2e046fa819514052eee4108d46973b047413f48218d861c8c410871f1776340c2a188210d861c8c38f855117392eee4108767177638646da8d0b07be2f225ddc767066e208465c833f17a62eea5e4c1bf185d2eee6d58dff023a)) (q (ReplayFast.packedGroup 6 0x1e8c8da812d0c8e0d721a5c34b17e94cb62b4932ca65f47b48e9918ea65b4c242b58d7f1bb6003c08d87250e4603dc1c4930914aa46d41ad9217878a33126e5c5691bbe1c9439180f7071215ac6c0800f261238241e1921697df1b0c38f87230d1611646e591d917de36ba995c0630b8600aa3c0c0eb01ae1e040515329823a47d46684c1f8df2307a5fcc45f17f14c9e8f38c30a64b2b5455f809913c54c8e3558adea6431134218531f8db60fea98ec3e10f390dce3358372a63719a437f531982da00e298bc3c31bcd4bde361927ea5e711642144da5871200b43618da525e5494e97b802c9b4b1b0c92947efa6121fbc39a81bb17e236926e7cdcf0b9d4c56007835ea62705b409d5309a6124c4a451c00f11454c4e39287210aaa152c2dc856507a217aa90bc35b175346d408d8a54974b00b4041921690ab1c8c390871f174a2e9c42a8ba8a62315b42b1530f8486085410751f782b647da986c5b50ac54c2e08f8b82a61315bc36193078b72158a972d2e50c5d303e6078378a60b09bc0ab530391521ada980c1bf028d4bfe2b88562a5fb06f43fb42038cbe10dc10152fb897210a297cc11d17054bde36192f38aaa150c1fb8382988f091462352ef90060d6a42ac6ad10a91e7e3cf919702914bb639b81488f3b0ee43ce881aa5cb17d446152e382da055296cc76325ab1de405f4bd197a20cb2969c4591af531966328374a5a315542a1873507ed4b3e2da8620a59b088435583baa58f187c38952c38222212c42487430ef201c419280bea57701ec03c81f700714ad607382e101194ace2a3853f0952128c96052af89e20b6e16d80e6a55b139426552a983de18f2950c311020933ce6788cf30ab14a3e1c485aca50f0f7c1dc4ccd999a463a940c30b04dd49f637081bd15c149e61e1835f077649ce21b84af0865496e12181569b3315ac0c183a3236604ec1c181f51b31490e0298070a47b169c3325237848e0522917c24b029148b622c8437086148a62bc8562885b116421b842ca43f0924103521d85be07a41a652198b060e0a908c6cd0d8e13a4703520d88b2350a660ccc1197e0d326a7cd4f1a9a0d32905c65b0d9537d67458df521cd4816123918ea3ff0f1c1e18f22a3fb0f1c1e18f12a3f307d431e51f7842a04f26d0c2470292056c6d0813ca3bb15fc8ee4e459f520e3472251f182b6090c0a451e98db613541fd51df88b60dda8eec16f02a947569508700a39b2e6c45251bd895e109a8dbc417117946ce2b58183074616b28d7c425235b0e2422c8384a357002473d51a98aba0e0a8d3c4af086a1164683519f88ea4b6c1c2840f233d46861e1835ea33f0e1421a83a11ba9467639792e9103a29d28ccc4330862119c6ea5193a35604a2710c6cb0d8e0c3c44b4e198d9a1b1416e86f49c2f13441af4e1589de381e17186f49bff0f6c6a14dfb85261a9a6fbc3ed073a0e0a6fac38d179128962c281550b4a1892451c35b114604a213ac3e1144909c613a833104e1289651283749be715a41cc83689be3111c2194a75871229d26f6c44b25250a7614e86a6830f061c3534dd58982130c2ac4dd18d961bd419787129b9f218c52a4dc9889210c25c3c425105a20a440e91b507722e1c1ac41778afe05da6e0c3e11b7b203c1bc417782ee09640ab4da1842a463a6ccc4110c7936461de8d83a4ba109a6bdc80f06ed072e2bf81cb02e605526b7c5670ac52e4e25d8b929acf0eac9494d578772352e8db835a9a8f0e6c1b54d3185160fea68fc3950705342e2be839907052e7e0ae8b9e99df15f46774d0787be0de2681c00723e533fe125919099fb1e641964cf9871210dc9494cf58f321faa677c399070932e61df843706d932d61e189f499634b9c5e44ca58b5a16a414e84a10d4d32863f38ae0991315a42b14c7f818200e263ad1b70771315e00780071d19312610e918e986b0e2421b836a986705b409b4a419482156a617c3e123760ee2611c377181f48442124c01818200ca5f9c00923e52f868f98bd78fa6463a5e9c5bb0d9a1b2c38486e9069912b6256808c847b08f409f4bcf8b0a072c0b481548f97463c325884d0f952f261e1920a977701840254bb9a16222847c24bab9cae00247fc4ba188b6117c7fd4a7594ea0e0a5cfc00702512e6e22c91dc973312ec1c1838507b611645c9c3bd24ba22925c8c81d07792e2e21291b1231d2e1e1c483db07052dfe03080050e5e1d4c0254b67a31e47a40964b5784be084a5a8c00b02512d362dd858324652aee21c8424956303040454a9190a22312442c2a111092a3e2bb836c94eb0f6c1dc4a41a4061092512c3b907120efc1b449c78e56468c1bb49c3a4ba0eea4c9c3c7077124961dc91b706b122c610387d5104519ce37b8672914b12ec21448a187c20de244cc62f111b17d442548858cee10a437b84af0d99220e08d91a890fb04349544871881229d2232c10f08c91f6608687d890bf1c644924855823e48123b2c71f0ec9214e0869242908f1254548479b8e3a1e6a3bac7190ee9209e38e8c0e8ff70a5493c469f8e361a7a34ec71b0d39038608680e081bf043406f46ff8e2e1bfa380c7170e011bf638b86fc8d371c6c34d46df8e321b7a094c11b025104b608d812c8257046c0954073822201ca037c11100dd18ce38e8632817f043c05f40bb821e02ea05cc10f0171) (q (ReplayFast.packedGroup 6 0x2db2093c15b2325020e401888680c71f54102402d82b604f2015c02b15d64c244d48aeb005600b46f383cf00c636d408e812680c70f3c575802b005a379c396808315d600ac03186c30e4a1c8c2d5872d02b6228c6c6412780562bac52a91b506b6003466a402d824e00b21e7c0631b490d26286830125910d161808700813b1dbc04e4083810600ac66a81a11b190cfe5d4835e866f29c457680c917b108865048aa9019a2a92101c42b098d08063c980de810700ac9848aeb1c2500ae01693090d8615542a58127079e00ac100833704421be47078083040637f46bf84b902362de219bc02d024e2cb2101c201005a4c240418dfd17de47241018dc4840300b40938b2d005615542a59309005a049c1e786a90a860cdc2658200866f0cfc01585550a964c240168127079e0d142fb87250e420d2419b86ab183a17ec0ea8b7c867f00ac2aa854b261200b409383cf068a1be403187250d861c8c2d4838907461cb419f8d851ae631ec8ec8bc9178e4b9a1a2d32b04410cfe38f872d005615542a59309005a049c1e78345067e154410083c31766020c8ec8ba51b72080c6f08241043a2152100c72504422dcc1008c15031617ec5bd471f823600b409380630e4a1b0c39185a907120e8c25c871f010632346588dd68e3f046c016812700c61c9436187230b520e245d992eb1bc515462a586a90a86132a015c7230e4a1b0c03185ab069216a401683a3068a00ac0c481270aa21cd46ef4551805a1fbc39187250d86018c2d583490b520e8c1a2802b03120e2439a8c931b022ea45e4402b8fde00b409380630e4a1b0c39185a907120e8c39687b317c61544015871f0da2325c5e28dae8e3f15542a59309005a049c1e783c3044219a403187250d861c8c2d4838907461c841a28337126a3084336866b0ab62ed4609880304e62f241ac8475192e10e4646402b8e461c9436180630b56056c2d4802d024e1c8438f8de11b2a1b4408e802b24562fc48cb81bb0292189c338866d177915463d9872d0fde15542a59309005a049c1e780630e4a1b0c39185a9074616ac35487210aa2150c5d88de31bc2020c36884c508ae375c25c8c1718a2315462185c70c8a2d844048ba6976300b409380630e4a1b0c39185a90b56056c1c485550a964c241e787ef0f660f0c5d885550a964c240168127079e018c39286c30e4616a41d186a90e42150c64d8c9701061b442628c8d0972305a5d8c3c300122f243ff88010e9620740148027259a1c943918721183a2ec46104be39bbe324c6d58bc5823a32c25d8c28b0936102c0f3869d0c6217d444d47b38f661fba545c11d15151ece03191d7005a1cb48e48bc50f6615542a59309024e0f3c35487210a8613145d884b9174a380c1108be30d562ed25d8c02d0e5a47245e287b30aaa152c9848127079e300c1008bb107862ecc6ca82471b71300e8e48cd897df4c246fe84b90a961aa42a184c5005a049c6ed8555079e1544706845708722cb460647efa612382403187250d861c8c2d5815b0fdd2ef61bd8c4c96f32e0c40e91ed23f62de41da420380c61b0c391872104052e969848dfd0786375a5bcc3db25e60e1a5b2c245231d2bae03192f6946f11f4136462197da032454442018e42088460b86ad15d5018e51b854b0e3e1c842af86c50a86131c10086c7054212bc39286c300c6188c0dd862107b60d1419b873519ba2e9469f8ceb020a09b491292211a2928de2b58b650a96150c265833f01ce4c242aa83d506920d1419b81b916f22dcc5de92831abe33540d08a37020a032c5534bbda6120cfc1a481b904421c8425f86ab1a762d6c0d08ca896e71c943908b7296f34c2419f834903722d942a585430996039c2aa83d5198a354c70984bf16b229c4020807b137d2d962b48b2d86920d1419f8337165a0f1c95c83c3165b4c2490b8dda80c7494c2cf80628c83097c05643638976109a031c7250e4603dc996864106c6171c6e580630056313c016856b078615a42b383a31ae63784642800702360f0c4308bbd0f46379c0968b9f0df208746ca8de323b236e21b1c063189e1c842aa854316ca2cb498485550a960d8c1e74b658e4a1c8c07b4b2d87ee302a320c063189e1c9439085550a860fdc61e4063989e00b4996856b1b964c2439287230aaa152c2b483cf0ace03dc1d18b6500c619045bc8c1b165a301c1bd8c110cd6361464d815d25a236c25bcc3c3176635cc37c811b177a4c5a320c6c30e4a1c8c38f85510a961a2c041837b08ae30ec6038c27078619046f04b65871215542a59309079e157c36187230e421c7c2a885c3044217ec672868b01060dec22b8b7916ca24bc6048c03031619043638bef1c3933962e285c30aaa152c98483cf044233946798e1d1bce4cc46c64cf38abe1c8438f86c5095e0ed440e8cdd178e2e0a672c6f90d5636145d9811b19c92ef638f87210abe2ef25f7c6c30e461c7c37c86ab0d5a386c345868d010611641218e0123c62fba672d1bf0769313e2b48dcb26121c9439085550a960f3c6728221189e17e460e4ce58aaa152c6e583e5265a15442a19332989f372c99685550a964c241e78c4f0ad60f941ed802d0d860e0c1c48ce50aaa152c98483cf0e4a15442a1933719e64ce6007835aa66f24cc9735335a5562122999c3c319e5313e2fc8c4ea663003c08d886114aa) (ReplayFast.packedGroup 6 0x552628c5bd0b0a18aa627c4590486046c08f86f70d0e19dc85c4c438236047c21790b107c23e12483c4590236047c21790b10486047484e82692172241c62183db0a2e0de4406888f0cee1bdc0838c4d8b7a1614311841107e5310e08d811f216230842de811f0236047484e90b11842161431586f70cee22444078bb89843047c08d8f85104242dc1f38379122a23e4406804f111e235433b85fb127a306e20d8a2583f601ea483c11b023e047484e8269217209641328459085e42c47c282431ada35a446681bb038e073c0a6834d216e0b041f3837918de32b4405924918b6017402d8bf501e2079c85d82b5020e24a448382ad05123282217c11f02363e14512842e980f1a1c44b4a25823e046c08e909d180e0f6c1f28ba7216e16f40e78a24980f046c08f903908b2047484e858b04862e4c859847508e63fdc85c80eb01461db43b89249103a224402e83bd189619dc0dd84af21761bdc0aa85bf051e1b34181826e8d87127c3614bc987ca0ef2493c3bd11b74974214442f823e046c08e909d0b163e141c28387081e10bc29e851107de147485b8c1b179240e4780892702aa308473e8061180e01e446788df03f217ec46d4c07823e046c7c29039023a42742c58385070e103c493815518421ebc603856519de16940c783d10bdd308608d811f1e02047484e858b070e0e142078821073600c485783d1015e0f147fb80eb11ed249e08d811f1e0240e4410811d213a071c0c987af180e0e6c85783d1078a23dc49880cf124d301e08d811f1e023e144108e7d180e018446580cf11b12f2608d811f216a047c08d811d213a162c1c383db070a0e245e44c1b8236047c08e909d0b160e1c1ed8385071216e485a8bc9874639f45e48cef215d2f265e483c318e910be21784af023e046c08e909d0b160e1c1ed8385081e3e1441083f720723c041de81cf1036207c0aa874b24461e1460580af1fee03ac02c80d300c2010c73e88f70736139c1e84c0b82b60e2408d811f000202dc01880291cf9248614782d8885f047c08d811d213a162c1c38385081e0fdc0e78155023e046c7c28821207210bc7fb80eb181623f2217c11b023e3c0481c8f851042233421790b3015e00c425d8e7d00f2018446c442f885e12942238550904324844104c118b160e1a490c921023e046c08e909d18123082055c30d0156146c081482192420c340828c11104224a462184af023e046c29089430d62306a621c921023e046c08e909d181230846088921061a24ec61dc51502093086186851f020e0fdc081858b081e02ac1c24c118236047c08e909d181242dc1f28f84924330449508920983b0f943acc3bd0eb20172490c11f0236047484e8c11020a0c5460e84af181242dc7c2815907ca0ef42c58589103642c408390b92346341c49086711285307660888210236047c08e909d181242dc7c283e5183a24a449d92a1122a04141978333062a250c35885fb217624f42df86c9033617840dc4c1d8236047c08e909d181242dc7c28c1107ca2084074810707ee162c0ac840f037607341c2805d020611f43ae90b9258e21cc5fa8c1ba17630562df86cc98271be44a14c118236047c08e909d181242dc7c2851f0a3614841f289431272248433890b9181b162434948218236047c08e909d181242dc7c288210fde40e428f851507ca24ec605c4bb086a42ca604c5bd039e16146048ba5061a0412604c51f0a4218aa603c11b023e39f47c28f0100ee018446842d983e20b641a64c0382de15fc2d74be39a1e31cc472c119022e2392320c113022e1902466c8cd176523960b68032919b10dc466844b18062fbc472811f1b7e151408c8113022a15346768be31a81300e466844b086e15141a181190226045419e854d068e0cd408d8d7d250a338469b8be3898e12ec46c88fd11d2109c02891fb0086207c1dc48cd86860cf41a383350236233494288e5823e2fbc65948cd8232155c2a6811f119a23945f78db703620f646e183c917c6234a5f7c115022e499a5decbbd06bd2f8e08a8117011208d408988f7023e0634489804f19d92396466811b1ae2044c08a88e5031e34dc1e288f711ce03244934bc7857a1322472c5570a9a0f42466c5570a9a0f4446648558b0e2152466c119022a2f1c48588cd008623925e3c119178e011c5e9c04111a52f1e08c811511ce01144644bc58e52115a5ded207084d2ed622e92129767045408b808a9763046408b8032975317b42f782e309e61bc25d3c58b07052e960e7858502b10ea62b7844b06da0dac21884330752143c3614b7d81460de43b9881096f71604382868a8cff37ec33f872496f31a046fd4b73893a10ac2414b718b762dbe2bc8d6e96c30b7c16c8339065e084413745358a5a14cc29a86ad05ea49f2596c47708612bae3de81a895531464552c30f0d0e1c3a4d4c2e70bd21bca03ec1fb00f9228e2cf92f48c17174c305863c8b1f18f4379858f0b7621e66b786f490ab11f41c347fb90f202ea3f7c51b10411ee617185630b761bca3d9c5790c6a189239ac4e709da10ca396c08f01160a5c93247258b6e49ea015c02b24391c8e015919e8e4300ac5e9471f8056466238ac02b1ba91b0e01587b88b5700ac38a455980561fea2aac02b258915460158558869b00ac1a6454b8c422c022a1c0cb14cd0f3e5b78b710d56))))) (q (q (q (ReplayFast.packedGroup 6 0x55c185828d0055321664282970522171e2e3813c990b00cc3d7931898f71bbc37a853d09d21c4c3664c13982631361f283e1227124ce18a85210209245621b808c91ab13a437948cf82aa157409d4197832e23e449988ca832f065c467805511a9065e0278933122901f603e8c0b032d30860e6834c98273ebc1ef8faa981705bc2b5813b031a47725c8c1b10ae217ba4aac56b12a715ec93f493d83da01ea494c4391779246e35686b1129d23264648929123617fc49e49298bf617e448a48dd8a261b0438748c9928625542fe891c8fff250c482805111bd181e18986068d8714742e6c30f0e1d05fe28786c2813f0f141ad407d8b9a24a408f811d1e2201f41ed819700023e5c1f283e121de43a40e885831192017c02880611d1648646a183890736116487383c506b61ffc400881d0776027c80292db21d612e45c390f508722d34878409f8ed6065c466809f016e2374019817f069923460d885710be5232608e811f00fa3e5c1f290ef07c243a42c185cd12520f6c0c992191a86412c24f87af11a2244c46580cf01d6232446c90050a92150496d84c69227146c95048c9919a033c06488d91192143c27585508b9b01f41ed811f023a244c87785bd0b9a066c7cb83e121d2160c90c8d430c4a1fbc4998953119e0154465495383f61eba499c05300a223ba2e6c11f023a3c440cb81b121da0f1c0ce891321de01f41ed85cd21d20f847cb45cd823e047487685bd0002160c90c8625071218b42e68d0b10ca4bbc8734913823e0474489807c925301f408f811d039243bc489c3e51f2d208625c8d9080fb01f408f811d1e22244c8738929104243b41e383b9103e47ec08f811d1266112c8754933823e047421384bb209524be97e86e09043047408f88211e21249e25c84269043065c08e811f00fa244c8738577036204ec2dc8821077e0da4469c5a50bdd208608e811f00fa244c87389290772207c8fd904b08960d8c875407d823e04740cb84371252439c78883c517220e24410807d0b7206c44698e8b071a43a42be8383070a145c49785ef0822249a497c11d023e10dc49490e71e220f145c888d31d160e34874857d0712065c410807d0b7206c41c183850a2e10341e884f30bda249e31a83f691a7065c03e81b1104219260c1813a80fb10dc494811d023e439c78883c5172220841dc8819109a46d43a88389032e000487683d3125e01f48748df5030604ec0ce804b00be00da03ec11f023a0e2478881971816254c08f811d032e302c745857d21da3c4409f8649082201f449388d28c930854485811f023a24cc0d985a90b8a1a54328864921e1254e08f811d1d1600044a94c0b8afa060c6cc813b006e37dc45e4bb98b7a49525c8c0011aad24a608f811d032e1fc45478389077e0ee440d881923461d2c3a8837521d2047408f839b1d160e240cb857700023c444948953833a249c025493f8b061892494c11f023a3c447458197000204ec0ad8027124f01847cb491380020f1463a835e921f08ec0bf813c920f127424348dd832e06bc410823c8ebb05b43ae48218ad6065a40ac6d1122223ac02088dc900f13b42a8475d82760b7c09e45c78aba055a217c2e325110f5e20683f687a70f5c2a483d2836706cc499890b0b8a24d20d9c1b30b8e170c48841b3921e17244a941978236047c08e909d036610bc2c4819702b11d1e1c6835a885f065c21746078a3a4b1a0cbc11f0236047484e8f85039e42dc0dd8193032e40e41f2874700ba30743ae84af097e21cc85d86070dee1b323a3c11b023e047484e81cf216e3e141f29039032606cc41080eb1fee02d422c8b93216611d40838bb91252202c0678b90885f046c08f90b90366208408e909d24da42c4217815102b23e1481c8f010b0a2ee461783e1020e201c1df83c7078a23e43a490b5215e03ac3a38ff7181602b23f9c04f11bd10be0d98821023e046c22c8461016a3fda132c4b9124d09662888517086906ce410811f0236047484e8f85085e42c43f989071fee099412c8269217224fc2de81cf0b0a02bc81c83e118a642cc0d990bb097e2054315893b0a261c3a40ac585039e16f440a85410a22147448c8623144a236402788fc902b073c3878c4c8367047c08d8f85216223342de811d213a073c2c2815507c23c0441084352566130c26085511826313440a84130d82066c0f8834d036642d41e388f711a6013c4894c1391f2189448a841b184124fe08d811f023a42744838ff704d242e412c82650fe610bc8588f85104242dc1f380af020e24e4609845b0b7e42cc21a88972566250c335893f0d4e15fc6b74c138236047c85b90b921761c346094c21809e2352483c7f3085e241c6104c6f88624ab421a4c4f838e310e0fc81549843047c08d90b11f0a0f8408d811f2162208447d846121721174859811d213a23e42188435020e139428881cf09961c1462649078236047c7c280eb20711fce08d811f0fe640e2398c11b023a0074143873102bd1fce08f811b1f0a10bc858845918860de440592490fe606ec02e890701d63fda3f9c11b023e10bc858845918860de4406888f189e090c08e909d0fe6145c62682430236047c21790b108b2310c1bc880d111e313c08387f3823e046c7c28821023a427447c89151286013c46a8c51216e30842fd90b9127a16243f98c5582f2) (ReplayFast.packedGroup 6 0xcd470886fd0e1e124c0898115143a143438c811912da04244228a8503ce102c1f883fb113e1b6434f48458226045450e850d0e3204644b681090aae0d1c31e85f70e02230446288c725560fc434f81db0db229144288613080229e237ec719022a04644b6806d022604242ab86690d3a224c44f88bb07e2077c0ed81e71472291454291f90c2217dc37e84929063084c3438434841b1b3c4f3820d0d9220c2421c65514fd20c60368115023225b436b8c9d003e007453585a7145d1b5e08c81170ca6169c01946538232045c01a43738076007464e420d8d9e151419a820d0e261c3c128c5bb0d9508363678113022a28744f3806d022e19f433d8a4f0162025469980998b7e1b2a036c5450226045419e854d066a045c35486f306e61c3c388858104a219f433d80b100da1b5c15489e7013203243108a83149e026c10640998226045c058854d067a1aa43798b01158e2bec04c820d9a4a345c368820d0b7a194c69546d78226045c058854d067a1aa43798ad717da2f9c5d7809b1a4a1b443508d2a80db1aa42a283350e1e19a4388854d067a1bcc0898109022e12cc25e84b7079e1b542a1871900da032c4dd932515aa123c231c8491086118a036c7190226045c05881190212045450889671496297c04a827d05f2123c2318d25108a20c436b877f07ea1fd403680bc879f044c08a919e84a30dcc2a6833d0d521bcc089811504a20f3c8cfc0cf019a1abc51143cf8d52151419a870f0cd21c4408c811513b60f3c4dd80cb12ce102c2008a630c1e296a1e7c3cf0da928f608c811312f2079c56c49db8226045456d80cb14c9150e08981150a8526ee08c811312f2102c2008ad90c1e2b4236ac113022a045c4ed80cb13c50f3e25b84b3021226ea128c6a90a8a0cd41b9870f0cd21c442a6833d0de6044c08a83cf05520a8c15386d504a2226e54380c915fd09464f386690232042408a871b0516126c34e88931136227c3ed85f507e2467c4dd91bf0192142c28380ef12da29e4541825103b6187c3438a3ca37f17dc08c81131306349c0ed8afd0c222aca8cfc5f70232044c70580c91306349c2008afd0c1e2bba705c5f7023204544b68d2708022a143078a788dab153419e86a90de6044c08a8def15121b4c36a8e0b0b7a280a6f7c0c909c62c024f3c113022a045c4f380c913bd26ee38d828b09364cd434e43cf8bee04640898109022a045c56b89ab17da29844fc8beb0e32138c145849b0d3a226c44e85f51a4e2fa43078bdf0a16100442843738a9a0cf435486f30232044c08a8557022e124c38b90f521da2b5c4d58bed14c227e428684e3233e0dcc0ef81e703c6076c4dd8be916460f3c8fc85a30b4a184c5f58bd517be126c00f840900a24b0a1b9c11514c2153419e86a90de62fb427182d502262b5c2868301022e27e408c89ab0e2e04248df832d07e2231c44f924523922fa41b98beb0b422f54204849907f50dce08a8a610a9a0cf435486f317da138c0898ad70a1a045c4fc811913561c5c46681090cd6126c5f388510d3e102420086d117aa0dcc5ef837b1bdd472608483f11102046469389aaa37f044c56b850d022e27e408c89ab0e2e0424143828b16462fac2d18be90816169c3188bd510fe1264428519f8a9a0cf435486f30226045424990f521da15142ab83470bee18f45f485f923330fdc5ef519380e21d0c39d4cfd812a09f467e80fca1eb044c08a86b10d5a152a876c113022a1aac2a1c54315b9412e2a2855707ed401619e834703713c4665383c71aa1194e32985629c3b09841094e1b851a09ca647c2a9097e312c37c8c8e9c270c4c30e81d50b121c4a707c2b104213836287848081a71e0c0694e098e1e2dc43894e03823a000a3acc3e5037e1d62700c385081e0e1a6fec5b70d9937d66ab84bd2529379e2db86e70d95378e27383d49bc315dc8e54ddf819a08126edc39b07091d1e00487469baf0f948e74dd5886e023a490c303027e24845db4dcb87be341c8dc8c4a99eb15ec64440fb85e60abc67a80fa9b8b15f41cc85690b592d460d08b50946f0d0c0898335022e02b451b80ae9b871c1496e46258b0a073c3124db98aae153464485630aca0f626dacd49071a31da6d8cc7302ba343a457c113022e22ba6d7c6a10cc136ae3688dce9b4b037c07c87950f15366605d877923291fee18c831b0ff601926cac2d50dc136462a985450b12162c2434d8d8ace1a842d74d85809e33826c0c437012135fe21b821501211afe35f871085670acc3634d7382ea00ec14881569adb104c49e4d69852a0a340ab4d5f846a4af2101c4e50a1e080a6abc4bd085122f61d18382883300cc01c84191179354e2b292289a7f0f845ff4d3b807200cc24f84190aa1349e0f3840b0c611226145849b017a349c0384485891214fc2424d15893e11fa679c04f05fa03f2675c28b0d353396290810299bb33741098cd9a4c20c1c082847119b1337618680ab020a336628a843499ab12f42134cc58ac205640ab820f04260c140f5829504660d32658c4a5093a0e12654c58b099a132c288846d070d06de29e854907ed06d60db81b50699328618785190d0e1c4a64dc2e30f2d089694d8224992f0e1c31286270b762aa2649c57f0b592f3e22e842483a716140b6931325c62f3c09e81d3190a00aa646c16d0ad615fc8ee813d2626)) (q (ReplayFast.packedGroup 6 0x211c4ed869b09aa299c35c8e1310111a6e0e286d509360a2c08c81150196259c205871d0a02042419e854d10a2227434d863f0dea0262423c545066a1c4c08c81150196259c20581e70e3a140436a811302120cf42a68117233e19ec52580b114be025413e8d25091e1a8437a8d2b23d2150a310c119022a032c4b3840b0e3a140436a81090bee185c30e861f14b60144404862113b6467c33d8a4b14be025424785968c43126c3104809822a0cf42a684d509a2299c52e86570de9188608c811512ce102c0f3871d02120d26428887f0c61051608c8115038a032c4b386d500da2334089831d060203c407682fd05f2124c51f8a4b150e467c53189db0816122400e801323e628a43d68e0b029a05145488db30c2e1c148df41c5822604540e28ad710122fa41a4830105fa124c5438b6c869304540e28a6102262b5c2ab834710122fa431e892f0c420b5427185f7022e27e41a48beb09360a2c4238119135601b40848aff0926143438088c5118e21441f8840103b62f7c3098b6c95ff155c1a3863d023226ac0898ad702122a1c3078b6d17be076c285840107f50d162868344925f0cf42a686f310f32dc437a4809822e07144fc834917d6126c1458847022a298408c89ab02262b5c084833d0a9a079c205860b0c421bcc37a887901ea0b3416880db172e2d5440986590022007459188090afe49fa43cc11315ae0454180820d092503d607a840b03ce0fec19680dd160e306443680eb017503d60f380f48c17079c24d828b05aa182c07ac0f501de3662305c2d509c6102c0f3849b05160fec07684648693211c0e2811713f2045453081191356044c56b806d0aa60d0c084833d0a9a387c305828704fa0a0c5918baf172e168c8cf8be90926102c28688790dea1a9c2d386210cd22f542718499069121e608b89f9022a29840898ad7021218fc32a865117ca188426e8495125d211e0e2811315ae01b408a833d0aae15341a3871d0e2e1c646358be90926188435c863d0c1a21e2305c1c52392387c305811713f2045453081191356044c56b806d02120cf42a68347065a2b848ca8c191c1206f42d88bd523262c8c00e884717ca2bfc37a86210b42138c3ba816717d204842e281b916a9464e0e291c91c3e182c8c951c982262b5c08a830105f2124c8cf8bae9c3f04540e28a6102262b5c19e854d059a0b545cb8e1f0c41464e08b89f9023226ac084832d1c12169c5ea4e09983212645e84aff8c7e193c31084e30dc1182e08c89ab03c6079c59185a317d1071603681190226042408a89e7038a032416389830c16149c299852d092a123c24c849b15ee2bec5728aff151219ec2498be718be0fc40f181e7153e169457e4c5f82260a1c2d38a9e97cf154c1a18113118e22e437f86690d4e18fc3278be68cf7154c2a28343066a19ec5d6ce090d4d2a26089811505de0bd456387d1a33e124a305c113038a032408c8983058e279c08481150c162a7c00e81e3050e2a242498bad15fa1c7420586fd05de2b1c8cf8aff10260a1c0f1801d0226045419e83470082088405f81b90ef604843da87d08dfb0a1c37e4bad8232044c4c181090aae0d1c31e860f150e2bbc5598401175a0bc462f91929513279c1438119022603244c182c702121c5c17a86fc8c17044c0e280c90232260c4f3806d0212045419e854d1512182c18d827d05160a0c5638aff157a168c57e840b233e124c37d86690d022bec28286ff118a21446f78e1f8ca21bd237dc113022a03248cf84930232260c20582c70aa604243be8dfb1bde2c04364863f1c3e1b8445a88b70bea214437d8d26a33f154c2a283350cfa38246fd460b838a0324089806d022a182c17882f51566124c5438afd1c162c045488617233e46fe2a283350d961c3a8cfc8cd0e0a38442e191c29523151419a8a909c170cf42a686f31b03083437a4a9181321c42543c557068e184431e460b838a032454481190226260c0368109022a0cf42ab854d068e2a1c0ef81db03ce08845598afd0c1618f42d285f70c2618445728aef09261b3420485090de61c046f78a90950f07140648a890232044c4c182c713ce04248ca877917a22b9454385a715fd2f9e3708b00950f07140648113150e2af44f381191306042454482c7232a1de41968bd115ca169457e879307ea1f941f8883f1172233419e854d17ce1bd431f865b15ee137421e4a87821207140648a89058e46543bc89e7150e02fa21ec0bf01c610f400992e897cf071416380c900da044c08a8def16021dd437086430b8a18fc55e82210ff207f41564bd1803e02fa544c1130e3a1c6c57e85a315fd2a1e08981c5019204644c189e7067a155c2a68347003e2b94543871d0e322bf42c78b00950f071408980c913ce04644c1801f15ca08541638109022a155c2a6832d0f26038c19b8a8718c62bda543c115022e3602422c6510c9e024237ec01d03c62f420e2c115038a1a7454446d9982a1bca34ec54d067a1bcc37a8c15041b151419a86b9140638220e2c113022a2874179811912da279c2ab86cf05920834543828b09361b6436481c503be076c0f38a39148a2a1430891f8838b1b3c364849b05161c6408a811912da044c50e854502120cd41f883f5113e22043e0869d0cd21c4c2fb8e0b247e2a14307861114f2291402881c48db30454089806d0a8a) (q (ReplayFast.packedGroup 6 0x1bd21ecc1130c1e24bc5794349982a0dcc0e2806d069235446aa81130232155c1a3863d130a1bdc300886910c6172c0218ca687670ee4918881886e701b41a48c150232044c2ab834706e618f45438cdb0766261c0298ab687670cf42a6887886e704640898985160a1ae41b9816715690dce2a6833d02262c1437a8afd022e1bdc6a8811503760dcc6aa861d02890dce301886910c60ecc2e543498d9e0262128c6cf04a109fe3f282ae838b044c08a8a1d142201b434e8a230d5e02646ae416780a6336a0a2c34907b101b608c8113022a01b40e28145019e03344b18167143e079c205837304fe17dc2c7849305ea18322c7c27f0bee0dcc08a81c5028a033c08c8113019a258c0b38a1f08161c74084833d0a9a14d42bc8d2710fe214426a84d11446286437986f50d72195a294d2d5109109fe2a283350a5215842c7827f14061c4a13fc58f0c7e14a42b08373022a07140a280cf0232044c066896302ce287c20581e70e3a045c4eb806d119a042419e854d09261b3417a86f31446135416486e1116e22e42bf857d10a20fc46d98df9091e1264143827d04fd163e2948373022a07140a280cf0232044c066896302ce287c20581e70e3a045c4eb806d0aa60d0c19e854d0dea163c511849309aa0b2417a8683093615ec3538a208a530dcc08a81c5028a033c08c8113019a258c0b38a1f0816079c38e811713ae01b419e85570a9a14a437a8a2309aa0b242c784930d920bd470885c3142a1a0c24a84991432318c50946838226045c08a89d70aa604243fa83fb117609f414586ff141e28843348dfa8b1f153419e86f5152114d608a8113022e275c247849b143619ec510452986e604540e28145019e046408980cd12c6059c50f840b03ce1c7408b89d700da042431f85291446135416486e1116e214424a848f0936286450d8a210caa19ec5068493050614d2294c33d0a9a1bcc294865924fd14a62a6833d0de6305408a854d067a1bcc08b86b907b3195c04843498cb21ee20b3c1c5028a03340678113022a155c1a3863d02ce13fc27e84930c1e285a0b3c1c5028a033c066834902ce044c08a8557068e18f44978a230592135438c811912c6045c4eb806d0aa60d0c08488510a7622dc3bf86e10c7e0f64509801f0a5228842d186a70076327438286c88a53044c08b811513ae0a2c05f43d98692044c08a811912c6045c4eb85a10b4a2884503828b003a02fa1a4c113022e04544eb84990936284c2d08a2082cf051408981c5019e033408a8557068e18f44978a2305921c642fb811912c6045c4eb806d021214a42008409142e284c1a486130b42124c5058a2105ea076c14591d4828b071403681190226042408a833d0aae15341a386d5028a28444bc83d902ce276c14586830a52102c200840915b22b44566863d0692184c2c785f709262aac2a182ff03b60b548ea469780262334616468387b2071436a816713b6126c0898115028a284426b810906e614ec145811912f2233421e8621802630b221ec77f017d0dce25a81c48693155c1a3860f0c79059e1ec8113028a071408a834906e6059c27d84ff15aa19ec24943d9822605140368115067a153438b871918d6124c6c08adc86e7044c0a28115038a1b5424a848f09322b4c56a8acd0cf6124c1b985a1147a044c56c8349023225e41a383350b4e2a5400e828700e61d8c58385b110fe059431881410bee17ec0ea8aaa86e7044c08c8979022a28442ab854d0086318c5674349822604644bc82cd8816102456c85a11599059e0e28113022a051450884d7023225e436a810910a21fdc29d88b70f6e4904951877f02ce2b642d185a1152a2b341438bd082cf07140898115028a284426b811912f21b54036855306860cf42ab854d0c5a079c166863f0dea1a9c2a1857b0eea170c2e28acf0442059c569834915720a0c5e88c6315990d2619e85570a9a0d1c0dc83d90ad604bc1b085ac82cf044c08c8979067a0d1c3238ab9037204840978a95003a0a1c0b342cd822604644bc81151422233419e854d1b2a2b7437a864f0ca22b4c55c8283059a2f4421e41458692153419e86d9023204540e280cb12ce0dcc531840b03ce044c1a484930e2e051428086d500da04242a186c909aa384431089db0516126c1fd88510db6227434f4621823204544b386d7193a007c00e8a570b4e28a2306c701118617d43184373822604541a484930e2e051408c81c50196259c28086d500da155c1a381170c7a17dc49787010a861b2446088c5118e135470892ab0c1a276c2d185a106e628a2306c119022a259c084828b09361a7c42886db08020fc452d81db0c2628fa1a4c145023204540e280cb12ce14040368553068604242ab83470692298c31e8a870c1a183c304892f147e296c404854303b6013c2008cfb1a121c643828b711a0a1a9c68089db0d2e1a6498f4349822a071406586d500da154c2a2834302260cd408b86210692276c8cf867b149602c404a8d330e0a2eb21a4c5f70232045406589670816079c38e85010daa042424d8349022a13544978a668c43071406581150c4228fc0a2811912ce140436a8545067a153419a87130e22211c33489db09361a6c26a8a670dea1ae431f880919d61a0c342889314be292c3ca809b19e518860a281c50196151408a8347066a188438987110cd2) (ReplayFast.packedGroup 6 0x4a7411146db8226045454280c915f91a76089811501be151419a870f0926279c0368119022e18d42d185a100761b6c34e801d004626d236dc113022a28bc0648a9e8daf1a8436b46d9803a0a1c03980db07e11b5e08c89ab022e27e403686350b46168459186af8076007434ecc9d19321be4648469b8b6a493a34cc545066a1c4438786790b6a4c4230bc0df0c2e2faa2a5c0df022604542a5468385ea1bfa314c1b10335185e08981151135173e06f8113022a2ebc55f80cb14950f6610e87390849049e426864c81bf329c06f806d0b6e1b342a2833507b2037c03685b7024e379c6ac85890ac64bfc2b78d371a8a002c1e285cf067d17962db85e50ac5180e30f8a908b9f0d0c19e8347066a10dc21c84331a9d049e03680df0b6e049c1df83c51a8a15bc69e8603033a0efc3a78c770ade23341b485cf1a6e18a45cf4603868e0cd40cd85ef0c6a07522e7c1b111a604ea093c06d01be23340938dfd0e0a35542e789f48c03116405745f18af232222e5c5b71aa5049e03680df0b6e151419a812707b3354c389412780da37f406fc0df07b234f206fc1131aba037c6ad8545066a1c3c0368ca70b7204642ab8cdb0b9606ec0cd819d036234dc00581271aaa0fdc37c83e5187d049e4668585024e05522e5c06d0a8a0cd406f870f0b96073c2c745cb822a336c2a2833501be1c3c6ad8ca71aba04642ab8d550df20f945fa8873238e0fdc1dc89cb008629f21ecccdb1aba037c6ad8545066a1c3c03688cd07b20dcc6aa83e506950f660dd81bf0b1e355206fc3d90a8a0cd46aa871101be412c6538d5d0b96173e1f28cda8b9701b408c8115138a30e45ef8a790d5a01040218c3716be17a460240df99b635742a283350e2235542e5806d194e16e41a18119067a15341a381d50b1238749888d410de2356406f806118ee239469b8241043a15142ab83e507ee2e8c3588b948b9701b465385b91aba23341a1833d068e0cd40cd81b11a6e336c00583d91aaa412c1f285c30972353c21a845908e62ffc6a445c38232044c57789c5009e2e022c7c5b50c6a15e431143d986e601b21eac47308690dce2da8d52855f079c317420d83ce102c44c4201893634c20d1c2130ac610d412f8d9082631be433b40fb84720842070c2110f2e10ca06fc0df0d5e1aac4d740df935a1ac44ea406d81be080408a806d1e220cf42a68ca7026201045388a5901c21aa435786f314e503860708201022a01b4788819d194e04c40208a710a0229646a881a31aba03ec2df86cd00a2066c53781458c3e412a098c06d1aa2080408c8ca7034234dc7888545067a155c2a689a7137e05146ae813101320fcc37a8b4d07ed051608c833d0a9a1aa435786f3138104c6070811300da3c441008119137e14044d38d51194e068469b81a30a8a0cf42a683471aba03ec2df86cd0132265c15786f481bf080408a806d1aa23c44070811901be357404c86cf0b9e21948e383bb077204c44b489a709ae0bcc0a2413180a2336a06fc06d041a34dc06f82011e22151419e854d066a1aa4379813106e61c442de83d486e70dcc60b86b118490f560368f11041a34dc6a888cd1b9e1aa4100806d1e2235442a283350da20dcc6ac87110e1e15d492741318d52151419a8bdb16a62c841b981310e22494438742af9c2648ca06fc06d022a04641008f1101c2151419e854d07b20f544b489a7137e135c16380df05e614043c58da50fca025404b82af134226f435486b10d5e2a9437989d487b3080408a806d1e22038408b89f713fa277417984d707b20516163814487b30cf42a681170d521abc37989fe87ab056c08c8117003a00cc63b420d840201b46a88f11067a1534090820d0dea356404c8d5d0da240145ad420d824208040368f11041a02646ae900516b22d6c3578b5286e717c435586ad17b10d262b386a10b5109460e78154841b048408a806d1aa23c4419e854d022e1b3c37985cf0b7e1b34432886710061e8c1068d45001e46846bf812c841b16fc2a28347200a089c709819a8403155c2a683d4838b236c1dd4145855e08043f540e18a9a0cf40e286f5028a083407041c5813203820a2cc1501c301b40898545066a357407081450e22059e0b386af0d5a2c0a0b3d32315ad0516089806d1aba354407086d11ab205142e185570a9a059c1288ad7159e2aac35581c515bd094608985570a9a1abc3568aed15662c0c0e2c61d0c2e1e320b3c11300da35746a880e10da235640a285c30232155c2a682510d5e1ab44c18aed1606059c0e28aee84a3044c0368d5d1aa203843688d59028a170c08c85570a9a2b5c4bc8acf0d56059c56f8ad1038b186c30a878c81c3044c0368d511aba153419e86f3028a0714630854506860d1c19a8b0115ba135c35882c716161c3c12880e105de2b2434384350972353a070c1130232261c0f388cd02120cb43c980e10082010c6e74251822e044c4f4827d05162b248cf8b08828b01b40898119067a155c2a68347028a1bcc6ae82510c7a0d245808add130e1ac45858a8707b2059c55b4349868e155c089854d067a0514379806d1aba094431e8d510a8a0cd43688d5906e62b5c355834915bd0dce2a28113066a1abc3568b0306931c3c3048a0284a32b6457e86af1609051660a83730226045419e854d022e0d242dd825107b22bc4582861b028a)))) (q (q (ReplayFast.packedGroup 6 0x2b9445a85f5003a2a7c2d288590db50abe06f806513ce032407183e901b62a2430b849b0226045417a849305e22acc1778ac70232260c163806d0b821514084855707f61b6c205848f044217a42f38aed00861384157887f160e214403783e315de187c1fb42af8232044c4c1840b0a8a0cd415784978bee1c44389868524fd123e205804103521ef443b863287f7151419a85db0c221c444a9871287d3046408980df00ca03244c1806d0e3a1c6436d8b010bbe2bb40218c5c81c7046408980df00ca03244c1806d0a8a045419a81df03b6079c1108ab30db6174c2f080e302cf1844365871081c7046408980df00ca03244c181e70db601b408a81df0442178c57685e11bde152c16385c102ce1dd445b879301c5036e08980df00ca032416389e70212045419e854d01b6149c296848f092a126c24c8afb15ee185c572867b18be124c1f88be70d5243d432786f081b7044c06f80650192279c03685c1022a036c13e828b05062b1c30b8abd233e124c193854b1bde1b2487a8775116e22b445d83e90a0a2bec340869d0df61b6a1f4c1190226037c03280c913060424428840b0dfe1b6c334869c864f01b419e854d0ca203d66fe86f081b7046408980df00ca03244c182c713ce01b42e08109022a1cec570832d0bea382406d86fd01ea0c9c1fd8def09c20cdc2ef85310db50c9e06f80650192044c54f8ae500da1704193862f0b4a1b6a193c11301be019406485450aae17dc1f483f715dd03d60848065058e2b8406d83f111721cec2fa87430232044c06f80c9130601b42e08545022a0cd434f806f0a4a01040218221066e17a42f1854b0db61b8c15786a902ce17dc38840db8232044c06f80650192260c163806d0b820454202840b066e1b6c2f1822100822baa032c0df00da04640898109022a045c56b89f91356036c0328327092e185c38d849b0c1615b46f3869b09260c0407a853317d11a7e39d83fb0e860374037460b822e27e424b861709361c6c19380db023226ac0898ad701be01b4084833d0a9a1a7c5f4860b03ce102c07a8bed01e203b437884890b6e1e5a34fc11315ae037c0368545022a0cd434f830105fa124c5b686110e221b6638986d78af61c9234fc11713f2125c30b849b064e019406d8119135601b408485328cff138c37245338e36170442f869f17da227c2f083f103be2d5224bc32700ca036c08c89ab022e27e406f806d0b8204248e4849718d214c45f485a30b422c8c01d801d1929125e06f91c9064e019406d81191356045c4fc811315ae01b42e08109022a15b46f3869b09261c5c24b8be903ce03d41f8852d092a22e45f286e50c9e2fb224bc113022a037c036856d1bce1a6c36b8492864f019406d81191356045c4fc811315ae037c03685c102120454193827d05160a0c2e78617172e467c249850d092e194432a854b17ca138c24a86e50fb222dc020804310a22d5419b840b0bc62fa224bc11713f20a2c30b827d0b9e0a1c591832500da154c19e854d0b4619fc5f486f10db2152a032c11713f201b42a9833d0a9a18fc3c88bed0de2019413e828b0b9e19fc30b4065823226ac0328b5503be036c08b89f901be04243c785330a5a126c24b86170f264724196478f80da0cf42a6863f0f222fb437885b7023226ac0328b550082077c08b89f910e22f543c7852f102600744518b228f1f04644d5811713f201945aa887117aa01040ef80db02262b5c06f8109092e222c3c78793003a1de459180bb0b4e03b430b871b06591e4608c89ab00ca2d5402081df022e27e40898ad701be138c3c8861709360a2c42980ed0ff51e4608c89ab00ca2d540ef86d917d21c6406d811713f2037c08491c90b4616845918bd5050e3824196406581b604644d5811713f2044c56b80df00da1ee42a5871909c61e4419281e303ce2c8c5f485a30bc6185c5ec849b080a010c032887d0f1e03bc3bc80ba8f231ee42a581191356044c56b806d0a8a155c36c8be90bc62f6420280430f221d0c037804f00a22db45ef861307ed1e4608c89ab00da1ee42a586d917d2178c5ec80db0f22038a36cc4e30e32036c08c89ab022e27e40898ad701be01b42e08109022a182c20586172392216443f88810bea2c1c1f886d904fa2c8c2e785a7233e2f5424984990a1a212a3dcc0db023226ac03685e10bd22fa45ec804309c21ee43c880648f7304644d5840b03ce01b42e085450aae1d0c2fa886d0c5e0f942fb919881b7037c036832305a2036c16a8b5517da17845f487b9023226ac205806d0b8201cc583887f0c651ee65aa806d0bae04644d5811713f21e5e00e801f1646228c5ea478d8dca101497e453183ce102c298478b822a04644b68a6101be01b40ef81e71472178436d469b8a8a0cd4388869b0e1d1c062ef90ec8d5f102c44688588d33037c3c5806d1bce18fc2e08113022a045c34c8493108a044c08a8a110602140408c89670daa045c2a190ed09aa1b7445688b5117617d437f87010cd217dc42c8a630b4616843578a288f1701b46f3863f01be170408c8113022a045c06680cf12c6275c34c84930d6213fc17a873914460b2436f88ad116a22ec2fa86ff0e0219a42fb8859143e168c2d086af140d1ce608b81151089088e089811501be01b46f386990926287417989e70c7e042415190f505521944524828315c2) (q (ReplayFast.packedGroup 6 0x1d8c583877910fe18cc53185a114ae03be24c80be81c7019404b866901be01b408c8113022a045c067896313ae038c503828703c600740778a1f0b4218d401d8a131922126420481450f6e059410092d900e108060a08113022a0d1c19a81bf03aa282a0a2c1150232044c4b18409022e275c24c85450aae2c1c3f6807107220dbc1f383f9142d03be0898117022a037c03280cf13ae04644b1801d00da170442c887510fe22ec077853509261ac434140ef98320a1c05f406781be019405d806d0b82019c2d380ef119a04640898109022a1b544b38a1114c6295c280871d03ce102c42c8499003e21fc58387ed10a201cc1c984d309a2003490740ef80ca037c03685c1119a04640898109022a045c067896313ae287c509871d03ce102c42c8499003e21fc2fa8b070fda01cc1c9800d00062014071884b09a6385a071c06501be044c08a84ff09f6124c33d8a1a8177044c08a89db019e288204bc0650aa60d0c34c86a680cf045403385a314c9019e03280df0226045406785a31441019606f8119022a0194530896d0176078c0f38a2f0db60a9c03680650176037c08a8a61023225b40f386db00ce077c51c85dd0ba6078c51781db148a0c940898a1d022e277c1a183350936038c05e8093012a025c5278a83029a09cc344856281c7019405d878b0a96045408c896d03be28e403680df14c2079c36d85e314e2137c20283230656044c50e85c102121ddc3bc81bd10921b8c285831b14f101ae07580f3134a02f2033c115023225b40358067193d02ee089811500ca287408b89df023225b453080df040203bc075804f00a2291453c814504460c841618a49064e185c24d80bb00da0454032820114c2088c06f82c51472178436d80e30b821dec2fa86328447044c08a80df00ca08040778a1d023225b40278a4500a229e40a284930e2e088c07980eb14c20bcc08b89df0aa60d0c08482a3066e185c15783f5232a22ec3bc86ff017a19a424a86a70c9e29fa19bc49b05164692151c11500ca04644b681170d2e277a111c115023201944b68113143a03bc06f80eb04022984179811713be01b44668109067a153435482a30de215b434d84930e2e088c30b849b051646543bc832d8c4202f2077c20101c604540328a6101be044c50e82f3022e277c08c896d00da2334084833d0a9a03bc35482a30de215b434d84930e2e088c30b828b0e761d0c310807081df045c08a806513be04644b6869701dd068e00991f3119a156a077c20101c604540328a6102262874179811912da01b42a98343021201c458380ef0346185c35382af0efa379c5248c6b05860cb20d1c115023201944b680e300e22c1c1008a6102262874179811713be01b42a985450686042419a871b051612241968093012a025c1628a4f150628e413782730906175c2f381a281df045408c806512da038c038875f11762c1c5308113143a0bcc08b89df01be19a419b86170912025404b80ef149e2a0c37f868709250cde100811500ca29840898a1d05e601b408482af068a0cb416282c3147229242eb85e7066e0c9a1a2c11500ca298406f806d02261c7438b8c6b0db6124c2db85db066f19e42b142af822e045403289df04fa0a0c5278a49233e0c9a100c0e3022a019453080df02262874179811912da152c100852509be136c19b8a7f055e0fa424986c9068a0d84038875f07f622ec98d4361822e04544ef811912da233400f801314d64ba41b08de487f70804157811500ca29842a582c90e32044c50e82f3022e277c03685c10aa60d0c0848761160e06f419686df051618fc3538616868b044c08a8065143a04644b685450aae014453c83f700ca04540898a1d023225b40288a79009e291406f83e90926080415780e314c201b42e085f70c260d1497286da87d304540898065143a04644b683e914f20fec027860314890fee032811507d229e42a5820109b629fc08980df09be0cdc2928a6105921c640718a1d05e6045c4ef811912da042467e8a4f233e185c145873b065a1d0c3cc807101fa004400f809714d62a0c1bd885687d30454032854b0402136c53f811301be137c19b852514c20b2438c80e3143a0bcc08b89df023225b4084805119fa293c8cf861705161cec3a18071003e105453542af8a96044c08a8065143a04644b68a6101be01b42a283350d521ab4369831b092629e4388870f00a216d42c093111a01080608a806514c2152c164871901c6044c50e82f3022e277c08c896d01be042415786ad09260c6c53c80510a1633f41008a4f233e185a18dc6a90a8a0cd4089811501be152c0328a610d5a124c388806d0c2a354a157c11500ca2984164871901c6044c50e82f3022e277c06f806d0b82154c1a181090dc622b445b88b911760fc413e828b0506293c30b8a49233e124c28686ff10a219a424a88430d4d038e08a806514c2044c50e82f3022e277c08c896d01be01b42e081090a6e14bc202840b08020cdc36d8a790bc6177c2a58a3b01c61b8c45c83f1050e0a2c51782a78b46185a071c0df0a8a044c08a83350d521ab406dc4930c1e1c42032c0df00da1704089806513ce032407183e901b60c6c1538a890c2e126c157854b1bde1dd44598779017e037c03280c9022604644c189e701c60fa406d831b00da170415382af1bde152c3ba88b71c12) (ReplayFast.packedGroup 6 0xcd438887130d0a179205cc1150232044c42c8962812f044c08a80df00ce019401f80cd022e033c4eb828b093604644b1871b00da170408480970172088416280bb09aa134c5118a150bbe14c450f40bb917217040898109022a14ec3718073144502e608a81190226258c08480b90a7610142058a150bc6287a05cc113022a02ea04bc06701be019401f80cd0226045c08a80cf13ae0a2c08c89630e3601b408480b90442025c05dc4d509a6288c2f48a14812f037c08a811300ca00fc067810900ce1c6c066811912c6045c4eb828b0172088424d806d0b82025c51185e10d5e287a05cc2c503be0fc204bc06701be019401f80cd0226045c08a80cf13ae0a2c24d811912c61c6c03685c102120b2437183f1116e079c0ef8851143e088420285e3142901ae03380df00ca00fc0668113022e045406789d70516126c08c89630e3601b42e081090d6213fc17a806b1446135416486e3116e22e442883f1080a102c0ef8a15143e178c110406b807e0bd4032806701be03340898117022a033c4eb828b0232258c38d806d0b82042403584d3142a177c2f48a1f04420b14298406b80da037c032803f019a033c03982f509fe1ac437b80670226045c08a89d70516126c08c89630e3623341a18109067a0cd43fa853b11761dfc37f86690cda19ac5078a1b012e188405e809300d5025e0898117022a275c08c8963119a154c2a2848301260cb2039c1150232044c4b18405081628542ef8a1e80d709bc6fe80e0807f019408980df00da00fc6f3806b019604644bc8073008612fc669407380ca037c03580cb02260454036803f0ada379c34d849309fe04644bc84d700ce1b54145849b0e362b3c03980bb022604644bc810915b2102c29440738226046434b897880d7019406f8115119a04644b386d50346044c08a80df00da00fc2b68de70d36124c0328a110a0204644b3863f00ce1b54145849b0e361704084806b00e6298c04b832303be28d42f185e114b21e342a14097822a042436a811912ce044c508850100e6298c18080e3080a02e43808a5880e7079c20580e280d7037c036803f1bce019425984b1091a381201fc06701be019436a828b09361c6c03681190212045404b85010196259c05f8a6303ce102c01f8a3500d6038c26a84d30a8617a452c406b822a019406f8097019604644b386970da900fe08c811500ca037c04b80cb12ce1b54036806b09aa134c2a18a590baa00fc00e80ef145100fe06f8065012e032c08a811912ce02fc531840b03ce019c36a828b0936233406d80eb017a1dec3a18073007e30b2077c1150232259c00f88a314ad036e08c811512ce102c0f3819e80d7046408a806501be025c0658967017e298c20581e70a02019c36a828b09361c6c46681090a761da4310806b00e102fe08a806501be025c065850100ce1b5424d871b00da042407a80db1452051429d877f023204544b386d50516126c05f801f01dd051603280df012e032c08a80db145204644b3840901df169452b40db80da037c03280cb01ea046408a89670a02019c36a828b09361c6c2a2811302120cd407784050802296452d85df0a86051435486ab01b5051606581150232259c08486d50a0203d4077840514b2177c2a185e3147600740f185c101721b8c07688b30ef202f207ac11509aa134c2a185df14b103be00e81e301c701ac29d876900e102e608c811512ce1704084852f080a29642f185df1476150c1f888b90dc5025e03380df00ca1b54145849b00da0464089811512f2284426b8097152a007405c80e3080a102c5678ad90177178c11082d10082222a05cc113012e2a5408c897900ce019406f806d0a8a0cd405c8405081626ec5678ad90e2217442ef86ca81731b54089811912f2007408a8a1109ae0a2c24d871b0b821514084833d0a9a0cd421e88b9110214ec25b84fd0eea2b442a186f110b22b6430786d8812f019408981151422135c08c897900ce037c36a828b09361c6c03685c10212025c24984ff017202ec56640e381be019408981150926038c27f8a1109ae019c36a849b0e3601b42e08109067a153442888b70eea03d42a140e3867a153435486f121d902ee089811912f204242d280ba8173007c2048528812f019408981151422135c08c897900ce037c36a849b0e3601b42e08109012e02e405dc6af15b102e62a283350c6a16443928710812f037c25a806480cf019406f806d0b8204640898109022a045c03380cb09ae03344bc89e315b6025c2d385a3159a0b3456c84990e3a216443f8e0910a209f427f87d10b9d025e03280df00ce032c08980cd15b6045c4f1811912f201b408a8a95003a025c2b68de70d361ce424990ed1762327204bc0df00ca019c06681170226032c4f1811912f200740f18adb00da17042a98343022a1a9c2bd82cd012e01cc020804304422b3c2ec8db8812f044c08c8979059a045c4f1801d03c60a1c3b18b070ef221fc3198ad90b4203bc566406780ca037c03685c10232045405d809700ce038c36a896701720514205840914c6168452b4145823204544b38a29003a078c0a280708173046408a896714520074143811314221704075805114b6088c531885910fe306405c42238af6151408c8557022e168431a803b07f231cc100c47d0709051608c811512ce28a400e81e3050e))) (q (ReplayFast.packedGroup 6 0x1c2a4cbc4bb1066208c8e683bc930f18d42d6498582b64a3a4c1c21502b62b2a4bcc28f04d90c5618a871292db18b430247378e6e334242fc6e710be379a4b4c6e70ccd259e1238cd09133117c21282451131255e1e28f18925f06c43944925991e2e6c60f48bb8ab6480c45d492186ae30b246ec4c7007d22ee45284bb1175236e2dc931091a703ac06b48c18976360c29d48bd848a226a45dc45924360e1a45bc4392401123e19a854d067a0afc247489f878a3b9a44ec5190e21213e124884e91370874204488d81d6223439947bf81d61efc3994899905620cc8cb87d5029247dc9024893801a47ca446c76f0145222e8f6888f026108f60d7823c8ebb23943ae48818552081a3a2d24501fa1d14463487d8d42199243cc00d0e4521c682284390f7121a6350868a90cf16fc6b7486581d61be4482475d8eba4b8c0b6931302ae04f40f4830b1ad20d32016c02d0291214e08f91f510a5218e075923890bf1b1442dc3090e25214e122840923ee0522428c11d1859213e7f8824520b1212e28f83f6909309145f0405d837e0172423c00d1e0d21162ae81668ff70f0c3fd48438aca159c7eb482f98ea4ce2409c5650ace45c2404c3e522d11fee40191c714ea4ce236fc6df040d1fd61f28b4e8fdf094c1a647ed8f5a05223f5c6590d8d1f9608e811b21411f661f2895682cf059c26747d189761e9a3dfc78501ad1ee65c38459070a0e1c1c483db12491ede1228cd08f6706845bf479f897647123bdc3c30ef51e5e1f091ce8b93157c2e4479387c230a4450469b8d3642fa3c8c6cf0c991abe2b486ae8f1f1174452478d87c21d6a2e4c5c924c206a4366478b87c22e4a3bfc5650ad6159c86e475f8aca1d7a3bdc4bb138610e41b1477787220f8441183b88eeb208c94347558eaa1e823b1c5750ae640ea36ac0eb0da91d862b2856721191d7e2b391848e871c1436647399e0215dc7914731a16a15dc89647238792483a390c18b18651c0608f84bd0552216a37ec0330f5e00e237dc5651e3105960b28b1f11011b960e780ba8dc7488c02c46df81ae1e1c3e946db8fa6081236cd25906e91b5623080a28da70914364c15d0d631e7c09546af8ace15948af46ab82b20a3c0aa469f80aa464234ec24717391a6e2b790d48d331bdc151462f848618ba34bc26902ad1a0e15483ce89c311742704637877e18da340c38d06e9105625d84148cf7117425d92128cf307b41a6464f88ba0de231bc38906cd18c622e83768c5f073c0ac46298a224ab2312c4591821150e1c483db174d059e106817902aa055c0b385428c430e2422c81a28c3f0a5c25192648c3b036406a461785ae084a308c26102a5183e0ad812a8c171b4435a4603869a179618582128bbf0a3410945db84560d322ecd1b10849175e199834102e64c122e9c39f006917462ae8467196210c22e7c4611f25172628a81008b473dec1ef8f7486930fb431b83488b37045c08a80888a870dec2a1837b01ee1044309863c8743119c1d081a28a970c4c388454383de03da12cc25907e514ee25d83ba8a6f1e843e985358256056c92d918e8a670984107453184be083a297c59b0d2114b60f681d48a53046c430800f00051406150821089ff116c520446b874211ac1c244fd83de07521dac3c30769138600188331149137e10e9204888311a4220843089af31941ae44d5857a0842269c4e50aa1133e1d18384899b12ec8e844b7843a2d9225acd83077512ce1e1833e89630ac41a6449b801e046c8f68861067e213c3d1864d0b9204b224bc4b92401124e15484bd1a45123e264803e8913499425584a3070111960449269011d10f64198cd4882b4b7c2134409823e4cba05fc0bf0335101638e86ae87f7044437e43e9823e4b821e7c11b23c90e4e088873085df15f439140e38ae2038a036c2ef00d90e4608f800286c305b4642433f801e0cfa1a4c583192d074e47281d2868b15d449043378236340a196c03f0e410cae38d846480d707740354327800a2eea192c5bb249d0c8e2dc8628864315ec1a4431d8ae629a218dc5bd0c490c662dd8dc285eb16d43d942cd8a1e2dca157c30f180d0a9e2b58c028547073c62842798afa46ca111c5831bed0886271877480cf0c24033420d8afa22f20d4c31519c9068e2c58384833f2394646416789422de20a2c30911b9042627989a881eb15dc1b440ef89ee20ba071c1b1027d03860ab815902d605a461040df882601ea06dc58b0ac5033e267853d099902fe0608b5d0fde02b205dc58904d2056205cc263041d025e27486f080e7043c1418ae080db0b0c13c873a80d717f431840678d8201962898710807f044c08a80df00d6124c032803f00da01cc25a806680e70cf42a686a9079e1bc42b6869a80cf044c08a80df00d6124c0338065007e033408b80cf13ae126c08c89630e3601b42e0854502120cd404b831905de0bc45078a0b017e01cc51186e3116e2144202840b142a287c2e8816680e701b4033871b01be019401f80cd019e044c08b811513ae126c04b831900d6124c1778a0f05e2282c05f80bb0f7e0c7408c89630b821514084833500e6212c2fa80b9142a036c11085e10bce287c24b820c81b701140d440b98b82044c08a85df0172287a05fc113022a0cf42a684d509a613445118a151432175405f861d0bca195c37840bf8a8a) (q (ReplayFast.packedGroup 6 0x3bc491828f05222424470801d02bd03be13b807d023e0474126824f01360254334894511c20a7c4a6866d12a2146451d406d923204740b180df11b2029447e804f03821f0c3f387c100fa044403788cd023e24ac07c88e90102070c4a7871905920fd413b806d06990206170821080db047c48c8163014a23f408e80df11b2013c0e087c30fce24ac07c88e90f8e1f04088832f01de248c49581c3129e1c64164806d07ea247c13e808111c1070e27b80e681df24ac48c816301be236405288fd009e01f403781a702360474187825b12a23e0c7b78fa706460324077891a814b24640b180df11b204440378289023a24cc4a880a5038617dc2fd85ff129624ec208884a814b24cc4a88717125601f4466811f0f8a1f0c3e087df0fce0b14173830d01fe04141a680a504c614fc16088e107ea0ab41458283123625343be891e85cf084c03e42c580fa047c08e833104ee03fc049825511850a260b1806f00fa233408f811d05620adc930834d020a024c13b82550a3e248c49d824d00a61f843e381c082c70bfc17e8951126623f206fc1631232047406f81c283d301bc51e416380de058c48c41a780fa23342df82bd0d9a066c365821104260b9c146830f0699037e48c806f0f8221d406f807b1276106c035894a82c7069c51e894a81f3032416382aa80df01f408e833303ae0cec07c891900de23640fd81f303ee24240f4828911fa03fc5258933050e147c4a8862705fe369c0b142899232047408582fd02c7058c0e140ef81de23a20f4c06f11b207ec4a580f91232069e2fb85fb0bfa254449d84130a3a0fda0b1c94b0e3a243408d87c30f821ef40b188e905a20fd40d281a705020a2402385c10b8a247c4a68931129e19443fe4163921a046c07384f509ee253c0d982d3034d01be07c89190676075c08e8163121207c40fc890d129601bc47e804f05fa07043e48b0710da010402288e9254e24c20b1c33303d203fc1a081e9058a03e448c81d70236047447e804f05fa07043e285b102c50b1600e87bb11c107a60ad80f91232075c03e811b023a0a1c1628f830356243403788fd19d207a2162c0f91232013c03788fc850f097c0a841e985fa024c0f4828714ae2382037c0f912320ccc03e8cdd126604144a884f90a3e146c200893b128a01bc47441e98126044408e804f05fa070414387c90f8223843cc83f501fa09ec28389230152251207cc33300fa071c0e481ef03da07ac0f4894b121a1c7440b810511fa03e44a887130e220af449582f3058a084c13187b081f30ccc40b81e903da23640f5890903de252c38e810511fa24340e3807d0602064c49582c50f62024c07c8210872742ac85686f9214d03e6180839311c2075c07c47b191b22424088807d023604743d8891f046a269c7c180eb1fe91eee0088021095624b23d8c1d70236047c140929881f31ec42868301022201f408d8041034a1eec3de879515c203e413d80c9124608244954a5785960b4448f87b1810223a2143c07d0236047c08e801d050e0e4c0af82cb058a1ec448f892b0fb60824461c24d1245205e0f688d903d607a40e3853d121a0cec03e811b023a039c47480411dfe08d409b44018a7a0cec073406f8802075c08d811d00a60bfc2ff81c30f921f1c5838817118601bc1f587030082116c48681ab1f15293e08d811d038e07247c183e5214d292e1998104949303040574a45927614fc08e85211812146c4a88945148a3e941f08d4322192916334866b0ce225344918b6f1bf528fe03e82bd054216f408d811d147e03a466e89331812428c31589a7215a37d42c085832156116c3f24a3f823604743f78a3f1f051fbe03e82b7056223342c28c4f0fde2e9251fcc1b032d28f620d807a94770adc15e870e919f06ac0e388ce94730c2c0f7834c93c715944f146658ad20c920bfc17f06d512b62568664946b0f141dd417f86da05fc219480786d60da424e88068e6f047439b4a2f8306357a514c23f176d288e1c6815d17391ece08d87b28baf15fc2eb4405822210121c9c1e30725059e2c5816686c30d041b047d7801e1f5a510c5671b5d26f62b389bc80d70ffc035446b8afa11aa267c57d099d08062c38200940f0284503918e922b02dc48a467b87c219ea50ec1b10ae2260e09f89830275286e0e7858502a9285e0008a0a942700347824a1183920d32507c3c5076d036e2db856d01b528362b6927e8d8b1b9c3624a0b823e30b2503c215016e02324ffc9ff0ace15fc0b3856513ff15fc10684cf074605e428b85af0942120a4fec57f02f2055a440c7d51101254e2b3895293f349942a380e6800312ec0004849823e21224fbc183257927a60048e88930b0f7c1ba496d92da26124f3c6e72521278e31a85a893bf05e42d649dd8e7a3682016c45b005926168d1919706ea26140a349db8872308a4ebc23f0ccd0006000920106ae470a307c2150c1d27562c4927e805b1764212882b1066465c3ea9205042a07fc01645d988b617648f749cb8b7242922a5c1590d1a1a4428c854a938716bc0fc863c9383116c2124631901e480c3188355179d0fa625d83e8937f003400149bd8d42197a4ddc45d1a31248625d92011242470a4dac45b135f0f7c5c949ad87be0d42317c5850c5d26ae37c86b29353047408d90a4934f047408d9036934b12ec1de49a18a32) (ReplayFast.packedGroup 6 0x7440e4807d119a0844109828d03b507061098e1b042103e60e0807301f2046c08e81df03ba3fd20efc07301f2046c08e81c1214e01f40ef85e503a9077e03e81df00e603e408d811d03823e0c0dd8213149e098c5e490ab03c3206c4358bf483bf01cc07c811b023a07047c181bb00fa42b40ef821304220c2c1468eff03c2429c0ea83e5179207b40f5881b2446016c0308c011cf5078603e88cd0392076a0efc1c100e603e408d811d1fea077c2df807d119a07240e8821304220a34139834d0e0a0b8c15941df80e603e408d811d038207767c181bb214e07744d341c180fa01cc0e681c7119a0704052c34d04a602920e0c1c1046201f20eec0eb18390706108807c83174104368904482ef411c37c904282c701f4114825301e103e603e80f9046a01f20b0d26b00f9053612a8297015904e608d811d07250296115820a812f1be448e87f3120901ce036807300fa233408d811d0426025c61d80a50b7e066c0ce8211051a156416f834d03e607d40d680df027205343828161032e0c6c7c141618dee090c08d811d07b6186c0aa90ab04e626a477f8f83077a0f1c40d881911121d4433b832708b2292473d414d80fa084408d811d0d8e484431184e90cb616142c184c708623e0c3f284590f2504e606f807d0422047c0db83f7020e131c09c86c72422196c32c843106fe158a09cc7130d0a0abc700411f80fa046c08e81971f1e3e0c46482610e25037e08d80de814b01f404b8c3b042601cc466811b04220a34052819b05be0d340f981f5023e037e28885130c4e037a08fc0cf099631bc07785491552189c311837f07e50296067811b023a15842dc85bd0322029426587110a9213a427381b70272047c0cb81f7144a05540d989ca8273132c2a4807b0c7a03ba052c11b0a821444289850f0862326c052807b0c7a037a052c5130a22150408f819703ee28940aa80a4823f046c08e8f8f1f06310c46440ef8236132c38881b701bf065c4648f8e812f01f4109830d065e0bb4039807d0236047c08e884104260844187825b04ba3e0c4d38eff1fea03ac47788f511c624141638239012e1aa42df86c7055a066c90887e90b8217842f485f511fe23dc2fd83c10f35025e08d811d012e42b4356890280e701f410980df061a01ca06fc07d042208a41178323119a04741a681ab0336157c2df85bd027623540fc8169014a1c4426584e7036e0252052c11d0e821444289809480e701f41098323014a066c199807d023a0c3c12d807301be132c2a0851100f6065c0558fa123f2232206fc211046e4842039c53d0a9201cc05583f30b0615ac2b140ab8af218aa052c333065e0c8c03e811d0b7e16f40c8821311aa0c3c12d80ab0996152427381b7014902ae08e85410e821444052c63d012b06cc464911a80e704742a481b700f647e40cb88c91f4101be0b488ce80db01f404a806d01de025403e823500da03c403788cd00fa0adc1a6809500da08a4107807c80db0254036806f00fa23341858139069a08a414780731256062c09b407380de01b418588cd00fa025409c834d0526253438d8255015623f4114829111c2247c052811f05860bcc03980df0fce0aaa09cc22f01f3064c10840f1841601f2077c2b1045e082a06fc8fd021601b41858095014a01bc03e88cd069a09dc1148293051e247c4a680f9129e037c15e818b0272038c2ba86ee81bf23f449580c9038623a2055c30b01fd025603e811b023a03bc7c1809502ee02ac12f8261086a25147ac8f9308be3e2a04ac11b023a03bc7c180df00de01f446680951eb2097c17380ad05620d34076c297041d0256077811b00fa3db447e8ce3023a3e0c66f80df014a01b403788cd01da03c41a6827704a6248c04a88e1052e0a6c48f8909029a0b0c165892b031624320a6c11b023a1cec3da816081f3046c08f82cf0c860892078c0ef023601f47b6816311f903be06f806d037601bc03e88cd023603c40e780ef04a6097c130834d056224ac07c82e301321c344a8891b21c6400c60e80eb209103e603e806f01be233407880ef04a60d34036814d1212098412f81cf014a247c14080ff00fa0ac449582c10236047c47e810b05e6070457087e701f20ab447486a905d21c3448d8950838334e40758d1081df03c406f80a500da01bc03e88cd0236047c491817711fa0be417382b103160d34486827701de1f843ee87b5253a070448f82cb043d070613b811b023a0a540b0890882ef037c037807d119a05dc10581c103b708c41a641c1845601f20bbc07d01be01bc46682b124c205dc1a640f181be01b403788cd03aa17dc07888fd0382248c0af834d12264a8449989450a3e254449d82fb0ce20b1438187e3118d057e03e823102bd070606f806d00de07542de806d00fa03fc95082630a3e29120afce0f00f903c606f806f00fa233408d811d134e03ac0788ff502be09541a68163856224ac064808111d1057e03e811b023a35946b080df014a01b403788cd12460b9c15882bd03160d34486827701de1f6c1fa82cb05a60b4448f894f11d208b427b86f081bf01b403e82b70bc9029605288d903be24340c6806c814b01b40f4894b03c20634486406d923201b40ee81db129607a446c406d9232058c037807d119a046c08e80df11b2029447e804f03821f142d887df00da0ac415b834d04ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc03e8067017212bc21a8aa901020984055809702ee0f94482891d1286013c28b83f70826237a066c5bd0b0a313c311408780ce12fc077807d0236019c03980b9095e10d4554808104c2097c12d82530486116405588cd1b0e362c87290031f2a03ac051890511de1db43b7877105fe1e0c4068891114219d4869858b02aa021c15082b104120b64068834d11e223b416881d703ee0a1457088cb0f7a01040d2408780fa019c257811b00e602e421980ab042223d4066808711c503be040807d04b6094c46681c7069a03861588231042102e605c9049097240fa05cc4bf253d02ae040807d0156096c12f80fe815701f404080ab0a3602e40e681c701fe02cc03e88cd0a62084c14b84b081734ac404040ab820a03e412d825f0205025e87184bf208502565d0845d21a102060398067023604744d384bf215901ce039833901020514073807d0452083c1488088810301f4114816302d6063c09b407380fa2334039809505620adc1a6806f01021bcc378823701c5020603384af023a13bc040409580fa02541178210812b01cc04b8067095e047437786f1036213bc05c8081886604e2039c0e100e6054404a807d042601bc12d92b7035e020204ac067023a04e40a880e100e6150403384af00fa10d410985170a3203c4199830b0646025407791f90b7a02aa077c11d1192189c07740958a82066c2de863d0e8202520a8c0e100e601f411a807d056e2334158834d00de019c257811d041e04e4078c43508e211bc13940e180fa233411b8575012e0ac415b834d035604fa04bc07d046e0842039c07d119a01cc0d581af069a0adc04b830b046a03c204bc07d056e019c257811d0322084409a812f012e04e421a84330426158c24e825d0d1215f4243409784b60542039c07d00e60ac4040c22f01020baa039c07d119a02e403985b90ae2025c07081ef14720d3407cc2b70425038603e88cd03360adc1a681f9027502e603e88cd00de0d3415b81cd04b6066c2b080e080e7019c257807d119a047407c8139086a10cc0a2849d0aa201cc206841701ce0f4c2bb813b19ba02e40cb819303d6180a077d123097e4152039c14501ce019c08e80ef223e3c840d983c7083601ca0a2c067095e04746f8813881df047425f90531dde1b4407741398272446425f9050827312e425d905a81f3019c08e9127097e415a077c8eb126a011c48840df8822184c954407392162f4c473406d8b722342033c07d00e60ac4036884100ce037c15e807d046a4ab404740b9823a3e9c7d18f9f102a3b2a04ac11d0129025e2b885ec80cf037c03e8073057a0adc036811b023a025c4d38f83020a02e406780ef00ce429c0a2813901623fd407588f901f217fc27e88ee828b24144a187ff00aa14b448e40ef80fa01b403982bd01be02e406782b7020a025c08d811d1f0642b44d382b1054223342de8153028a07740ef81c9069a095407741df947e189a0eec11d023642ac7fa80eb120a07741218273052607d20eec07d041e23cc338866d11f6240414c84a116de1a9a0a9c07d119a046c08e858101623fd407580d70f0e22ac35b86f725ba18ac0f7834d04ae054c10740b980fa01cc06f8097057a0a840ee806c81632cb423b82630172021405841dd87b6046c08e8f83134e4ab406784cb086215241de83f3103e11d43c288d31fe9076e35b88a910dd054e14c868c812f037c03e8073056e041404b807d00e601b40338145029b073c2c2826102b1025e0398193012d047e12980ef829a083a04bc073012e16f42c287ef0c45025e06f807d00e60af415b82b100da2334077809724da162c12984cb02aa0d340db81f903ee047a077c0df00fa01cc15e82b7056201b4466825f015a0a1c14d80ee812f076c04b80df00fa01cc15e82b7056201b4466848704c214cc2c4868d02a60a64077c34d03f207dc07741db81be01f403982bd00da05a62a384ca812f037c03e8073057a0a8408d8c2b03be05a41ed83f70822104c20781a303b607a404b8f932002411c91280eb120a17ec47f41db823623ec4a48917128e235c2fd804f1f1d025e08d81e903b63d6404b900283b7046c230903d21a621947c4416980fa077c615811b1822077206fc07d00e60af415b82b100da233408d853d0a22144c28a850f02d2037c10781db19520a8c61581df04a60d340e381dd83ba07a44648c1b032e3e242e78f5883d33ffc87084612199076e039806d0a22144c28a850f02d2150403e82bd056e0ac415088cd134e07a40fd834d0392076a0fdc07300da1444289851502d201f44d380df041e090c150811b023a095412b82931fea42ac7c181f58f0203ac482866b120107a608d811d03d23e0c512819681bf01f40398209045601cc03685110a261454287816900fa0af415b82b1054223341a680df03ea07240e381db134d07d608d811d02a207a40fd81971f0507a608d811d0c4e232485340df8a2a07ac0fb81f901bd05a603e823500fa0adc15888cd023a083c0c78137051e0d340f581f703f2065c31388c902d23e820efc2611819077608d88fb1272252448b85ff00aa3e3a0edc11b023a3e0c853807d037607540f781ed03b63fd407c81dd128604e4131857b0d25077608d811d214e0f9c02890a111be215409c40f9920a03e447c41db81d6489448280f98bf223fa039c07301f2) (ReplayFast.packedGroup 6 0x96606e86ad19ed095e30183c106de03742a9854508fe1ab42a9836f0a8a0f0423f837710221cf48c881bb0c0600442ab865d0762096412b461b8b7a17c2301c3c106de186c08981170c02103c3018c6d001a1974641460381ba19043018caf001a19746c9461787820dbc2a985450226045c20f86168783178406e432b800a329a0b7c0dd0c8234f46ce8d571b6503ce381814681bb05bc659816f19da037425785450226153408b84c70cf202ba06ec16f012604640898117007e0a846a0871d1b1e02b413480af0486373467684590e3622bc6df84bb114a20ac41688890f06207406a80d701ba03cc3918dc7039e170c1ed83b70782010c33a832b12c11c8e1f289a48e37045c089816f0e3a363c057845919da35042a285571b760fcc1f0871b00c232044728d6b00160aaa38ec16f1a8215140898557022e050451b8dbb19da0fcc1f0871b00c2320405680af04861164301471b8232044c08a896b12fe032c4e24713897619aa386c2090b351c0e8cb82d28de315e492346ef96262cd402a8aa28d5b2fbc32e8ce1144633c234ecbef1af91a3e8fd82c68d13468c1594685801e04aa33cc45902de22bc3c98dba8cd71844214431b8b7e0cf41a38585039e0c6c93f819b0bba06e2215c2af17ad05be335816f0226045408b842a8cef15142a684ca8cdb16fc0c981cf1c4119ae0b781fd0686044c19e8335022e00fc15f843508ee19ac2df81fd06860cf42bf927f1ade15ac120859a8cd709b4056465d822a045c225808a8cb70f8445091b9076d189e2258b2c88af15fc644416f83fa189c0b784570bed194602d924b028d17de2bd85f68c93046408b81830065190e003815d1795115e1a1833d0b36115c2bb82408c7b0f7c3ce416f82de0dbc30d462782de0dbc30d81fd12a6123a30dc5530a8a044c08b861788fe02ba0b7c16f022a045c045859b086e08540898117015a02bc12184591715184e1cc92928c23000c419416f82de37a2304c243015905be304858b03fa045408b816f08ae022c2cd865d0bef49fc24744578aa6153422b8bb282df18242fb858b03fa154c1a18115067a045c2cd808b08aa1a9c1208577073205bc2d7460d855e1f4a247c545091d18260fe8a368c07046408b8033006a056c1c48b9c8bf7160434686090b51178608981170bc117e61e382288bef044c08b847d015d17a640e82ce8bcb16142da45e184c602b22efc375000620422dac5b525fd176e2db92fe8b870464089899b0b85173e1f08374885702bc215808a8b8f15142a6818f11b9019e03392ec8b8b019c3d344ff80ce13fa1c7c067071d16c603389be8ab7019c445453980ce224a296c0671175125e03384968a57019c49044fd80ce1f4227cc06710f113de03388b689df019c5fc44e180ce2232266c0670fe912c60338722895b019c3cb44a980ce1e32237c0670999105603384148837019c270440f80ce271a200c0671b550e4e0338c2c86ff019c69f434b80ce375a19dc06724010ca60338b4e863f019c520430180ce0d2a17fc067114d0bce033919c85d7019c4fa42e780ce32d2169c0670e550b460338726859f019c39742cb80ce1cca164c06710c10b1e03391ec858b019c52a42c380ce2e0a160c0670ab50ace033922a855f019c8f9400380ce000a156c0670eb50aae0338bfe853f019c347429380ce2fca145c0670f7d0a261c68280850b019c5bf42578232044c12b42838b0e158a140c06725d109de033920e84af2ab412b899500aa25ea12bc119022626c2127c4af054200fa126c44f08a61542114c067238505ae0b582290b8d08de2b485ae845f145c241422583d20564188834c843f35b401d41fb84c2185c29941f58a2610d20f9c5890c2107be2c4826103d107ae37786f5098213bc21941e982ae07ac0ac41df8b6e38820eec6ef11aa054c37941db8e26225c28c84348393128c254843083670e7c01b41af8ad61922080c30d016604020d4c1a722da12fc83b41a7897612e483f41a58a720ca418f852b0bf218320cbc57102750646185867882ef15dc09d4163835605ec09d4161861a25e20afc58b0eb9054e222843282a31b9c2db8de70d8e144c27284c6828b2fd437c81da823b095c115820e80531d344018029122a0d7208dc0c10831040e2b3844d086610c443e850f095a121a07fc089011a13c407340f988b61a72078c57d0ac5033612287ca80eb01d40c283ad007502ae6ef8426814b3ddc25f8fd281030744508407380e601f625d84bf22b901ce83a84b920d5019e039807d09aa0334040807d00e6019c25782bd013216fc05281a7033602ac0d6843324163852052c0cd014a02040af80730b7e019c257807d057a1b344668313069a0724055821301e220c438940ef857a49aa066c07d00e60af40b040ab823604744d384bb2145029603e8073057a177c26a408182be01f403982bd119a02040e681c70149021e1718e0e810301f403384af00e616fc15e86cd16ae06a404c811b034e066c199833b00de07c40f981ad0422084c0aa82610b0a162c0838c7b032e196c2198f6d09763e2a039c08100e6021c0ac807d00e6084c15b82b1041e020446681c70bb5021e2bf808080e701f408d806700e602e4257843515520204130825f04b6094c46680ef010e16f4066834d05622d840cd4087823601cc0438f6d2092)) (q (ReplayFast.packedGroup 6 0xfc00881951a3a335c2a2854d0eee075426342598022335c0ca8d1d0a8a155c1f9854d1a1a1ddc12c81d5098e064c2e141d583aa004466b81951a3a34940168d2b185e4c7422c8dc91a360d5427c8ca284b300440168d2b095e09620cac011005a34ac0ca84af1a1a096625d848d1a4106561dd881b10d609640ca857d24fd0966008802d0ace34aa0cac0111a66335c2a28557066a2ee469483f70e2206541f282591a5d06562a2854d0b0e158c1c38473098a00fc0ca85c284b3046408986f9187e2fd20eac01103aa34cc101822884af00441f083e51a3a160c6944203802212fc68641d5802200b4695856d19ae07541dc83e107ca34749378d2883ab00440ea8d0f0406346c007802d1a561b9c2b685b90aae153440c91e7236a4c5421b8667042a04b40ce83d10be5080e00881d51a1e335c30d8d2907ca0ee440e80111946002c16741d5802200b44978d2a805b00440168ca282df0f94175402d802200b466b40dd80160e4a03fc7a3059100b6016806d002201fc0cb8d1a80ff00b403680110cba348420a8d0c805b00b40088119022e00340028d1b18e601fc1f08d1c80db10dc5d9402d82de04845d9843701ba004408c811717de345c036800d000a346c6398be3089615dc03f8d131a4234740168d2f03aa199424741d58022344c2a281190aae0d1c19a8d2903aa0fe40df899880db00440b78bef1a2e2ecc2cd8437042a01b468d844b055e34843e9820507220a8441991bd007d01b60b78bb3086e166c10a8011096214e413b8d25110e0efc3c8806c832f0f1413b416f802205bc687800b0b360854441416f802234342cd8bb30c7e0d0c19e8d0f0016090410a85450a9a0684692816f02561e848e38c4b1a660af401f84af098e0edc22583c51a3505be0088119022e056c0198db11a2615fc098c565260d037608a8117011610dc008806118e6151408c8557022e037403f844b1a3a0fcc1f080111a42151408a854d1a1a131c25d8415007a29e206ec0110b3610dc0308c73042a046408b8d1b001a0f141af880501ba1f5c0ad803281bb00446878bef0722345a065c3c5194503260088d4519e20a2c68d404f8362065a01dc119022e0eac01a4023a32e0aca00dc3c305e500662c388da802f0af4109401181ba178406e8017057a00fc01184af0022013c1c485450226155c2a68117015e131c1018c6d18e21164457802f190e320c1e2865a802f044c08b80af08b200440278389002e194c64c40178226045c056801b003216f41218545066a1c3c00b80dd067a0d1c01d919103762fbc2c781b90e1a066a01dc0110f5a203c901802318ee32746ab8c8b115e321c1bc83e118e1008e02783890ca5006e0898117015a090c008804f0712006c3d5888f0262194c64e401b8226045c0568243002e0044027838902320524668815b007631c200cc011009e0e243298c90802f0044027838901ba19043298c7c802303743208011004634f400b8d9d176610dc20a4017809e037432088af0cba365c1c68d928023004402780dd0c820d0c08c8347022e006400b801b07822572011c0dd0046032c064815d17de34da065c011009e037432085450232155c1a38335022e22bc6a48db51a8a336c30d8d5507f207541f381bf13e6007c4cc40c9804603746a68113022e02bc0568459048605243d69203019212bc01f82bd09723572064c4291a99008e0b788af0046044c08b849a8047013c06e85450232044c08a854d022e0084011895912b6032c0648961178e257a0b7c04f01ba151408c8113022a153408b825902de0084011895912b6032c064896112be0af4264825717de35da12bc04f01ba0e3412b416f802203743208343068e05bc1e0cbef031105be12c80dd0a8a046408981150a9a05bc02780dd0226045c00f89e117de36140794259809e05741a380dd0c820d0c00881210312151408c8113022a153412c801f02df25944ba80c9019626240b7898e84b303742a28113022a153408b89d913c2032406589eb13da05be15e84ca809f0374320825917de013c26b816f1976365c2078d7700c20574013416f81ba09645f786410226045c056824302de32bc655832b82ba001c0334027804e1d24168416f89ae096403080050226045c06e80ad048602bc22c88af06562fbc32086030c023674165866b23f612bc1e0816e8c0305743004603822e044c06e80af08b222bc6be866b095e12f401f82bd1b1118063d281488657096426b80dd17de190408981171a7a329c1958d3700c20574056802704861d343f644d781ba2fbc12c86410226045c64f8ce719c200140ae849b815a0abc12187ec87830af401f4259809e096406e86410232044c08b83c11b2e321c05682430066056c03343c1822e044c06e80ad115e15142a684c70e1a00fa12cc259081e0f04636800b18f1103e65d800b1aed0f061d1865284b32fbc06e425797de19746b8404f8226045c30480dd0c82013c67380dd0c82180c0278bef1ac6001c12b8459081d095e02780dd0c82185c6ce865d1b262fbc6b18603000e0dbc2ab80110aa60ec41a3834303120f04218859b086e113410a84d71b5a1a9c1f3849b01ee36a431a8da2809f044c08b86010c06004430b836f01ba154c2ab8377173a20440ae873d2322095c12c804f0762197434e404f8232044c4d9804f15c5) (q (ReplayFast.packedGroup 6 0xa5415f45dd8786227a2edc3df05cd034e23b80d28b8f11d408945c387c20baa2d5c1c7022d16861df82288a1b12bc2e244f9a56a022a24cc61f0115101e1e282288807498c7da4113822610d2112c0c10aba089429844018abe08243f540b199ba02c216bc3c70801027604e82ca83870b740e1416585ae0c0c39f410f821e13742014021880e00840b243eb8a1a01542ff874480d701ac02a82fd09f10be61ff85fd00d620941f540fd85721b341878212817b0be428580fc803f007c13e84990179166e44a839b235101c66938b6300e1165e16a867e89f7043427192fd0441118e21084fb08c5102e285859680e3102c03845818cde1b822acc2d7060a045a2abc4b90451109e8e991fb1152081421386470d6908966b4825f0462089405645538c6a4b3a2a8c68923bd1536004800d1c51151698182c68a7315e42b289868a37448410e90ee89f325cc07e44d78a3602b424244d3877e0baa1f6c3ed0231040608081048993003c8d044c5878a44b2038c1e700e100462258010896b162c6088e010a220462172c0c101120b9407f44b199fe12a6075924c890715f41e0d2db08ea093c1a341e187ca07841de417582e205d408b43a98b761d0a1c0c40d074a0da21a6c51706d2103416c4347886218a421a4345874600da1a1c339052a03fa19ec49d08fd0cd625c832886370b9c86a431987c20992008c01108610bbe8f5814682ff084c107929705ae045a008c01102fd064600881908103004404042d98022201a126c011049908960088224836b00440da42bf802234ea156c01106890a9e0088cc484d700441d4425780220b62015c0110055093e00882ee8407004438f41c580221c520cac0110b55063600892d6825b00442ac41198022154208bc0110699045621c84b4822700442ae83870a22380421885d109a5034e2ae826902ae167434840c989720712036c263042501660bb92bf0ad603d41b585e30b5a03dc2bd84a70caa0a64353405788b630ba022d1b50589010e13180b4808312ec114403f8eaa0c9a01ec3e1077100960ad802480771a24327402d87be312a008c0110725004e92f80a2802300fc00880130016001401d8c788027004401f8cab000e00ec6364011807e15a41a1833d068e0cd432e8bef002232cc6608013063a17dc01f87f1086e15a401685530686333c3538899054e32ba009c03f0cba004401683990082004a008c64917de00fc32e8043000a322c640802d0022154c2a28343066a09bc2418c9908be092401e4043807e2fbc32e85690bed00f608c8115149a00f44d14013866a0d0c19e8347198200b400885530a8a120465d845d024200b400883430232044c19a8117130227940098c6d057e2394659826b195e09145624041832a327a01fc54d0aae0f440228cf1005a01146a280eb0082067401f80c909aa085465b825705a2479c5f7812d1ae101060228041196d00fe0698043031e00fa021c0451b6e351401680d319e204640758113008625f465b8115142a00f41c88823095e0edc029818d155d010e01680450192034c6788d4501d616fc65b83c71bb206c46b8800b05a6488c036804300ae01640dd83db07ca0f846ee8dd3127e160c2ee927e80db00b4165878500d9034e0228cb7008201140168cf101d63512022c045001e003400484c9195631b40698cb2832b03ac65340d3805a239465782450b36034610a8408808f11741554045808e0114653404180820f02036c0eb01a2093c0694047832a01161e2806d04ed010608c8113022a011450a804112f9011608c8113022a011c0228962832b065401680c9055a327c001828b05a60abc4118805095e12ec8cb87d3007e32fc15e8cb3243e333c18c85db04050c6601685890b0232bc3db8cc6855b03240ca802d06860cf41a38335193e4a1414582af095e12ec3e9803f197e0af46598941091a332a0cac0c90542065464f831b005a03ac2df803f05a6465c2a2854d098e12bc19e8347195e1d6466382ad0376066c1b981b8855b00b467f84a9055a333c65d83db08e60c642c0870507021684345431b805a00fc16991970006201441185450a9a131c657831b037633fc4aa8cce86370c8c1014195854200fc0018805104615142a684c7095e065464f834b198e1794101d27919850656150803f0006208c25783bd193e0f6c1f2831b198d03260ca8203019212c4262802d19a612fc264828b193d132600782be898b329c258c0c904060f140068343067a0d1c19a84b1098a35746a780cb8972032a262c4c5005a132424d8e04899300b425d828a898b11bc67b44b18a8a15342658433086e123a24dc4bf0515123e0068276881f117433540c98406065465b82571a8a379425f80c887f3117c33543c18232044c08a8aa71412010c4bb42578016095a15fcbef1955095e5f78d7084070a8433b803e83ab00341c940d381d6034c16741958a8a0cf42a68335057e132c01f40cb8bd20eea016c195077e00440168d2b019615cc1b681d50022032c0168d2b0892171a0eac0110196335c0168d2b0ae606541df8ca3078e34944f385b91a6617cc0ea84370892195c69082571041075600881d5019700440ca80cb1a3507560168d2b0ae606541df836c832b004466b81951a3a07540088d3304060a7a0eac011005a34ac0ea8d1704b308e426a41d584b2) (ReplayFast.packedGroup 6 0x26f4085809b005646dc2b1857f06e60c142c980f1021e007c2e0863f0d521ccc28786c10ece0ff423f8487083e024c13e82f7034a044426e8053014e079421d883f10761da42fa8a0513a22e3400e8a0083cb125424889fa82232fec6228bc3139e00845c44053821a18fc26e82f903ca044443f883d087612445bb805313710be65828bfd13a22e3462c82fd00a2124438b840a85ef024c2e084e3044222b445988b50f2a20e42fa82f7140a06f421d8527092226dc5ba8cf315cd06f66138af9178206f44e642f7860e06b408b427d8126336431f81d703ce06944b88a8d00a6291a0f3c6dd09b614945408a77148601ac50c41d7915a22d43ca85f5140a29ec5288a1f12de06f602880bc80e301c42a086e70b6e15b42f589bd02160dcc960885e80e31b9c2db856d0bd626f4085865f0ac6164c0f340538bfa014c0388fa1047e05747c741a597ee2efc5c289c9004230f20c6c6cb0a261b1a088c3ff0c65043e2b6859524fd042e1b984e681371034276818d0d89007e2b686e70cbe1a944de85b70bd607e42f682df0532170431f86a90136158c07883730afe164c18284e702221b1c362802b0ece1ccc28783fd082e121c049810b014e0c1c08b81d7003e069459e8b4b16562c7451889f10e2e124413e8b350a12043a0d2c4db0b2e28b200fc8b3116a1de42fa8633165227bc4c8801f163504462e086a90eca050c28c8119090e0ff420b80930ece042e0858525022221dc0de86dd166a142c55141118222142c4c688591665044655088271525042e0858a2b164a26345998b2f166a138c2488404821704440858b47162601ac551411195362c440358b3a8217042c26d8743115a12443ca8a97161e33cc4c5409b8ada1b9c32f85b70136164c2b1409b8dce07e42db856d0cbe0a644de8c930a720c142f585ed0b8218fc35483eb07a20ff420b809b0286042c0888b31153a2c9c59c8b430a161cea088c1110a06141c54c411182221d2459a8b4716562c4c377837105f1044658c8a9b16222cbc39f8b3a8217042c088897481370f441fe85390ada0fac37381f90b6e197c14c89bd19260c142f585ed0b8218fc35486c700561d9c17b81a505f6026c37f871909f619c45138b170e8a2c6227dc4fb167d06965988b45164e2ce45a18b41034a142439dc4910e850f4629c856d063a1b9c2db85eb137a139c1e846ff969619c458e44e78b6e139a1f5c6e70b6e15b42f5876508621cea182c2091c420c0c136402b860a00aa0f3c31d07a100860f3802081371bfc59c8b191536026c1f546ff89f61bfc45f88c5037a1e6426d8b43163a2a8c3778b35013602f227dcb4516962cdc5a48a3309161c641ff84fa87d72cfc54d8b1107d62cba3a4c48b0e851d1624884fa89b7136c36e47438e32136c3fb81bd0db9139e29e84e710bd1cfe04d806a82870c4c015402184f6050c010473b8d8a139c93a473389ce143c08c45ed8b6e15b437385ed0cbe1634392472f9ede3e5c50b8f988c2b35ec16040698756359c4fb818300d105a62878169090d1266131806d0b0e18542b142db89760d2a119c499086108b61168233022d024611c8211089a123404884eb05b512c60df84b08d731ae4644472b871a0f7c2ef417b82f604da393c00d1dbd1c7e1e289288e3b16e402785a517211c6e1e282ea8e2b162c0aa470f8aee214a253c57d073215a42d484a70c2518161f39301037e1ea462d86048a0b030401a404d8ea246d4026835f01b23752193c1a1078e0c9a1f5c2fd07d500760ec801d24850bee2818505166d0bde58682fb05ee2c522eac4f30baa1bca2d7c25f25e112062a0854f09010c868dd83b683f315b44b441898d42157c2b083210b5e07e40c446c58b6e1b122acc55904251c3622484328aa715e42a943098d221a34184889c8ab307a40ac8d690ab11b8e2b48010888710d4219846d08860462370c577046a095e12b820e8d7f15cc00846b585820f9c6de422f870a08bc1c146038ad2180a356c57308920daa1f7c0c1015908965ae80c103de089426b8d1506d50fb61f783ec869b376c1a683828b370efc1ed859a8d4f0f8419a46458472083a1bcc45b195a0de4607864519991a762ba823f089a1234333808f05d221022aac45b071d05ae605854c80df05ac11a869d0422083c232806f0aa91536007854c8d3b08d4298467f897e17122e1c3c30b850d5e1ab833a8cf305f409d4677878e30ba0b5c25302d519d61f084d306d919be407865da38e09d230bc1790c2d196e03086e305a5195e0748459016907be08e85330b1209840f782130ab2056232ac58708e6194e21a8431070e380428884e51962046230ac587070e1a4c28e83090c2a1afa276c511081a04621c0c569099e359c44a820d093a13b428b8381023119261cc857d08e60e12323c76f23a6281a12bc303027e04f414782568c8315dc3ae46298af621a230fc6110849185e2bf815507561d3c01b84171279182e1e2882e8c130b1c454860a8c0733bc68583990699070e2b986670422070c047460187ca0f141dc4209841238822ffc4bf0451097612e82b7041507c611e813d027e07c408b45e58b16055a03bc1f700ed13d63b384f50bca04fa2fbc4f50115179617080e68bc709a405d92a1016917860608435149214540804241818210cc218808d011611c417084eb0482)))) (q (q (ReplayFast.packedGroup 6 0x8742d941898af61a845018189046e0cc4147829502221a340f38a210d721c422efc3990401097611a825d03e10bbe1f381bf05dd042e03f810a84f3060c13c8c1b0689034e2c48b2d04d2034c21a86930ac6144c35e92ac83db29240608b5d061a07b2217cc7f086210d427283ad085e046428ac5151491173610e828888d3112c120422b8896359a081c21d109101d623484710456030403a4091812208e40814257846a095a2e1c1b1130517061cc8dec8b67001c3694291841e08441818273051e0a4401c45a9841a06940b386190ab109b62e3847502be2d74524830d121e09b22a9c3db0aa60f7c821455383ae154c34a86728b4b0034776456d87c23db21e4c3c9207a15b48208763094b170c7b6449f82320fb41cf921888170f9417342d58aba0b521e4c56d20823bb43b183c9001a102a224cb9b0cd5110e1ef871a887f38d41e28ea2872f4b4c3d64395a3d605221bec3e11efd02be08080ae86d312e41cc83690c260efc21b83bb24ba249a1b3c45907b60992087c1b1021d0d9623e80b4832b15cc2248dc9032a0d92102c2a904090a5e2258b8f06ce0e6c1cb844b08da11d41b3839506f60df42218297023110be252849f08610e5e21f839706cd0426084842f0de500be225802e852f13ac14b402f8736165c1b38735005d165e1ca8d4706ce15742068d1e805738640158dd08b2b18740474593a0223eac075905e8b1b0e64356458187320c722acc57d1add15062be87248a6713046f845278aca15f431d8ca48a4b0c7c61a85508a430efc2ab45198aee0042285c1b1251114262b7801088e304640e284710869024606080908a0f4a1c8dc8d0686e3208c1b8427d8b1610c413e843487ab16241ea847304fa10c2281c45d0f2513ee1cd831c89eb00340048e2489db0aa436f4297811e0a5c04544e7801a002471144e3886e191a244c00f108d0b7616e800b000a39fa16ecf03000e38ba14bc29709110a9e2fb84f8845b057434241cb8ace0a9c0e5825304b6045c116821105ba199a26ec6e90cc110062af840104250ae62af82b90426084418784018802484226dc45b11410ffe1da8a0f075d0b7e15882de86d706e40cd434d8b9a28ec10942df85be066a0bdc1ab02f506161a68184851715741b5825b07fe055418a855f05620a2a1ffc36b04a6096c1ff84b50421134679c84bf1de512d60e384ab8562045a254c4611b950ffe1b5825304b608c42d5406f80de157497182350e4249aa1d7c3ff0a5215941d743418df615942b483411e6512561f085de890f0874157855d0a6d0ebe2b48f32868310ec1ff41c983920ebc01c41ed84da0d0437e41eb84d22d72019c039006607b43d74087810e07aa0e1c23903850e1e55486c3070d0d461f083508903112c33a447f837e12a43db446388e6044a1ffc56b0aca3c221fac3ff07e910ee00788508817157417943ff8d5e0f143bf800f0aba0ffc409828104ee000c1c4843710460e0c1ed83b7095e10cc3af84bb0ec10ffe35783c507fd101607483ee87ff210c3bf86af001e0f841bf827700060ff4411875f08420eda1fec37f245a09da1fac5650ace3d421f8c25f06d50fae00783d1859e000c40e8371900a49e21b5c55d25e10d361478295041d00fe1e481a1007e2d4218ac17502a903b614880ec8517066c0968210823b0adc08e811683d33ff481f828b1f1505fe0f4817f1ad2083a0f2c58b03c90a36707820f04a6045a12ac2130d960844171828d022d08ae0708117045609541074185830a045a183c39708ce0e12182c007001638b217ec0071c4d018e15480628047008c3db42fb8976133217cc3bf1181026e25c809a85ef15dc042823b09560daa176c9c30b5108ce119808e80cb1a843148691061e019216ac16b05e50afe23e88551492030428f8100855b06fc3ec42998a6609842ac4289800e1b2213fc269016909f62728cb10969095e12b821084f7001c09542218aee13d2035c48b00d5079e2af85fa82a3054400e405383ce014a0fcc009051107de002865a812b024c04a41e78126213a087c10f251101e62a0807883cb0e6c1a641c388aa070a0f1c23f0559075e2bc89e2837b159c43e41a58afe31520bbc5210629050e35085670cbe0b8c43e41118d221464346410f82ee24dc07a8c9b0b4a16ca086c71d01e9042e0d08b9e81970f1c06540bd86220c2c05640a78a2e1464315409b8d1e10a203dc3df1fa901c6038803480f3153c240826708fd01c608c84a300f601e40fb82be80d7134423140539fce091c7f8405184fe0fd2010c1c508690076373856d0cbe00742db856d0b1a158a00fc72f1f3900760fc85ed0ada1b9c32f82990b6e170431f86a90bd626f4352810b0136043c00f856301e20dcc2bf8593060a007436586c7031a1d940a18897023246dc17683fd00e221ec243841f01261d9c010805309ba029c0d2806b087620d441d87950bea28145828bcd017a01444e8406b8a4e12445748bfd00d62dda053c4dd021a029c16a822104f61604456852709221e544cf8ac119e62da2053c71905aa088445a88b90bea0fc450281d903c62672029c111044222b445a87950bea28140de402183ae079c5368971151a291c0108a528057146442d401d86e61b9c4de85b700e20074362851910bd0076038856d0dce197c0fc82990bda0b7c2db85eb0d4a) (ReplayFast.packedGroup 6 0x6262fe85a120ee0e041cc8188894f01441e4847b094e1b8c83b82c1238e17f42c090808bc70c2410945a1a1020b048e385818c36420c1ef89931ded129e1c08649094d11ee2b48011207d09ee0ae827a820b01b413182b707de2d7423d81048a5f1844493449993263bca100c26308fa080429784988aa3380c3ba43c98792076429483c9879240ea2a2c43708720074822450da0820f0c081c10310e113fe21c80452341137e8358529207d108e231927e832f0b048e38196870b021c90442378ace274c226848d0d7626f2115c86b12d9042e2b980f9867610dc2d0836c80a303e482c80510216399c1c08d67209e10dc11584ff20a108ae07c8051021608ac733410b81f2179481b40f980a2143407c904721361b8c84384b9021639dc6b3812b886e0cea085c10b0262423a085c10b1df903e62868051070a189409580f905921f5411b8539084639d426f8e6888470b243ea823709720b1c8fd82b3232e057491b84230c06417a11bd06709be426207cc58101f2026c22d82370a7239b211bc31d07120cac2a8824720bd03e683f80f9046e39e207cd06702ba03e41c4831c889f155c65c8496825718941c2850d00a2180c095844f09720b1c8fd8539084639b229cc5e31acd108e22d861519f2108a227d07f0ad21492095c15d000e113c164832b0f4604ac10a8243058e47ec25c820b0542151433892fa889f180c319429da526075c29c844f053918ce83f82b32346136c7c0462580a2180c37190770582471c15991a30ad217de13a8f76894f156c73743858a1a01442fb904909723db41a88229207a0efc6f9436787320e0c1b38384818f371406384a7053918764dd903c8c3311645c745fd8ade4c1a2fdc56f261917de81f8051089637b4965861307120efc81e931d1ed917d610e86428ab70b243d1815d000e0cac987812a830f14e40c381d68a1b092c028442f8ade49da125c56924fd0146028842f20764134286824a8aa72d44779450da0ea41cc16282c9058e479c39e91fb0ab639ac286855320d1156e0ae8007065604ac91b8243042a083c82e424b885e41cc8268051207641ac125855b20d117b60058ef28ab741ac15991a30ab612bc21a845911423dca2adc29f1ee5092e83a83c11fd2092c2f684af086a1164233846d0656156c735906f1be2127a2f6c3c11fd2092c1958e6b041a0f6c19445eba13612e416091c7146a3bf22f1c437092d176625c848f0582471c51a8ef48aa7116c97d450d899e140622c92fa894b030495d8504891f116c04d4197a07a04c40cb442f8a520f221fac3c300790f260ea8eec86b31c6c77b434985420d060ce819a832f41041e18196867f31043d44151a4fe0f040a882708643090c54541df878a08a4939833e82a30af42df83c102a207040ef830b0bce066a0e2c2150a01054615e927f0b7e0f042e881c103a203f41a481c480a301440a88241a076076606e8ef282a30904294872520820b1c16291fb236a219c82284392342002418f89c11cca1164267903c80a301440ec905920e6421c392886705e2093c83e8151211e0af4043850d01310766028824303b240ec82687250b7e35bc83882c705662a2c8e9919702b6057462491911cd641740dd82b9057a046c0cd41d983b240dc144d051001e1c941e8905283b301441fa872503b241dc84083c30582471c01e8f7683b301441fa81d9001e1c94433828905920b1416087d5236a471c1e48358851349fc1218087057a135415c8099042a12bc2e2800f20f23de41a083e1078a0a2435883211ce2056c22c842e87eb0fd42478271049e1c942f19080891f178c3929081049e0ae21fad03f0a82093c178c271057349fc15e82b90381014602890470a5241ca120c529208d054683290870e4a423c1e1904709660b2416284370faa46d43a38e7710ce425c25b82411fe101460288151209a413c392905307860b048e3803d1edd05461788151002e14a482e8379848e1024545812510a1054681d903d08b6054482083c3185e3db20a8c45b002e40e41238151208a276c1bc8abb071220ac444855282a3107c00e8151086e0a842ec42f185e240ec00b905d048e0b242df87d51ade312483842f183b2005c3928867001e0b2416282c10faa46d48e3835905e20f26123800f24fe312493c83f486b3418493c906285e3421410e82470811076681e8725094a41020cbc03d1ed9040e1e4927e80a3219c0288103208e41cc84b8439001e065c77e410390ce076443380510e4a14a4081421ba0ae10e40cb8eee842f0f1424741d9a0e240ec82682c723a6137c00b905c82070b148da82c723f6410482283c3087246bc1ac405190ce01448239087049e425c00b906500a6226a028c86700a241c481d904d20d6093c7f48017058e092c82e91d3189101462a08051001e178c8299081211a093c00b8fef0206418a028c6a91a6a34e481b903f208a093c00b82c705663f9481c91d3232e47bc125918f19fe48bc10d821705e2076402845e38ff60b0228fc247151502ce06082e501120234957819a815b02b448980b286cb215423e83650a3e178a2a5c5890a95149622d85248bcb001c1c945b382f20e8c29c43318e2a17940dd82430602156c170c3db0c49033621b869501990a56370926a851f15cc060845506da2ac404682e1254d08de1d5831c83cf)) (q (ReplayFast.packedGroup 6 0x116c7bd82e11df50d9e15e82c10566203c8cb8d0708b6084c1218cd11eed0bf683d82b3232e005c1218cd11ee9062e81b9047207e40f4821818b08b6341c406881123a647ec447873d05fa40e4123888523dd0bf600b824319a23db214cc5790afa15ec081d07d20f6417c12393291ee9014600c855d002200642bc80510afa0a640c4906f0af2040a14cc55d05320044834429983be3bd2028c5790afa0142125c5390ab639b20c5d049208e40fc81e89ad208506261ef82c10652203c8d341598d121a02081c1df1df5034e21883b30865014681e904306023db200cc103003215a4928824b09fe014400c860301a6185c0ac850d03160d9c2c082fd03110566824903f02b23f920c5c5212111056630e904281a7006402886170206092c13486e50532034c24786170315034e02881030dca034c12581588533092c02881030dca0a640f980d30032185c734837d0742304c833800701b5056623d84991cc9040e0ac824b0032014430b84c909fe1404222907d2136421c73b84b9000e040a222c61b0c2e062c286853507c2111229acf811ef626b47bb450d9cda41ec0d48f75000e0d2a240c5e51ced0dae2de81cf0bae2e94355826f065e0c0c1b5447b8172410c1a58f6c82b3006412586030ad20564833906520be3dc41a8848120c1056600c80510c2e092c27f850102b216bc286909b1cee3fc4843800708f5143615991a30a6a0f8428688a08a6b179471f452f87be14346834159a0fa41fc0d48e6d20ee3dd400383f91fd6097c5d2815920f606ec0f0450d997a116c7f64501a092411c81e8f6d06a240fa27fc6e300310cde230837e85fb002c17e418b85820cdc0c544df8b7e33d20c5ce75043a389c005818a8993180c00c4499800a3bb2125c24b0031123e350854a8137117404d44458ae6115418e836d07120efc3ce4425889610c491d83b388b212bc69643a1853241821bec2992071090622d866a832f37041604019803209020c4cf7b212a054e1f080db89720ef200cc5290031015e1ed82a2803300640a98057083e01440c4904901723db41f08319077a11740b581971fc90066294815300ae107c81e80db017200642e290408033412400c90450b4a14ba06dc1530a1a054c2a287b9078a3bb202bc15301b6015c294907308b63dcc77982e180160dfa081c37d0779015e06d81532076411c02b848f2091015e08190410786015c7b641cb856a0c52081c54508b6109441591a309b63db206dc10301b614a483440db82a60144294907301b60e8483a417f877a0b8433540db82fe417406d906d26160b1440e91e703963dcc1f2849884ab08741d940db82fe417406d9071043a17b40c5417f8b7e16bc0bf82bd1fd2084412d82151de6002c5e583f902b612bc38a81c704a90ece00383370a6d0e8619a82c107b6480c2808c1082cf0f9419a40df82f206940b383a3041a159c06f85ac85e70f141794365866a0b8497d433189720d2a081c1532076040c81e41fb801a13fa081c41f026241041e18103017217120a9c15309bd07ce1348364832f05e434b41538482054c0288529032d05ce13081fb029a084c2f182b70d46045c25a817303e50c061f086b504a32dac194422385562dac1de421b84c2005a069c47701a5065e1ea819683b316dc15e84d5002e4a2c6b481d902aa04b6096819a83b3071c33686eb022d072e837825102b6154a0c5c2c5058e479c8e9853482a7054c29481d8810f16fc04384d50412005a0a9c0512076411c81f821b2092054c0c5903d0582203c0e59043039e15b40d286811cc9072e1ef83010d0206ec0d28e64831740ec10d904900a204c40c590410786072c5d281cf0b7a0e1c151862307b618b41d941cb82ce05ac82083c30316411c82182c5058e46d4454835f24e626aa0a9d049207e065c2b38563208e01442418fe5026241040a99043058a0cc416091b502f2471c0b5927882a709f423683a10ace088c08c844502a613a40e586670b5240e410a816b05ab0924215421ba07606260288867032e1c9493f903b20820f0c42282d480a3062410d80510bbe13222fbc4b90257155c1df812b126d177e24b905a86d315a41b444c983120144371905080a3062410d8051099240dc826905b001e177c29790568bbf416c25c800f0ace494482a834b1edd14be21c852e8993062481b904d20a204c41f5905281071324041864c85130a7c257923a8437062481b85df001e0a24433821a8bbf092c82645d58ae6493a2e6c00b055d16061ef83348a4341fc7f984a721290f26257829e86cf17947374199837e2fc20c4c189079215a40288199049616042ea844f06cd125e24b84370a424b2a1dec5e907790d9e1b385690c290d9e2ef83810bee184412283672132173473c461186ce419a2eac24b140620dc22a81430baa26f22d0c2af0db516060c483c90496107c82480b906ce40f414f8f6c833306241e4856900a2158c12585810b42186c30881990ad2156c30a85391cda39544dd8e728c2b0b048e382b3234641fc13a8f8083330664036461187020d9c2ad8e788bef0d9c7f945a1883e412405c904506ce40f42fe861b2082410c30489bb054201b47f2458183860f22253c3df007511ee25c840e83130f242b4805108f6129c37190610312421415982c70582468c8e991c7096e3fb42ef85f720ed) (q (ReplayFast.packedGroup 6 0xa36945828c836f15fc0db41318af604c206fc57f01bd0bf62be82fc840315f410042dd8a9a0b72260c5890d2d12c60908332809b00340264029801200a2112c25f04490f56004872a870f160c5d2838705450e6615488b118950b661cc85690c7233bc23682d881071b44041436b8afa073c5d283d5070e163c1b544ad878a3caa208c4bf07790f5e25f834a832b162c0ca41b78b66037a0caccef1a1611b40db83d707ee10440ca80c6890712ec1de447f8ade108a239ce8308e30014783446385b601421f6c3ed225d110625d80f8884711bc65c8414880312ec02843ff848a04921f6c32522610d06943863d0a0e206c1c48459232e0d021e4c4c51e510eb60018823078a28d493982768753116c22e9020872b10e420a438588b20e241a04345a03211dc8a9434198fe47c45ae433380420142187c68909b50bc633787ac85df12ec15cc3df06510a0e1ef89a484470f941dc40218726002c007802109d21b8c76741c987be088a010c4e903920a240108283072507261c98021039213a2141c00f05b90726007800702821b8c74f85410afa120c72e85bf030a156474b88bd1d4d061621182b8819b4c0417787ad08b2471c21a84af1791008627480210506002c00781fd019a0f840c281c901d609145be8459079210d20e4c6e31dc50336371800b001e14cc178830f019a0834267809107b611cc8b1847f2041033637181c92032454c3e680eb048a01d411b857b0ed6453c8a880a30e0a087422c868b019a10c2187c6e309063cba178c6e30a6614d410684cf0122145c1fb8413068a056c28f4283941600820e4c6e32032454c25b823722a1070640d8bc880eb0f9423f402189d2008403a81c1001e002c1448f22838313a40808020830b14cc2df80c1088213e4238844d075a141463f805f0bc2056c328845903760e5405982430ff202fa080c3e1044501d601084e90282337400b853301c2039c080800f001607041f08243028201d40c28ee31e6a03ac0df8cc88383005c15e84d50896004413584311562157420082f10e0a32820c2c4d50472038415e80750af20dcc1d482f081fb1164524402189d20084007800b039203f40178f2281fb16fc0a08cdd057a005c0c280f103820cbc199830b061e03f40cd86c7098206e42f3809100223cd477184b11e6d07260a08f250b7e005c79786bf089609ac0088533086213e41c2855d0182328438282b88207112c081418588c60a0a080c4d5002e0af42df82d3232e12b207bd19b08ea030407884c302010246048926e81e311d452440918ba2044c236849e804313a4371802080571004108402189d205042df80210906150410684cf0afa156407883db08ce11cc23682b90a660fb401584af0bd20ffc5e4912e804313a401091290122164c16983d1244644dc1b98c4d00ba44e2048c5330182110423884f9075a3c9421b8c7f0a0a0f141af815b00be20043eb8753042a4a3402440218b7e050466e84d5057a005c04880e100ea0d04908830f0382061433e8687039203dc1d680208683005c26a8215057a16fc0a087250af60704185834089630f9425840758a66030442e8075149113a61c9800b09d23b4c2748393000e002c2a58e228ac3001c0058e228aa7002c0078ece8a9713a41c9800b001e3b3c17cc74f05f2359a2a2c6890b9d1496005800f1e6113a62748393000e002c7198393001613a40078f3107023cec1f084d389a61d3a274c4e909760a7a274c39309d2149429bcdf305f2184a292c0070016003c2908e2e89d314941c985bb0be214d21d4c7050b760ea436384e90de914d6005800f1e5d149629283928a5f002c79f45258016003c17d8f350c063cfa290c3a30afa2e62286c5870a59140633782c089ff16ec2f844c98af63632256c243042a46440dd834087cf12ec256422b87ce06fc11542f9886e0be224cc3c708dd123e3009257260112068e0860086830d04441447b8006208c51a444587b64862092c409024a2a2a202c3e7037e319c36c8243080910b67c3800d1d91105e860800d1e110ece862800d1e190e860028f0c86fb03a45248e8286eb10dc210859480730e2401c4367848e10aa155c277085a0aaa1acc4170a0903de01b8c1b01ed0bf62bd857922f10b868bb8437003a45ba14cc55b1c91092e99382c48407001c0ae87032601078600583bc831706fc0f041038b2e080a028c0190afe15ec2bc857d00a2040c82c9055209e15548284103803215842bf857b0af215f4028818b0206092c14c909b210e17ac839853909010a6614c857905f9092e00c857b00a215842bf85790afa062c081824b2136421c2f590730a72156c73b424b8ac215fc2bd85790afa062c125835905c20d9c84a90830ab614e473943678af215842bf857b0afa062c125835905c215548448f7707be15740df8bf518b621cc405865c86b3092c2bc857d06b242542ec908286b30f7c2aa835885c341d483589ad20dd092e2be857b20fa41fc83b85d9049641a2081c57d0af215ec2ae82e102060d9c160852920e619bc7bf43678af615e42be82e102060bf617e908308b60d9c837855d0a490d9e007837f1ef50bf61ef82c10566203c8cb852f1a0e0dd422d838920c2091c91b832b02b631fc73742e18af215ec1709093002e090c7bf8efd00161cda170c5790afa0bf42bc83672106) (ReplayFast.packedGroup 6 0x2ee4040834d0c4618ac60d837b0b3200da018c39305ba133c1c9802305ba038466e80f1006211b407b83f7041903de32a8549073e132c1488433010a174c209820c8063008c2c5827d25e2119c236825b04a603dc1fb8119174e37c422384eb0116023c01882310b56055207bc58b25e2096c2a4839f19522e9c2198413006a00dc0428e0f02e90386011839305ba1954070853302ae03dc2be815082db03ac25f875882af162c13e92f12516119c2368253062a05d408c81910365040e20c816c80471954011402fa18600247424023805e008c26d81030a66112c91d8431046613e4233884106724992011c15704f2008a0b0c3af0b863d3a011c02f0726008c0b0854b215e0ccc873416182ae00bc048853302c1008e0ab802f012214cc01181618b1609f41e0846708da04641cf8ba7082600dc6b981710b7e05840e681930c0e05d460a86c705d20b3437586e91c0e023a0b0c58b24fe16fc936826f19420cbc15d86c70336179c0dc402382ae00bc048839302c210b41c9802300a2150c25890c300ea0daa011c00f001a3b7477f80231e15055e1c984e7005e093c1c981ed02da07b40ab802f072613d4276833f049203ac136827d08b2028c3b982c884db13d419f80eb09da0924138822100ea09b40028ea50b0616d45dc83d31d4617241e38ac284db3cd42b58bb883db055c0178393001200341278e2d001a002427a850706c201d471b85830ad6491a017c655005e0a9c13681ec854f00bc2e380110aa600bc0f684db04da07b460581ed072600bc2e382a709da15b423a816d048e165c19fc33f0a0d11d620c8409848e0bde54591f708110a9e1c9822186c23a340028f1283db08840178475099d058623a80f116ba05840f64221805e171c008815785ba0e4a050c0a1001e002473e40a1a15e001c74b405398ae1632017c39300a602840ab8221005e3d7a110c00d1d8d055e02980a1072638f40028ec68143028401780a1044237842c9844b25120bdc15340a18442014c1c9855d02ae15841c980a11d9a00347d445619f320034765455d80a6154e1c984e789ce391c0028ece84430884017839300a610b62a9842c8443014c06383928227044c720800f1c8d044e00380091f0d031e2b08e41000a3b22029c3930226014c0638ee1001a00bc80740c79cb600147704053818e014c089839302ae0884017855d20420034774455d848e15748118fe90b2f0aa425f91ef02961b7c3e98055238e312a2aec00d1dd647841548eda844300bc393900680a7044c063839309ea15dc110855d1bc2164c1df8983048e014c2ff90348b2b091c4c142218726088427ac4f51dc6001472e455d9cb2001476f4113822609e406341138726044c20c85c102d91066004800d1c5905b674b80051e45044e063816d0aba0286429824502262a2c163840908b2056c3b78215014204dc05b84188abb05b406383930aba09142b685771306164e2258de10ece476c17b808a8adb15b4755800d1c7515b600280091e7115760b680c7072609142a6870f09a31344283ce6b001a389a276c55d1d52003471c416d818e05b42bb84ed0896351a276c16d018e13b41c982211d2a001479044ed818e05b4110839309da3a4c0028f1e89db0e4c124854d1cce0014777416d818e05b4276850702ae440a283c393001a055c79044ed87260d8475580051e710d86004850682db031c1c984ed02da055c880800d1e3d05b61c982490a9a055c2b6904c82af05b41b0858b25c64a040ab456d801a3bba276c39309da15b4754816b1d2515b61c9855d800a002479b44ed8492153427683931cd6141e006816b1c5513b61c984d180120cfe0028ef2818f0e4c063833e824b091c092433f867e180c1b5cff9001a3b7219fc00f000e002c771802f1c490656005800f1dc5031e1c980c7032a0dac26890b7217642e41f281bf067e33fa268c36b09a216541b5c3ff0b2e008c8714195818e0e4c1b584ed0a0e065484e450787260dac2ca84ed89a2141c85744d1801e164a1b5c0c707260dac27684d1032a42b2268c39309a23c34002802f1d0d13b61c9836b09da0e4c003800b0ad913b61c9800b000e1344276436b86d615742d4d0c70b4b0034787458da356427a2aec3b309a309242ae436b801e002c79b824909a1031e1b5858d018d165e122855c8b2b00bc182456d805e38ea276c02f1c710dae1c9836b0ada13b4857859380163c8a276c24509da157486344ed848a13460058f3900a2134407584ec8adb0dac1c9800f001a3c04122800d001e3c3c2aec0510a9b03ac293c2a90a4d152e0078507801a3c021b5c50706d60e4c2a1d09f00163c4a283c5070725149e25f86de8a0f0dac282c00d001e3bfa279c15b15150d761238a1c8607095c11a926b0b8e083c1818273067203b411a80fe808b01141ae4307878a3b8216cc3c705d50a5e11d92bc851b495c668405d87ca0172063c2d9018d0826129825b051a045c1718208830b12fc2664151830a054400b42218b1615dc017830724e2112c14b92650442022a1adc3c5058a46d4175854306b50a4e14982c089d3092427044db8b8e0042048c533012113164c98f1280cb15ec03241d9843607620b9c57f02e50a7618e829c873b0e74293411d856204721a1c29b0685130e2bf8724818f15f406344b5839a12d2084c4f30211))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c1a785db0986105a181c3930506152c141839307be16942ed800d069e105c0988eed191e0eca180c4bf05710a0e021806d06023e1a036c425008701b40218263872607060068f0a80db070403682831ffa0c1c86c80430606005c10d8262860f118418390db1b960142183c3df197a20343b780171f16090c36a8050850701b40e0804305060c0e1ef82f181720ca2141c017057a2d5c131cf8b0486428c2448736838301b48598f8b0086122478383c50eed01b60368042832700341a7850505ba0c0c76e406d8a56014202ec3df0582471c1da40438086435c8618f8f07c2410c25d921521c2137c1f0833521c5010e0e0806d217e42bc7c380430cf640ea021cf871ff2064c86389ad097243143c98bc903de116440d909f24460174074804280db070403685bf067a42cc00b83df1f16090c02882631ffa03ac5be846119ea4362131c24304be428c668856905e1064e02880170486064c18382631eb23fd41468282860f0f7c629828321560a347c9419380a20af410d8b57066501b618390db216601b47fe8f8b0326428c0b68050832701b47fe90db03de014425490d880db0f7c86d836f020e3e2c19f90a3037e0d3486c806d0172033c0c98b80869b02e40c5433f87be436c0f790d90df2014405c80cf1b9630e422c893318550cbe1418050860f0c1c1ef80b917690c1e183900309720a7c7ac4307865e0c1c131806d0542014405c83df135e195c91c43078b0242ea13fd0df13263c3a0e0c1c1012609fc18390be84ff0cfc13f84df1f1602e426642f98ad2140213fc1c107be193c40691fb0f1e01420e0c33f038242fc7fc8f8700a21c8c25d89af08b2206c8cb827f213e1d6466880e9244d09fe05d827f037603a460e41c1867e137c0e08ffd0b02400a0e0c3df0382436c02880b91e0e0aa46e58341247211641be41c186de041c02880b9019e0be402883df069a0aa45ef8193017607021a6ce8906823c3a115c821086e19d20e0c5690af608ac1ef834d06ae0704720435787be0d221a6ce7b069312e41a0422b9d923bfc0e0c4b9045607021a0c00507790cfe19f90bf218a0f7c629903a867f0cf41ef8f8b1e0e0b04175866f078e1a6a19ec2ef00a10cce4da9000865f15542c090e4808b00241c682b323460ddc9168044863717a4300431585423872184c433120e10d2183c4a71ff10c0e1a0835308090bb61d882ec84ff116413f90bf08b64312174c3bf126d0b361f88010859711dc21a422584be07bc060822516ba135c19e42bf87423a1a153c6bf08d109d692492231016206c13a4291884e207a13ec6a1061109c69018364846709c41368233043e179425881fd00260da4762427186f209b62f283930016087c0fe80131c5607b60f68050846714a411981fd00260e4c00383791d51094e1548924849f11241de4233846607f4009805380a60e4a119c58b043e08be2968050843f0e4c0f4802303fa004c239420d87ca312a0f4c5e5059207f400980230006002c71941cb87ca1c6a0dcc24908be0b2c271861e8367259c92b822280e30e6c0118ddb00e20e0a009c013036506de1e3855680e3145c117854f00e106ce13c8050830f0f9441040c989720f1407b91ad019105fe25c817e80e3128c2a3807080cf019c8fb842a82af0dd4214412581b22ac2009c381002502a60b78fac813f003404f406f8faa2772010c00d10a1004e13c8021002601bc2908023216610ec875406f8042004c0f680232166003c01181b88027008400980a9142e008c29490a31f16436c0928ffd00de0afc86c406f8046122403740a98026008450b80230a5202e486d82a9015207cc24481e881bf2e940e78a1b0486056c15780368153008c26783a3041a27fc4fe8179034a02a410f402180260084290802322ba42fc7da912b21f2037c8ad8125057e406a092c2450a99037e092806e80fb18bc10340218026008c03e81ed004645747da912b055200840f9901b01d6153491c824307ca2e948ac4021804645748ad801f22b20ca41ed8386803f0f94647401b8576061a009c01f0a1a007c2c38023099e0834392845908fa0f6c06f8157003642cc7c590d51ffa428c1e180eb048a004c1dc401b8046055c010800f003644420c3c1cf039505461e283ae803f148410683db003e133c23c83a308d6008c0d990bf02a22dc40c3831a82a3008c1fb823302a106ce1d1801f08d615f40118021036606dc5b8815721d6445410e818722221fec3d08c3103423c5a0d9c20d07b6007c267847908b2008c1fb823301be44440d9911308163e72119c57d141a0e72118c2c104520d5c15741f5801a1c7a0f6c58b0a5906e61ad8f2683234354244801a803f008c4ff84cf08b208341ed857d074608bc2a7851707ee12840eb81b316e206440d9831b0042003c8049117003e13a487541b39726055a0c8ca170976152c0c89015060e24a20c8c4bb072a0fe48a4417182b600da0abd0f9096242fa0a8cf8b21ae102c86a4129a3fa255a07bc00d078a352c51a40f1878a17fa070ceef050a399a048c005072501be154806e811726840fa870a805749fc0ec82bd005501be30691ee806f1e843e981290692081a018c60d243d008e2e080230062195412b806f060500c6011839305ba195401885830122194c233846d093e37c422384eb0116023c06282310b7a) (ReplayFast.packedGroup 6 0x12e01a8023009642cc00d90bb0972004c73e858b049e0014780404b80260274025809d006a087c13887d30b1601441548997040e090c93681bb00da02ec063817e81771e2402882a9043e12e42c5839111a6001406682531e1501b67208e8507ca008c7418e411d0a399425e82a9244a0514036409d804600d400d8f9521b63c3c744809d21c6001450d815b00a2009c31083e8813b0014011846321b5012e10f858b174a090c1418050806b00d4025801b013a3eac792800b0176073c06581a51d31032e89e905f097e0d0400183db10462e941518a3515522e3c89440bba27a417c25f8c4d0651027601a804b003644d404e9129227a3c9400784b908f5027689e84b91e4a002c04e80ad8ade03e204ec1b52279012e0258035003602747e58ed100a20aa425f83cf1f8e1afc2038fb2809700d400d809d1f9601440258ed0814302ec13480ac80973f04005804b142e3eca025c4b90095027601a801b013a028402880cb030a037c00585351e7e0a9c5d28ee50486153206fc05101960614154849b079e042c8bb9029089a1234069c0c1156213e4072884081973d14065810b22f5032e06581cb22ea09ac8aa40a1806a0cfa04ec01b006a028479d800b013a45a40d484cc8143034c01a80a101be002c02881671e7e30245d282430a9a124c07e8ee481bf027401a80a101a612e40b38f3f0c2e05e44fe81a5229e07340e381f501ee1bf48bb8389018a0304264826e81a7006c01a8f450016034c04e917a81a700c48b640cb87ca0b62050c01b006a028418381a9013a0c1c065834b22d1032e18384b90662000c79f88331046032c4938a35077645bc21b82e9229d02868b68eb51e8a001c1688751055e0c9c8ba85b900a20b6c050917a815f0b3c3c184bd01a60dd43354029842a00a201ac0af0026008c01a8e9b000e162c793860305e60cca057c035015e004c182817e815f00d400d860322663cb40098e9d000e0d6a050c1cf174a286c1218170813b16f406f405f89ee42f201fc3c52299009e03080268037006c01f809d00be44d47d590b12252028474c8f25015e042c89c40af801e0c6a050cf25001e130c89b83710eae0c9a02fd0b12252003c02f90b1001e417c00188230f3e44dc00e8437042e3c9202fd13b0872105482f403f8036180c01f858b00bd00fe0098023014244ac0f98e9b015e450450d84c302b644fc01f8f26815f008c89583e50e363c9a050c5bf015e286c02880130142000c41988a508b2228c0d140af80a2004c0508713000611644118c1107b612ec39183b7095a44ba02fc023045e3eb200dc01b00be027485e80af01864334085c1cf0349030e78281cb1f1102be0b58392813b16fc22b40779f123a04782903d000a0b6c24c90cd21961614217405f804607b40f9404190123f0200dc03501ba006c19e86170b7e0c1c79d8ed100a2010416d8f411e7e1614113404189760102025c04102163f1a020c48701f1006e00d8035069900de29e8459015d006e0a0826d003500d60a0826c80370cf400d85850a523ecc8a5914f00630bec028401b8016006c01a8031229606e48a9403180623f0450b805080630f142df800b055e0b3c40e860100a2002c140827709220b3c3a98a1701d637ac8b5916904920b5401881cf006e027410c82a502460fec0254035806a3ecc8a580510b7e002c17d80df229d00d602883c5001600d47e084bb03ea2ef47e38437003a17147e140358b7e002c01a81cf02aa0dac5d24035878a002c020803500be45a475884bb04aa1ecc1708bbc80bf0dec3004035878a002c060803522d212ec0fa8bbd22ee10dc00e89fd011a45bc1218215034100d606083c500160f94300860b10320e243a891b5006a0d7c02f8437024a0122020c0412049006e03b801b2296014400584990986453200dc00b00a20f1450b8fc101d6000c411860122d21c1415183db03ee0edc75684af0036305203bc0771f823ecc1e2804100a101de0058077229640643728463229d01de02889d500160de437280bb04d2130408381cd038e02b414d80c10186045c03b859d056a130c2cc859f02220f4c20e81190dda02642578a3506f70e4441143798b7e409425d81f51ade40aa19ec0dd06790dae121815b0b9a00da1b2c4cd1e7d0d5e75884cd1c910cf6371857f06790d362948f2e867f0c1c1c9433da4fe008c79783eb075d025e04b90cc8667087c89543078016001c71843038016001c71942878a62183c14341a183422d9a144c3b5071e108425942839102265a100c45b08ba3ba20f9c21f216506d606591368203160476040d98ae206d42f740d584024362069c0030879033676e81f31e1901b674381f31cad010e36789aa8073010c01c806d21863e3c785800d078a0ff2036c03901b2010a01cc04301aa04041ef80d300da0a0c00b84d504860b742168259010a0a2418080cd037e056c01c8c668603141484f42898436130c0434283820201b42d481c9860201420c9c9e9218d04060e4804281ab064c06a81010383070486141018086064c06cc2891f1d03560c98f8f0202010a04bc393032642dc87180432086025c1548f8f07c2312c91c881f01d203ac3c291d31ffe0354102820701b2085412183ef23b600ba0c9c2830726152c141830300a20e4c1838193069e10b403a850483270d3c0c9842c860f)) (q (ReplayFast.packedGroup 6 0x436a015c0170072006c015807100ef432481e82fb219900ae00b80390c0643248668077034e133200bc01b03de00ac1c980170859015e0c48fb88057015c00d807f0116021c00b801b00ae008c166802b1ec23dac0e48f648117142402b408780ae142400d8057010e01fe036807e810f024c04383930016005c02b81891dad021e02b8051002e006c0118fc91f863f140158fcb010e12fc7e382c30da248d44d540878046021a03fc5850b5e008c0e785bd011605a403f84308117008c21a80a7061101fe1a3807e810f1c340b48dc8802f015c066801680571afc04340178036015c00b802b072501fe27284cb0a260a8a015c00b000e161401185bd0ac60a2c71840178056005c07280570046006c03f808b07ca04b2045c01b00ae04940118cdd00a2312c40c91e7011607bc816408b801e097c08f8287096a084a03fc02b002e039400780570046006c028807f22f645e418a849a80ff008c1eb83ad1e8900ae015801701ca003c00d80570046337402880c704be047c10984b500fd00ae072800f00ae00ac01183ad1e7d00ae02b8017003619a40458023020e337402880eb005504b681480b122f104960119181016240ba072c0e50036015c0118125229e0b348144125802e015c0118051024a06148aa412580ae014400b801b01ca008c16680c7a05e12fc06340e580ae006c00b81250046014407281ef22f1039601183e50286002c09680e50542084c1308f42825b008c096414380460f5c096c1732301049602b80170036008c0838cdd00a203ac334808b004600ac8bd852f0046453c24d82a10426090c30c84e08057008c1f28af50df20e4c0058f44802f006c02b821b2516076c011801709aa00ac15e85bf041208540a7819b033a06b490888830d7e14d201ac1ef0b16005c15e806d0b7e49fc1088e210cb200d2063c4cd2051015e294801b024a015c0638fb5025a053429281430222406a0a1c33722b504b60928057018e3ed41b7801b020e07bc8ad812d02aa050c80d415587c245648ad915d0df241ac03980cf1b9630e422c8177185504b68ad8525066e406c12f8016818f015c0638101885a0e4a063c0fd00ae04040638125001601cc1f092151e6d0406092805700360af45ab805107521e2a063c12500ae031c039805100060904411801f22c9031e00d82bd16ae0ea41bf4057824a0e4c00580571da60494063839280af015c005801b018e07bc00d812d06de006c1128201071e3b5a063c05700360a2c28040578606031c00d81ef00360404088805682030554003830f02023b120aac01b057a2d5c02bc05700a1051625f829e828711840cb407f80fe0a1a096cba51436073c2de825b02ea0ac416f8210824b0e4c0928535003607bc0058f3b000e006c096806d022206a40a1828b01f1050e75984ef1cbd04b6005805109763b440058364824b180c1c981ed0a4901c60f283f100e1048e036801a80e3162c038411184be2e9207ec1ef003501b694585bb039e0af450d812d09a900d62c581d9057a16fc00b8e2104b631ec17182108037006c03680351f0a033403680352166006c03680351f0a00e402883e10976485485c86e50a063fda01ac06d006a006c01c81cf1d92069407e806d006a0f1400d81f91c8103f603680351f0e185c07e8035018d03f603680351f0e03f4085c6e31f1503f60368035003600e4028841b09763d6412086e51f2500d6088806d006a03f485f848901fa006c0368035217e00e41c8881110460fd486a85650c6a0f8401c8585092a1a041c489df1d0503f600d806d007203f41c9810b02d503f600d806d006a03f402883e1097648548628039039e1b940d2867b175503f600188230143028402840f787c208aa01ac6170069039625f8862806b006c0668034813b43940729000806b006c0368039006a11cc04e80f7000a3c3c18c835108ba0afc3728edc81ef00e4744831906a2117415f86e51cad027600d806d09fe00e201ac06d006a03f4783801b00da00e4167881d01ee027486a40fd80360f840368039013a0b3c40e80db04fd00d600d806d00720b3c40e80351e0e03dc2e590d4806b00d400d406d80da0e4c07e842c82330624897406d80da0446066801a80db006c036839301fa1494005800f0222042c79a4111801e002c1878f370d6a129c22c81eb032903f630b806c81ef0f844c94035806a0142072c45d04c9037e1ef8340819b0f84128819681971a8432f814303b902ee7a380611d6d01b60368305072502861f089a4813b16142fd409787be0baa03ec21d040901b61c9800b000e388c16e801b072601b402886e3000e002c1818e3709760f845d29215048638e41cc86651c7501b602882dd084a0bbc1814057800e002c181867b1c49012e0018823003d00d61f080031046105425d8437076e18dc24a401f87c2312a00dc035009642c400d90d3207a0aa400f8097174a090c1038399097e1f3c1ed923500f9007e01a804b00da007c782800d217a42c400d90d3207a0aa402b828f054e0b1c86790c90352109a02bd0d305523e247fd80eb097e0f9491c401f806a012c858801b21a640f4154806d1f12126c7fd80c10142434400f8097174a30241218a4907322aa402b407d8d321ada036c04b006a006c869903d097e42c41548e811f123c141a0800507ca0abc04b87d300f9) (q (ReplayFast.packedGroup 6 0x39410187b71d3903967d884b71fc5036e7b582031cc5030e8c691471d86079c819407f818614e403f402d805a0142064cf650d4e40a203fc0ad0c36005402392f9103a01fc0648fcb03522f22064d2f9103a0cba023cfdf206601fc8bd83e1008e002c7ab40c3802a186c24b80c30bca394a061c0c31d864be41f2881d00d9030e0648050815b186c06180150172036c0568e4b0ad2180c2808eac815b05742b4860301ca072405640e5a2d206647e040dba30e3f4c1018ebc81ab44e475885f522ed030e30d80150ad202e406a844f0185035605c860301aa035e25c85e506ad03568bd8fcb04063ad2067cef7003e3b4a01cc0390725032625d80070c861054167866b042a1e0c10882a106e9031e17a851d0b1d030e2b485e50a02394a05cc3ab0e9e0d6425240afa2d24c747e740ad8a023f3a053c21d04f5022e10a820480e301c400a808b1fa63b4c0508f768117022c2bb84411f01028e8178853227902861e385fe813b0c84105407180e2005204dc00510a102560028a0a80e301c403485770c0614040458ead0726001479d408b8aee113a034c74f035e46dc03440718c0615dc280916d035203e202fc455063a28a441b823f0b4e04243314055869e04a2029c023068900e61818472804f001401340358a0a150a018c1210465007600b90a28037060414b4015802a006c7c5801d0a120054080401d802a3e3400d8f8b003a3e1c21683d0803b0054085801b802a00d47c38031003600e47c6801d086e085c7644039802a00d47c384fd1ed900c600a80531f1a00c47c483730071014e00a80351f0e3e443bd8f6c806b00540188f89058e47ec01a8f9308b622947b64035802a00c47c4801b0cca00e2018c01502020054018401b802a006c7ca84b9002a3e1c16091c7146a3b2200dc0151f2a17dc2ab8f8d078e3b2200ac01b00aa005486480350afa15042df8c89032242fa01ac015003600d485f8489072500d600d801500aa432400b90a300a63a0c1cd80b9006a0ca422290d680a70e4c00d801508e100d686481f321b6014405c816d031603540384015802a005c01a808b04b20154850801300be014a045c015002e42a402f909f08720c0420a903680bf005400b80552142014425d82fb1dfe429c2c185fd0bf2429201ac017002a017c8568055214212e401a8301066219ac06d90a708b237fa01ad0a1106e13ec1df8e7b0776208c00180051dfd00be2b78094802b01540178015006a021c85e8a13059e207404590cb078610041dd408b803a10dc20a903c810f15cc20080f8806b00d4866816721a500d68698087216218fc04580a30b7a175401a90d0811712e46ba8d79059e000c33580db103a20cc1f183dd0776249c26c848b254a28d47824087a1a603ec11c82a1207a070c85e8f05001a02ba017c02f002a16fc2ac40758bd2088a017c01b002a026c03a8013010e0e4c01781670325021e00d8015013601d40098837077e021c0b78e85000a3c2a043c0150ae6022a03ac0fb0c8a0a8412180510172070c04381c100e9021e66892570e4501d615782cf09061eb43c1869f01ad005602a805f013a028486681bf07ca021c05390b1207a12ec39180751726307440d8ffb08b203a4911919714920052053c2bd207a084c39182430519021e04e80550142021c86640a3942642f2050c09d00aa433c81e84bb1e0a07d430d90bc8133131c04c409d80fe014404d84bb099a027204dc583045d01fe29b805080bf015403f809b0972028402f90ce814301fc04d82c124060cd41f283db013a483497d409d84c6430a04dc5a9072502561e6845306d901fe03f801b1e1e02e42fc80ad21bd022e211805080ff0da402a807e802b016c98080151d0101fe86984b91e0a17e409590ca80ef0b04407837706aa0c7a02ac0390036015417c8077217e0f842bc82e70e4a435203bc2c1238e0282036c9a500a1015600d83e105e1006e371801a806b091c81e82a90732149c02a814a805712bc1db401b8046033485e80230135005e00b801b005607bc045402b8dc6005e00b801b00da03f40158f8b004602547c4402b80ee03f40368017003601fc86490bf005600d41c3903f0912436c1ed841080ff01dc07e80170036008c85e807f0186433204dca130725025603f803880ef005c01c80fd003601fc00b803901fa01b404a801a80e33ff40118ffa80db006c0f7841f003600ac036801700e23e4c20f802b1f0e3db403b8f5908be3e546ab88330b623b2203bc111003501c620f802b002e006c0388077208e0444800806d21ca12f41d9840e80ef434403690e5076605fa038c41f00e200ac00b801b01361614088900300ee3fe40648edc8137005c0288071017200ac22f80eb085220ac3b5862f0145022e015801701163e2c0918f950c063e2400b801b0222026c7ac408b8056005c00d86030116432404ad0d900da04447fe80b908c21e4a045c0170c06022c868802b00360f8403681110139022e301802b0b0a005c00d8569248e022c0888076811700ac2c28569248e180c00b8093012a121402880b9019e03ac6048afa80ef3fec1a8900280e3048c015c017007200ac7c48f8b002e162c2968f6c806314dc7b6402b802e00e403b802b002e006c01890d7217e40fc24480708063162c00b80310a5a410a043c2db207901c61f28411006a) (ReplayFast.packedGroup 6 0x44013802b22523c941e280230de2304c175402b8056009c00d802312aa00bc7e4824710a60a4c03380491ec100be00d89550056009c93f8023005e10247a1402f878a120401782fc8057004400d8023004e1bc44aa805f06ba454a013c01b004e01043788023182606240158f2a8093060c02d4041804e004400d86f10231009e0138040805700341e285b10556208c015402780361bc44aa802703123f740258ed6804f06241f082e70092091c0138160809346247aa81b1078a06bc0fc8ec08083004400d86f100ae033400d402f801a16541b3819d042a013200dc0ef0ad6010402480112256006c00982931d35006e79383c5047a44d404b91411f5a0f84173913f00360204017404181de012402082c10026004408182ae808f040c1c940418ad602640248011047a011c027834302b601040c1811702060aec19181bb01e5011e008823d0036010408b804718260b9c1e482ea813300440248fa9014a15c404c40a5a2520f8482e84bb242a13341f64099a2520f8489691ff05d502561f0839305d60d4c2a24087872600340048e328093021c024408987860542043c39312aa07f4009801109da091c2b582f6810b0304172808d011213c45e2407fa032091450e8f2f229a17e425d906880f7406c7988245143a455c1e3840305d50136006804d05a101e615991970582203c0cb83850b9d01c611e8163121e045a033c0271c61012e1238026809300442b5801b0b7e08f402481b1009e01040d7815b022e274c15d83230376051c3d6835d09da0aba024c56b047a006c0088067145208fc024815b03e2012c023805f0a3e01be7e48f43091e45e2033c56b047a006c0088955009615ac0208117008e017c204917d1e8645cc0fd916a80bf3ecc8a69153229e3cbc1e381b2809715ac4aa80110096060c02d805f08120b0c429881d0bba00f47b4405f881240847de8f3722c2456c22e8676809715ac20484ed14150126514817d030608fc00d856b0af606f4350804908a22dec26e8705022e1a3413381e31c1a0cb2024c57b037a1a8422884dd022e1c1c314868d00f20bb2017c6350b76163c06382f50e120fcc20680d8804f00340334011804e12c401780110aee0052017c027096200542bb823d004e012414a802f003601a40208603022e44d47d58e991e4a0aec002905f05b6126489c804b226d01260378049052a004c02f857700e20e4c2208f4b000a3aea038ce7701223bf2037c577081101665ae830d14910126017802700b2017c14a85770b7e08f4038890f02c6045c15d80490592214c037902c80e315dc03882c8808f0aec2df85790e12074431180470c720fcc28886cc80e301bc0018eb3000a3d0a02fc955004d016e08d813a80b315dc22a831d145208fc91e404b81020c8a024c0c1017a02cc37e87f9033500e62bb8500805f009c258801500d2006c2bb85bf047a012401c83a5005e2a3c229824d021a12c400a85770082045c15d85bf0dea0632017c027003616fc02483a7074a0e242bb823d0082045c15d836f10ae00ba01cc027096200542bb823d003616fc0248041022e0aec4aa836f0fe203d421b8453077e012c28583cb00b20a741918085049a056c08380bd06220c4c01c84850f5a148c8e39203095e0edc94383e10b460d8c7e7404b8e821ff404c4049863a228c5144047810218aa01cc149028e090c0dd8316805f00e4017804f0646039c396815b03760c441858147072e02d201cc23d0036010408b82bb0b7e378c3fe86ca804f1b8c01c8027125e017a013c0390aee01a40138047009e16e428581b1021e056c3018ba9077e18b431a804900960ab47e0404b8c0a029476980df1c9501267a48eb9230e00140254047804e00e4034812100e23f3430d918307ca06fc2bb80bb00b609d43019166804f00e42bb8027009e16e428581b11752164497f40278c3600e40348295024201c401383bf151e37cc21b804722ea3f0c0c3916e808f15dc023807b1d7e02548a240479daa03dc7a940278c3600e40348295024201c4023807f004e3afc7ec918b2122001416d402780d2009c0ce8049050a021a024c3691f85009e0349289042a15dc09d815b010e001401384231ef1009e002802700c20abc168800307121eb43e9875110661fc49808049086e450c055908a810f0da4757407f808e01ec75f918b000a154203dc57701ee01ec1a48e4c808f3d447948f531df214ec25c82a9052101060d586788073005401c861b010e20dc1df831d0712010402392f9056620748d18223130a3f02023c837077e070c0f480a8808320dc1df831d0712070c8a081e9015d00e630d80470072029c05692f9103a030c016804100fe0ee2061c0510bfe166c62540ad802a186c02380dd1e91029e8c38fd307ca134a03fc3bf0e9d00e6023803880973f3c8b4804b2105011e03f80150c3602b40538013008e0b1c161881d23a612e40618bc9019226ec7d584b71f8d03262c08f608187036c0644047814e004c02382c705660b048e991970186129c07287b72279030e7b5902f0ad219ba053c0c301aa12e497c881d17920b148f380a713760cec21b861301ad029e7ae8f67014e38f206dd1d323f64bec22e9177096e44e206ac0db01d20da435380d481d33ebc7ed81e71c9d036e8098e610bea40c2061c0c3058e0acc8e9919701b6)))) (q (q (ReplayFast.packedGroup 6 0x47d1819f008a3942027cfd10a563df2025cf6f007e3e9c25f80231f361b8c7cc85c505723e7c1b98fa0807f00fc023cc0b002d00fe01680231f3600fc27f81891f4100fe1c9802d0ac100662bc8018805b0004016403b88823dba00ec393003a002c78b4031800242f42589154805b12c400a400d801a3c72010c44d0ace08dc065401b804200c400d86d7007616fc67a90f7001e00b201dc03b007e04841ef82b30582468c8e38047009500fe2128189007d012e805864f222100ee01d862702420b048e3804b065e4442025c2c1238e0484023c3df13260cbc78b403b807600fe01f84430582471c1ef8f1705123c6201fc2c1238e0f7c26290fa80770b2c25782b88037006c010c0dd1e35006e01881310036008401d9107007e441488781b71e2900fe01d910f02421afc885868300a100ee01f900d07be00ec2129118804314a4010402da20e0f0c03a8f9a804343ec87b83df0582471c262401b805a448c884801b0a5243f42848046803700b489191090062006c87e8021008f444c3538fa08043446c8918477165a372421b851b0042448200dc02d2236448c8848031001e006c88981531f41006e8918b2d003610dc28d8083224100b60188131005900fe09081c8805b00b416091c7007e443c25c8bc91f3500fe16091c702420cba016c02d220e44440668f9e805b00fc09082c1238e189c882802d223100fe049866905660b048d191c7007e003c1e184b3050210dc59691051b36367c02e838b00d6341a01fd0f707be1312018c121002e00c401f80130bca3a2a01fc121002e00c487490ef21e614a48738f97061e109487540318062048400b803f05820abc0058f1e807f048400b82c1007e011c88491c702423e6c26683e5095e48ec0369104808f011c7d0830f019a444a023c393001615542128f16807f048400b8035072500de0008014805305741c68029045900ce2bd827c80570f1c01f40218da2049c162401b88ee019421a400180ae008401580010046004401991290ad608f400d80110002008c8aa82c910a61f5480c80c120d2022c07f40338022006c0198571004200dc7df8ecf1f6e02847b9403380360044010803322663ea45ee905c806700ac01080010036004416482c110a61cf48e380331ebe016c020815b246e3ef2019c01b002201e4811801f1fd1008601980010046006c010913d1e4a03c482f4021803600cc16091c700423cb4766801f1de100ce2b5801b0002008c019802b0096013c071821510a6011a027c02b0066012c00d80010046214c0518ee51fd60284813404b80360004011823d00e2030402d804101fe02f40ad812f05921cf45459237048601bc2de80be808f0b2405180631fd500ce2b5802b00360004023823d125e07740194047808e01260d881ae808f0b048e388530092006c023819d035d011e2ee803d1d8e3d9c7b582d71ec501061658b2d08ee14549564033889a275a015c56b000200ac011801100663ea47d58e450582200c04f8ecc8067006c000802b0046004401991292266051482e40338056006c000869d0046004401981b10b72013c09f815b175218d460982eb033212b2019c0230066417c89e867f226d00ce1f082eb02b20b9c21f402b806600ac0088001004600dc74f809b1e5d00de0668000805700ac019c01109ce2142015c00100460334164802b0721009623b86928003006c0088141004a00dc0198001046a0844107817b00960adc08e82728003004400d8001006e009401980412256457480d8c47055241aa020c0250026004400d8001008244cc02f8fa8808300dc01280130022006c0008575006615c402380730582480c214845d00fd00de0128071006e08d4020403780220004012803722563ed4009914b00f201ea01bc0250002006c008803722663ea4009805e806f0004012801b0022004c03982c100b20cec90180c1086e10a401b84f880b3006c008885320323d7c3539022804b009402bc23500ad00960008011004a3a840488f30804b00942b8801b00220004090806100e60b24160805907260cec3c49203042a15b4268842905520dd2030c7390e6206dc899405f8d4e44a2023d01d203e3fa43809022804b08f400d80110002011c8958fb522ba3a84798906b00c2001415482d30b421d2c10a80ff027a02dc01240478022011c0088001003601cc00d801105920b041c982f700b20cec3c4920309a208540ff815680b30b241c987d50ada0814268402f87c20f948a74001803600440a08001046a00bc0bd804b00b2084410782b7023a00cc1394059800200bc11a8071008304f415b815b01390006000801b005e004c16091c7072600347a680cf1e7500be04380018002009e11a802702f6012c10882b70955009e2b58235047a010412e8026800300bc00880130001015e108820f056e0ac412180ff01da045c0d584f3026d009e01380fe808308ec1a1813c805f015c00d8011005e00cc02081a9011208a2020c2c107260034318804080af00bc00d8057035208c202bc07105820e4c006863100ee010422c8058809b16f4914404b8672031407f40338abe0304019808d010a02cc24e853f25422922019c0c10abe04cc09a8033017e05940cd40419d8e0254772402f802200061c9800109a100ae00680091c61009e4fc8464803703bc2b5801b0046) (q (ReplayFast.packedGroup 5 0x340138121000a09e41498e8e8017180c004c00d220a413c78a81d50012002c1e391070ade1102005c00d220a3c540ea80090026002c85085770882413a009c00d220a11bc827400d8046003478a8013001a008c1c9800b0a324282009c00d004643dc0ea8f148013009c87b4005804e00540028009031e49aa004c007033a06c4009805501c20d8402a846e800b005402380090e52001421c84150095011e0248046809707547774049804603bc3948257027200140448114808f004c0ea8e2a804f008c87c80270b0643f4023904c804f012c82680270046012487c404b8026008c87c822100924132001c00b000501260018996808f0bec0034039897600d614f8006804f00d4517822080370f1478b400d819a001a002c0270036442c0098e91000a003400d910b00464454003912107ca012a00dc04721fe00341b78007004e43c400d80392151011e006912106de001c1f2802721e20b9c88e83d500363a4402490a8801b001c006911500460334885400d8af2003400180472216265c82b404b8906415a023c007001a0f9c82b400d808e003487f4047804e011c0028e910026442c0259125000e15dc19280f7224d012e013804b2216004c7488005800a3c72025c30f000d011e78e90a9004e001c0238e910026442c1f0840103c1011e854800b0af2001c1678753064e447420085fb080e43fa013d0570096442c01390a9008e43fc0078057222a0f9c0034057808e43fc78e802703be42a2025c023222a12ec02390ff080e3c72023cf1d0dc6445401390a90016126423f911c8077159c0264007800e3e640ea8eca800f001c2b9804b00763e72003c03f008e015c7cd80071f2e016c02c804b1f3a11742b480691ace0eac00a8437043a2f3c1ec84a710523e8442683250c963e9c34a86d103ae3e7a02dcf5b01720166721804b1f3a15a4765800500b5001e023805700963e742b48295002a01647ad81051c86001c02dc4231edd01667cd804b1f3a129c30d8fa080af012c7ce8fa51f36116c1609203114a3dba023c04b1f3a14dc7b740458dc60114023804b009f00040804047833e005a022c0470096008c022800105320052022c001002a156c16282c3236a20740c48e4f06e6186c726811324f2391a01fc03f1fa201140278057000215dc7d1815f0c82074c7e385891fb615547f04057808a3b6401f8fd1002e00547d184b11fc606dc227856f1fad013e76c80911ca100fe76c804f1fae00fc7f180a11ef9013e1c980450ade3b640058005002a394400081b126263e8a022c0451f8e008c0274045808a013e0278fba808b3eec0228015002e10ec7d140459f76) (ReplayFast.packedGroup 4 0x14c123832b01a63a7a007c0112031001e002800700420044002800100a2002c2588023001e00c40ef8f44801f0b048e38023097e17fc62583bf001e3cbc0158373005e0112007c2c10016008c0ef800f1e86002c0ef82c71152008c1d78025009a067479f824b038a0bfa012c023075e3cf402685b91e7e010c2f9400fa38e200c007800a8043001400584b10002008c89e800922523c9400ec0f100a1001e00b8005001612c401181310af600741218021202244f489b82cb004a12bc37b800722761b4416388a90d6500860988017000a002c2588001004602c4109902f204e014415084bf0c1240ac01d8032803b005c0028023004216f400e80b120524ca47b0401d800a002c1958017003900862bd81311912002c00b800500460b041958803238e00840589019204e003e00792788043005c002800b003b12c4011901100823a6200bc0170725006e002800b09623ce200bc00b001e0014011800907fe004c0668534802701147d4400d8022001400082dc801700dc002400980220012003c131004100160028c0b002e0016004800d003a0b0c004800d002643e400d8005103a00f4003400980160054009800900964132009c0070aee1404002400b8242001401c8050801312ec01a8005801200140058529004d001600a80090016))) (q (ReplayFast.packedGroup 3 0x440098029003a01e47d880f11d99004e00d8005000201440018007001612c4899801f0025007674b8e9d01e238b200bc01b000a000402880030016001c00b84b1202e12fc14f8f5c8037001c0668044800700140008051001e0014008800b058e474c164807d0006006a007c5290015001e0028011001614a40078023000e001400584b1058e474c000915500fa0142007c023000a002c258800f000245448bf801d1e81003e005800f089a001c00280230042091c0ef8025165a3d0a012c01700463b92010d321091a143c2268007000a002c25884cb09d60344047400f891a4c842268007002e00140058023001e) (q (ReplayFast.packedGroup 2 0x4564016915d1f6a0b048e3820d00a1002e0028001000e01441c985210019001e0038009000a013c0018005005a003c039829e800f0014008800703aa001400085291e09001e0028001217a14d41c94003800e0334001803f0d7e013c0024003802e006c002800100a2000c005800709620b0416291c723ce) (ReplayFast.packedGroup 1 0x38003001615e400280010a5a0062001c0030012001400080150a4a0e4a005c0030012002c0028001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36614 : (runProg 6 (evenMask 217) (s36614,get4 s36614 0) p36614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h53 h57 h69 h74 h85 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s36614 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z7318,(R u1 Z6 1)⟩,⟨(R Z1275 u9 9),Z5052,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2039 48),Z5788,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6644,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3832,(R Z7469 u77 77),(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),Z5174,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨Z3035,Z6797,Z3035,Z3035⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4241,Z7595,(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1582 32),Z5305,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z6158 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3235,(R Z6948 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R u116 Z1030 116),Z4778,Z7796,(R u116 Z1030 116)⟩,⟨(R Z1812 u97 97),Z5561,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3443,(R (R Z7081 u71 71) u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z160,Z3668,Z7360,Z160⟩,⟨Z1329,Z5070,Z1329,Z1329⟩,⟨Z2084,Z5814,Z2084,Z2084⟩,⟨Z2834,Z6712,Z2834,Z2834⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3866,Z7492,(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5204,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R (R Z6032 u70 70) u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3080 116),Z6841,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z883,Z4481,Z7627,Z883⟩,⟨(R u32 Z1632 32),Z5364,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),Z6266,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6970 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1114,Z4840,Z1114,Z1114⟩,⟨(R u116 Z1852 116),Z5630,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2671 116),Z6424,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3495,(R Z7103 u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3716,(R Z7406 u77 77),Z261⟩,⟨Z1355,Z5107,Z1355,Z1355⟩,⟨(R u74 Z2166 74),Z5837,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2958,(R Z6734 u71 71),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z593 74),Z3883,Z7526,(R u74 Z593 74)⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨Z2327,(R Z6076 u70 70),Z2327,Z2327⟩,⟨Z3147,Z6879,Z3147,Z3147⟩⟩,⟨⟨Z936,Z4641,Z7714,Z936⟩,⟨(R u96 Z1652 96),Z5404,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z6306 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3333,(R Z7006 u70 70),Z3333,Z3333⟩⟩,⟨⟨(R Z1169 u21 21),Z4874,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1928 37),Z5689,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2734,Z6508,Z2734,Z2734⟩,⟨Z3536,(R Z7138 u71 71),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z354,Z3774,(R Z7437 u77 77),Z354⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2209,(R Z5895 u77 77),Z2209,Z2209⟩,⟨(R Z2994 u121 121),Z6775,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z695,Z4101,Z7562,Z695⟩,⟨(R u96 Z1557 96),Z5269,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z6114 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3181,(R Z6921 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R Z1011 u52 52),Z4746,Z7761,(R Z1011 u52 52)⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6349,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R Z7059 u71 71),Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1216 32),Z4921,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1990 37),Z5730,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2775,Z6560,Z2775,Z2775⟩,⟨Z3577,(R Z7170 u71 71),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3644,Z7325,(R u1 Z39 1)⟩,⟨Z1281,Z5058,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z5793,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2815,Z6676,Z2815,Z2815⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3850,(R Z7473 u77 77),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5185,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨Z3045,Z6805,Z3045,Z3045⟩⟩,⟨⟨Z777,Z4293,Z7601,Z777⟩,⟨(R u96 Z1602 96),Z5310,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6166 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3252,(R Z6954 u70 70),Z3252,Z3252⟩⟩,⟨⟨Z1036,Z4788,Z7844,Z1036⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6398,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3449,(R Z7086 u71 71),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3697,Z7366,(R Z165 u3 3)⟩,⟨Z1335,Z5077,Z1335,Z1335⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5823,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2838,(R Z6717 u70 70),Z2838,Z2838⟩⟩,⟨⟨Z548,Z3870,Z7498,Z548⟩,⟨Z1485,Z5217,Z1485,Z1485⟩,⟨(R u112 Z2281 112),(R (R Z6044 u70 70) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z6846,Z3105,Z3105⟩⟩,⟨⟨(R Z906 u50 50),Z4521,Z7688,(R Z906 u50 50)⟩,⟨(R u32 Z1639 32),Z5378,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2458 48),Z6278,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3318,(R Z6987 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R Z1119 u21 21),Z4851,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1859,Z5646,Z1859,Z1859⟩,⟨(R u116 Z2675 116),Z6434,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3501,(R Z7118 u71 71),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3758,(R Z7410 u77 77),(R Z269 u5 5)⟩,⟨Z1376,Z5122,Z1376,Z1376⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6739 u71 71),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z3977,Z7532,Z621⟩,⟨(R u32 Z1523 32),Z5256,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2344 u77 77),(R Z6088 u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3154 u121 121),(R (R Z6887 u70 70) u71 71),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4689,Z7730,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R Z6314 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3351,(R Z7018 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1178 85),Z4881,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨Z2754,Z6520,Z2754,Z2754⟩,⟨Z3542,(R Z7143 u71 71),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z360,Z3818,(R Z7444 u77 77),Z360⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨Z2219,Z5943,Z2219,Z2219⟩,⟨Z2999,(R Z6782 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4169,Z7579,Z724⟩,⟨(R u96 Z1561 96),Z5275,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6119 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3191,(R Z6930 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z1016,Z4759,Z7778,Z1016⟩,⟨(R (R Z1761 u66 66) u97 97),Z5522,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6357,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3399,(R Z7066 u71 71),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1229 96),Z4935,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,Z5743,Z1997,Z1997⟩,⟨Z2780,Z6574,Z2780,Z2780⟩,⟨Z3594,(R Z7297 u77 77),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3651,Z7344,Z141⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5062,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z5803,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2822,Z6686,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3856,(R Z7482 u77 77),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z6014,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3049 u121 121),Z6815,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4361,Z7613,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5333,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6239,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,(R Z6960 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z4795,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R Z1843 u52 52),Z5586,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2661 116),Z6408,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3455,(R Z7092 u71 71),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z187,Z3704,Z7392,Z187⟩,⟨(R u74 Z1339 74),Z5086,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5827,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2865 u52 52),(R Z6722 u70 70),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z561 u73 73),Z3875,Z7513,(R Z561 u73 73)⟩,⟨(R u85 Z1497 85),Z5227,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2302,(R Z6052 u70 70),Z2302,Z2302⟩,⟨Z3121,Z6852,Z3121,Z3121⟩⟩,⟨⟨Z922,Z4601,Z7695,Z922⟩,⟨(R u96 Z1644 96),Z5391,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z6288,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3322,(R Z6994 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1128 85),Z4860,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨(R u116 Z2679 116),Z6444,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3508,(R Z7127 u71 71),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z309,Z3762,(R Z7416 u77 77),Z309⟩,⟨Z1383,Z5134,Z1383,Z1383⟩,⟨(R u74 Z2178 74),Z5864,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2985,(R Z6745 u71 71),Z2985,Z2985⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4005,Z7537,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5260,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R Z6096 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3163,(R (R Z6892 u70 70) u71 71),Z3163,Z3163⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4705,Z7738,(R (R Z983 u67 67) u81 81)⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R u112 Z2482 112),(R Z6330 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3372,(R Z7028 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u85 Z1189 85),Z4899,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5706,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2763,Z6532,Z2763,Z2763⟩,⟨Z3559,(R Z7155 u71 71),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z378,Z3823,(R Z7450 u77 77),Z378⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨Z2228,(R Z5958 u71 71),Z2228,Z2228⟩,⟨Z3018,(R Z6788 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z738,Z4201,Z7585,Z738⟩,⟨(R u32 Z1574 32),Z5288,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6130 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3207,(R (R Z6935 u70 70) u77 77),Z3207,Z3207⟩⟩,⟨⟨Z1021,Z4766,Z7788,Z1021⟩,⟨Z1770,Z5541,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6362,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3428,(R (R Z7071 u71 71) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1238 96),Z4950,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u101 101),Z5749,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2784,Z6584,Z2784,Z2784⟩,⟨Z3615,(R Z7305 u77 77),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3661,Z7353,Z156⟩,⟨Z1312,Z5066,Z1312,Z1312⟩,⟨(R u112 Z2074 112),Z5810,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2829,Z6700,Z2829,Z2829⟩⟩,⟨⟨Z522,Z3861,(R Z7487 u77 77),Z522⟩,⟨(R u96 Z1452 96),Z5200,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z6022,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,Z6830,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4401,Z7617,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5356,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z6252,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6966 u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z4818,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R u116 Z1847 116),Z5617,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2667 116),Z6416,(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3465,(R Z7097 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3710,(R Z7400 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1343 74),Z5097,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2144,Z5831,Z2144,Z2144⟩,⟨(R u116 Z2872 116),(R Z6729 u70 70),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z586 u10 10),Z3879,Z7520,(R Z586 u10 10)⟩,⟨Z1505,Z5236,Z1505,Z1505⟩,⟨(R u37 Z2312 37),(R Z6064 u70 70),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3133,Z6865,Z3133,Z3133⟩⟩,⟨⟨(R Z931 u81 81),Z4625,Z7701,(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),Z5397,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),(R Z6295 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3326,(R Z7000 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R Z1147 u70 70),Z4866,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5681,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6496,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3515,(R Z7133 u71 71),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3767,(R Z7421 u77 77),(R (R Z322 u3 3) u5 5)⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨Z2990,Z6766,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4029,Z7550,Z671⟩,⟨(R u96 Z1547 96),Z5264,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R Z6108 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,(R (R Z6898 u70 70) u71 71),Z3175,Z3175⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4733,Z7750,(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5476,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6338 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3384,(R Z7054 u71 71),Z3384,Z3384⟩⟩,⟨⟨(R u32 Z1206 32),Z4905,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u70 70),Z5720,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2770,Z6550,Z2770,Z2770⟩,⟨Z3566,(R Z7166 u71 71),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3828,(R Z7456 u77 77),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1414 32),Z5167,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,⟨Z3030,(R Z6792 u77 77),Z3030,Z3030⟩⟩,⟨⟨Z747,Z4221,Z7590,Z747⟩,⟨(R u32 Z1578 32),Z5294,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R Z6144 u71 71),Z2401,Z2401⟩,⟨Z3222,(R (R Z6941 u70 70) u77 77),Z3222,Z3222⟩⟩,⟨⟨(R u116 Z1025 116),Z4773,Z7792,(R u116 Z1025 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5551,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6367,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3434,(R (R Z7077 u71 71) u77 77),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1245 96),Z5007,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u71 71),Z5767,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2795,Z6598,Z2795,Z2795⟩,⟨Z3619,Z7310,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3639,Z7319,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5053,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2044 48),Z5789,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6648,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3842,(R Z7470 u77 77),(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),Z5178,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,Z5990,Z2238,Z2238⟩,⟨Z3042,Z6799,Z3042,Z3042⟩⟩,⟨⟨(R Z773 u77 77),Z4245,Z7596,(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z5306,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R Z6160 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3236,(R Z6949 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u116 Z1031 116),Z4779,Z7823,(R u116 Z1031 116)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5563,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3445,(R Z7082 u71 71),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3670,Z7361,Z161⟩,⟨(R Z1330 u10 10),Z5071,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5815,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2835,(R (R Z6713 u70 70) u71 71),Z2835,Z2835⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3867,Z7494,(R (R Z538 u3 3) u9 9)⟩,⟨Z1476,Z5206,Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R Z6038 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u116 Z3087 116),Z6843,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z894,Z4493,Z7629,Z894⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2453,Z6268,Z2453,Z2453⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6982 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1115,Z4843,Z1115,Z1115⟩,⟨(R u116 Z1854 116),Z5631,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2672 116),Z6430,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3496,(R Z7104 u71 71),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z262,Z3719,(R Z7407 u77 77),Z262⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2167,Z5845,Z2167,Z2167⟩,⟨Z2959,(R Z6735 u71 71),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z595 74),Z3884,Z7527,(R u74 Z595 74)⟩,⟨(R u32 Z1520 32),Z5249,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,(R Z6082 u70 70),Z2333,Z2333⟩,⟨Z3151,Z6880,Z3151,Z3151⟩⟩,⟨⟨Z941,Z4645,Z7723,Z941⟩,⟨(R u96 Z1653 96),Z5406,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z6308 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3335,(R Z7007 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R Z1170 u21 21),Z4875,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1930 37),Z5691,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2748,Z6514,Z2748,Z2748⟩,⟨Z3538,(R Z7140 u71 71),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z356,Z3810,(R Z7439 u77 77),Z356⟩,⟨Z1402,Z5144,Z1402,Z1402⟩,⟨Z2212,Z5914,Z2212,Z2212⟩,⟨(R Z2995 u121 121),Z6778,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4121,Z7563,(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5271,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z6115 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3182,(R Z6922 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z1012 u52 52),Z4751,Z7764,(R Z1012 u52 52)⟩,⟨Z1750,Z5505,Z1750,Z1750⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6350,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3394,(R Z7063 u71 71),Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1218 32),Z4926,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1992 37),Z5731,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2776,Z6564,Z2776,Z2776⟩,⟨Z3579,(R Z7171 u71 71),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3645,Z7327,(R u1 Z41 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5059,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5794,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2817,Z6678,Z2817,Z2817⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3852,(R Z7479 u77 77),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5186,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6002,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u121 121),Z6807,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4333,Z7602,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5312,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R Z6168 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3258,(R Z6955 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u85 Z1070 85),Z4789,Z7845,(R u85 Z1070 85)⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6399,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7088 u71 71),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z184,Z3699,Z7367,Z184⟩,⟨(R u74 Z1336 74),Z5080,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2110,Z5824,Z2110,Z2110⟩,⟨Z2839,(R Z6718 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z557,Z3871,Z7499,Z557⟩,⟨(R Z1487 u21 21),Z5224,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2286 112),(R Z6046 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,Z6847,Z3108,Z3108⟩⟩,⟨⟨(R Z907 u50 50),Z4533,Z7690,(R Z907 u50 50)⟩,⟨(R u32 Z1640 32),Z5380,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2460 48),Z6282,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3319,(R Z6988 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u85 Z1122 85),Z4854,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1860 116),Z5649,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2676 116),Z6436,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3503,(R Z7119 u71 71),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3759,(R Z7412 u77 77),(R Z270 u5 5)⟩,⟨Z1380,Z5127,Z1380,Z1380⟩,⟨(R u74 Z2171 74),Z5859,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6741 u71 71),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z3981,Z7534,Z622⟩,⟨(R u32 Z1530 32),Z5257,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6090 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R Z3156 u121 121),(R (R Z6888 u70 70) u71 71),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4693,Z7734,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5417,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z6316 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3352,(R Z7020 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1181,Z4882,Z1181,Z1181⟩,⟨Z1962,Z5701,Z1962,Z1962⟩,⟨(R (R Z2755 u50 50) u53 53),Z6524,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3553,(R Z7144 u71 71),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z365,Z3820,(R Z7446 u77 77),Z365⟩,⟨Z1407,Z5152,Z1407,Z1407⟩,⟨Z2224,Z5951,Z2224,Z2224⟩,⟨Z3005,(R Z6783 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z735,Z4181,Z7581,Z735⟩,⟨Z1570,Z5277,Z1570,Z1570⟩,⟨(R u112 Z2378 112),(R Z6120 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3193,(R Z6931 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z1017,Z4760,Z7780,Z1017⟩,⟨(R (R Z1762 u66 66) u97 97),Z5531,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6358,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3424,(R Z7067 u71 71),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1232 96),Z4941,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨Z2781,Z6575,Z2781,Z2781⟩,⟨Z3595,(R Z7298 u77 77),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3653,Z7349,Z152⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5063,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z5805,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2823,Z6688,Z2823,Z2823⟩⟩,⟨⟨Z512,Z3858,(R Z7484 u77 77),Z512⟩,⟨(R u96 Z1446 96),Z5194,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z6016,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3051 u121 121),Z6816,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4385,Z7614,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5338,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z6242,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,(R Z6961 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4808,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R Z1844 u52 52),Z5597,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2662 116),Z6410,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3456,(R Z7093 u71 71),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3706,Z7394,(R (R Z188 u66 66) u67 67)⟩,⟨Z1340,Z5087,Z1340,Z1340⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5828,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2866 u52 52),(R Z6724 u70 70),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3876,Z7515,(R (R Z562 u67 67) u73 73)⟩,⟨Z1499,Z5230,Z1499,Z1499⟩,⟨Z2305,(R Z6058 u70 70),Z2305,Z2305⟩,⟨(R (R Z3126 u53 53) u57 57),Z6854,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z924,Z4605,Z7696,Z924⟩,⟨(R u96 Z1645 96),Z5393,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6290,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3323,(R Z6996 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u85 Z1130 85),Z4862,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1873 37),Z5671,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2680 116),Z6446,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3510,(R Z7128 u71 71),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z310,Z3763,(R Z7418 u77 77),Z310⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u74 Z2180 74),Z5865,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2987,(R Z6747 u71 71),Z2987,Z2987⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4013,Z7538,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5261,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6098 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,(R (R Z6894 u70 70) u71 71),Z3164,Z3164⟩⟩,⟨⟨(R Z984 u81 81),Z4713,Z7739,(R Z984 u81 81)⟩,⟨Z1725,Z5455,Z1725,Z1725⟩,⟨(R u112 Z2483 112),(R Z6332 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3375,(R Z7030 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1192,Z4900,Z1192,Z1192⟩,⟨(R (R Z1973 u70 70) u101 101),Z5707,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩,⟨Z3560,(R Z7157 u71 71),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z379,Z3824,(R Z7451 u77 77),Z379⟩,⟨Z1411,Z5163,Z1411,Z1411⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6789 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4205,Z7586,Z739⟩,⟨(R u32 Z1575 32),Z5290,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z6132 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3208,(R (R Z6936 u70 70) u77 77),Z3208,Z3208⟩⟩,⟨⟨(R u116 Z1022 116),Z4767,Z7789,(R u116 Z1022 116)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5543,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2556 113),Z6364,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3430,(R (R Z7072 u71 71) u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1241 96),Z4971,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5760,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2785,Z6588,Z2785,Z2785⟩,⟨Z3616,(R Z7306 u77 77),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3663,Z7355,Z157⟩,⟨Z1314,Z5067,Z1314,Z1314⟩,⟨(R u112 Z2076 112),Z5811,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2830,Z6704,Z2830,Z2830⟩⟩,⟨⟨Z531,Z3862,(R Z7488 u77 77),Z531⟩,⟨(R u96 Z1456 96),Z5201,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z6024,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,Z6832,Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4405,Z7623,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5359,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z6254,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6967 u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z4821,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1848,Z5623,Z1848,Z1848⟩,⟨(R u116 Z2668 116),Z6421,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3467,(R Z7098 u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3712,(R Z7401 u77 77),(R Z193 u66 66)⟩,⟨(R u74 Z1347 74),Z5100,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),Z5832,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u116 Z2878 116),(R Z6730 u70 70),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R Z588 u10 10),Z3880,Z7521,(R Z588 u10 10)⟩,⟨(R u85 Z1507 85),Z5239,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u37 Z2313 37),(R Z6066 u70 70),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3139,Z6867,Z3139,Z3139⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4629,Z7702,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5399,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z6296 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3327,(R Z7002 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z1148,Z4868,Z1148,Z1148⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5683,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 Z2718 113),Z6498,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3527,(R Z7134 u71 71),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3769,(R Z7422 u77 77),(R (R Z323 u3 3) u5 5)⟩,⟨Z1397,Z5140,Z1397,Z1397⟩,⟨Z2203,Z5872,Z2203,Z2203⟩,⟨Z2991,Z6768,Z2991,Z2991⟩⟩,⟨⟨Z679,Z4033,Z7551,Z679⟩,⟨(R u96 Z1548 96),Z5265,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z6110 u71 71) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3176,(R (R Z6917 u70 70) u77 77),Z3176,Z3176⟩⟩,⟨⟨Z989,Z4734,Z7752,Z989⟩,⟨(R (R Z1735 u33 33) u50 50),Z5479,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6342 u77 77),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3385,(R Z7055 u71 71),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z1209 32),Z4910,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨Z2771,Z6552,Z2771,Z2771⟩,⟨Z3572,(R Z7167 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3829,(R Z7457 u77 77),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1418 32),Z5168,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,⟨Z3031,Z6793,Z3031,Z3031⟩⟩,⟨⟨Z748,Z4229,Z7592,Z748⟩,⟨(R u32 Z1579 32),Z5298,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z6150 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3228,(R (R Z6942 u70 70) u77 77),Z3228,Z3228⟩⟩,⟨⟨Z1027,Z4774,Z7793,Z1027⟩,⟨Z1796,Z5554,Z1796,Z1796⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6368,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3436,(R (R Z7078 u71 71) u77 77),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1247 96),Z5019,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2029 u71 71) u101 101),Z5772,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2796,Z6600,Z2796,Z2796⟩,⟨Z3620,Z7311,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3641,Z7321,(R u1 Z36 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5056,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),Z5791,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6650,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3847,(R Z7471 u77 77),(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z5183,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,Z5992,Z2239,Z2239⟩,⟨Z3043,Z6802,Z3043,Z3043⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4249,Z7598,(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1600 96),Z5308,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R Z6162 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3248,(R Z6950 u70 70),Z3248,Z3248⟩⟩,⟨⟨(R u116 Z1034 116),Z4780,Z7824,(R u116 Z1034 116)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5564,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3446,(R Z7084 u71 71),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3680,Z7363,(R Z162 u3 3)⟩,⟨(R Z1331 u10 10),Z5072,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5816,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2836,(R Z6715 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z544,Z3868,Z7496,Z544⟩,⟨Z1478,Z5211,Z1478,Z1478⟩,⟨(R u112 Z2279 112),(R Z6040 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u116 Z3092 116),Z6844,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z897,Z4509,Z7630,Z897⟩,⟨(R u32 Z1636 32),Z5374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),Z6274,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6983 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1116 u21 21),Z4848,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1856 116),Z5644,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2673 116),Z6432,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3498,(R Z7105 u71 71),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3724,(R Z7408 u77 77),Z263⟩,⟨Z1374,Z5110,Z1374,Z1374⟩,⟨Z2168,Z5848,Z2168,Z2168⟩,⟨Z2962,(R Z6737 u71 71),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z605 74),Z3885,Z7529,(R u74 Z605 74)⟩,⟨(R u32 Z1521 32),Z5252,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2342 u101 101),(R Z6084 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3152 u121 121),Z6883,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z958 u51 51),Z4673,Z7726,(R Z958 u51 51)⟩,⟨(R u96 Z1654 96),Z5407,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),(R Z6310 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3337,(R Z7008 u70 70),Z3337,Z3337⟩⟩,⟨⟨(R Z1172 u21 21),Z4878,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1931 37),Z5692,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2749,Z6516,Z2749,Z2749⟩,⟨Z3539,(R Z7141 u71 71),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z357,Z3816,(R Z7442 u77 77),Z357⟩,⟨Z1403,Z5145,Z1403,Z1403⟩,⟨Z2214,Z5934,Z2214,Z2214⟩,⟨(R Z2996 u121 121),(R Z6779 u77 77),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4129,Z7566,(R u74 Z716 74)⟩,⟨(R u96 Z1559 96),Z5272,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z6116 u71 71),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3184,(R Z6923 u70 70),Z3184,Z3184⟩⟩,⟨⟨(R Z1014 u52 52),Z4752,Z7768,(R Z1014 u52 52)⟩,⟨(R Z1759 u97 97),Z5508,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6351,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3395,(R Z7064 u71 71),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1219 32),Z4931,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1993 37),Z5733,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2777,Z6566,Z2777,Z2777⟩,⟨Z3589,(R Z7293 u77 77),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3647,Z7331,(R u1 Z42 1)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5060,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z5797,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2818,Z6680,Z2818,Z2818⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3854,(R Z7480 u77 77),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5188,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z6004,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3047 u121 121),Z6808,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4349,Z7603,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5328,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z6234 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3259,(R Z6957 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4791,Z7850,(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1822,Z5582,Z1822,Z1822⟩,⟨(R u116 Z2659 116),Z6400,(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3452,(R Z7090 u71 71),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z185,Z3701,Z7368,Z185⟩,⟨Z1337,Z5081,Z1337,Z1337⟩,⟨(R (R Z2130 u97 97) u121 121),Z5825,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2840,(R Z6720 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3873,Z7500,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1488 u21 21),Z5225,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2287 112),(R Z6048 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,Z6849,Z3109,Z3109⟩⟩,⟨⟨(R Z908 u50 50),Z4569,Z7692,(R Z908 u50 50)⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6284,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3320,(R Z6991 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1125 85),Z4857,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1863 116),Z5652,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2677 116),Z6438,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3505,(R Z7121 u71 71),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3760,(R Z7413 u77 77),(R Z272 u5 5)⟩,⟨Z1381,Z5132,Z1381,Z1381⟩,⟨(R u74 Z2172 74),Z5860,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6743 u71 71),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z3989,Z7535,Z628⟩,⟨(R u32 Z1531 32),Z5258,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6092 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R Z3157 u121 121),(R (R Z6890 u70 70) u71 71),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z967,Z4697,Z7736,Z967⟩,⟨(R u96 Z1658 96),Z5427,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z6322 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3357,(R Z7021 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u85 Z1185 85),Z4885,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1967,Z5703,Z1967,Z1967⟩,⟨(R (R Z2757 u50 50) u53 53),Z6526,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3555,(R Z7153 u71 71),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z372,Z3821,(R Z7448 u77 77),Z372⟩,⟨Z1408,Z5155,Z1408,Z1408⟩,⟨Z2226,(R Z5954 u70 70),Z2226,Z2226⟩,⟨Z3006,(R Z6784 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z736,Z4193,Z7583,Z736⟩,⟨Z1572,Z5280,Z1572,Z1572⟩,⟨(R u112 Z2385 112),(R Z6126 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3194,(R (R Z6932 u70 70) u77 77),Z3194,Z3194⟩⟩,⟨⟨Z1018,Z4763,Z7781,Z1018⟩,⟨(R (R Z1763 u66 66) u97 97),Z5537,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),Z6359,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3425,(R (R Z7068 u71 71) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u96 Z1235 96),Z4947,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,Z5745,Z2009,Z2009⟩,⟨Z2782,Z6576,Z2782,Z2782⟩,⟨Z3613,(R Z7300 u77 77),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3656,Z7350,Z153⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z5807,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2827,Z6692,Z2827,Z2827⟩⟩,⟨⟨Z518,Z3859,(R Z7485 u77 77),Z518⟩,⟨(R u96 Z1450 96),Z5197,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z6018,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,Z6817,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4389,Z7615,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5339,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z6244,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R Z6962 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u85 Z1083 85),Z4816,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1845,Z5600,Z1845,Z1845⟩,⟨(R u116 Z2663 116),Z6412,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3460,(R Z7094 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3707,Z7397,(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1341 74),Z5091,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5829,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u116 Z2867 116),(R Z6726 u70 70),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3877,Z7517,(R (R Z564 u67 67) u73 73)⟩,⟨(R u85 Z1501 85),Z5231,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u37 Z2310 37),(R Z6060 u70 70),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6855,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z927,Z4613,Z7698,Z927⟩,⟨(R u96 Z1646 96),Z5395,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),(R Z6293 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3324,(R Z6997 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z1134,Z4863,Z1134,Z1134⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5678,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u113 Z2708 113),Z6448,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3512,(R Z7130 u71 71),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z320,Z3764,(R Z7419 u77 77),Z320⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R u74 Z2182 74),Z5866,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2988,(R Z6764 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4017,Z7547,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5262,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6100 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3166,(R (R Z6896 u70 70) u71 71),Z3166,Z3166⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4717,Z7740,(R (R Z985 u67 67) u81 81)⟩,⟨Z1727,Z5459,Z1727,Z1727⟩,⟨(R u112 Z2484 112),(R Z6334 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3378,(R Z7032 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R Z1199 u71 71),Z4903,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5712,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩,⟨Z3561,(R Z7163 u71 71),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z398,Z3826,(R Z7452 u77 77),Z398⟩,⟨Z1412,Z5164,Z1412,Z1412⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6790 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4209,Z7587,Z740⟩,⟨(R u32 Z1576 32),Z5291,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z6136 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3210,(R (R Z6937 u70 70) u77 77),Z3210,Z3210⟩⟩,⟨⟨Z1023,Z4768,Z7790,Z1023⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),Z6365,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3432,(R (R Z7073 u71 71) u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5764,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2786,Z6592,Z2786,Z2786⟩,⟨Z3617,Z7307,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3665,Z7357,Z158⟩,⟨Z1316,Z5068,Z1316,Z1316⟩,⟨Z2079,Z5812,Z2079,Z2079⟩,⟨Z2831,Z6708,Z2831,Z2831⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3863,Z7490,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5202,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z6026,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3077 u52 52),Z6838,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4417,Z7624,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z5361,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z6258,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6968 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1095,Z4822,Z1095,Z1095⟩,⟨(R u116 Z1850 116),Z5624,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2669 116),Z6422,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3488,(R Z7100 u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z258,Z3713,(R Z7402 u77 77),Z258⟩,⟨(R u74 Z1350 74),Z5103,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),Z5833,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2890,(R Z6732 u71 71),Z2890,Z2890⟩⟩,⟨⟨Z590,Z3881,Z7522,Z590⟩,⟨(R u85 Z1510 85),Z5242,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2314,(R Z6068 u70 70),Z2314,Z2314⟩,⟨Z3145,Z6868,Z3145,Z3145⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4633,Z7704,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5401,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z6298 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3328,(R Z7004 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z1155,Z4870,Z1155,Z1155⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5684,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6500,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3528,(R Z7135 u71 71),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3771,(R Z7434 u77 77),(R (R Z326 u3 3) u5 5)⟩,⟨Z1398,Z5141,Z1398,Z1398⟩,⟨Z2204,(R Z5879 u70 70),Z2204,Z2204⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨Z680,Z4041,Z7558,Z680⟩,⟨(R u96 Z1549 96),Z5266,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z6112 u71 71) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3179,(R Z6918 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z992,Z4735,Z7753,Z992⟩,⟨(R (R Z1736 u33 33) u50 50),Z5480,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2506 113),(R Z6346 u77 77),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3388,(R Z7057 u71 71),Z3388,Z3388⟩⟩,⟨⟨(R u32 Z1210 32),Z4912,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1981 37),Z5724,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2773,Z6554,Z2773,Z2773⟩,⟨Z3574,(R Z7168 u71 71),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3830,(R Z7459 u77 77),(R Z404 u71 71)⟩,⟨(R u32 Z1419 32),Z5171,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨Z3032,Z6795,Z3032,Z3032⟩⟩,⟨⟨Z749,Z4233,Z7593,Z749⟩,⟨(R u32 Z1580 32),Z5303,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z6152 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3233,(R (R Z6944 u70 70) u77 77),Z3233,Z3233⟩⟩,⟨⟨(R u116 Z1028 116),Z4775,Z7794,(R u116 Z1028 116)⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6374,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3437,(R (R Z7079 u71 71) u77 77),Z3437,Z3437⟩⟩,⟨⟨Z1254,Z5024,Z1254,Z1254⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨Z2797,Z6636,Z2797,Z2797⟩,⟨Z3632,Z7313,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3642,Z7322,(R u1 Z38 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5057,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),Z5792,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6652,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3848,(R Z7472 u77 77),(R u74 Z504 74)⟩,⟨(R u32 Z1430 32),Z5184,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨Z3044,Z6804,Z3044,Z3044⟩⟩,⟨⟨(R Z775 u71 71),Z4281,Z7600,(R Z775 u71 71)⟩,⟨(R u96 Z1601 96),Z5309,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z6164 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3250,(R Z6952 u70 70),Z3250,Z3250⟩⟩,⟨⟨(R u116 Z1035 116),Z4782,Z7829,(R u116 Z1035 116)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5565,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),Z6397,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3447,(R Z7085 u71 71),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3686,Z7365,(R Z164 u3 3)⟩,⟨(R Z1333 u10 10),Z5076,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5819,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2837,(R (R Z6716 u70 70) u77 77),Z2837,Z2837⟩⟩,⟨⟨Z545,Z3869,Z7497,Z545⟩,⟨Z1482,Z5213,Z1482,Z1482⟩,⟨(R u112 Z2280 112),(R (R Z6042 u70 70) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,Z6845,Z3101,Z3101⟩⟩,⟨⟨Z904,Z4517,Z7631,Z904⟩,⟨(R u32 Z1638 32),Z5376,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2457 48),Z6276,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3317,(R Z6985 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R Z1117 u21 21),Z4850,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u116 Z1858 116),Z5645,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2674 116),Z6433,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3500,(R Z7106 u71 71),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3756,(R Z7409 u77 77),Z267⟩,⟨Z1375,Z5113,Z1375,Z1375⟩,⟨(R u74 Z2169 74),Z5849,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2965,(R Z6738 u71 71),Z2965,Z2965⟩⟩,⟨⟨Z616,Z3886,Z7530,Z616⟩,⟨(R u32 Z1522 32),Z5253,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6086 u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R Z3153 u121 121),(R (R Z6885 u70 70) u71 71),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4677,Z7729,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5413,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R Z6312 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3339,(R Z7017 u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u85 Z1175 85),Z4879,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1934 37),Z5697,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2750,Z6518,Z2750,Z2750⟩,⟨Z3540,(R Z7142 u71 71),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z359,Z3817,(R Z7443 u77 77),Z359⟩,⟨Z1405,Z5146,Z1405,Z1405⟩,⟨Z2217,Z5942,Z2217,Z2217⟩,⟨(R Z2997 u121 121),(R Z6780 u77 77),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4153,Z7578,(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1560 96),Z5273,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6118 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3189,(R Z6927 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R Z1015 u52 52),Z4757,Z7777,(R Z1015 u52 52)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5513,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6352,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3397,(R Z7065 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1221 32),Z4932,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨Z2778,Z6568,Z2778,Z2778⟩,⟨Z3591,(R Z7294 u77 77),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3649,Z7343,(R u1 Z45 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5061,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z5801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2821,Z6684,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3855,(R Z7481 u77 77),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z6012,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3048 u121 121),Z6811,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4353,Z7604,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5330,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),Z6238,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,(R Z6958 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4794,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z1839 u52 52),Z5583,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2660 116),Z6406,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3454,(R Z7091 u71 71),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z186,Z3703,Z7369,Z186⟩,⟨Z1338,Z5083,Z1338,Z1338⟩,⟨(R (R Z2131 u73 73) u97 97),Z5826,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2864,(R Z6721 u70 70),Z2864,Z2864⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3874,Z7512,(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1490 u21 21),Z5226,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,(R Z6050 u70 70),Z2295,Z2295⟩,⟨Z3115,Z6851,Z3115,Z3115⟩⟩,⟨⟨Z920,Z4589,Z7693,Z920⟩,⟨(R u96 Z1643 96),Z5390,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z6286,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3321,(R Z6992 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u85 Z1126 85),Z4858,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1864 116),Z5658,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2678 116),Z6440,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3506,(R Z7124 u71 71),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z308,Z3761,(R Z7414 u77 77),Z308⟩,⟨Z1382,Z5133,Z1382,Z1382⟩,⟨(R u74 Z2177 74),Z5862,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2984,(R Z6744 u71 71),Z2984,Z2984⟩⟩,⟨⟨Z634,Z3993,Z7536,Z634⟩,⟨(R u32 Z1532 32),Z5259,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6094 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3158,(R (R Z6891 u70 70) u71 71),Z3158,Z3158⟩⟩,⟨⟨Z980,Z4701,Z7737,Z980⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R u112 Z2481 112),(R Z6324 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3359,(R Z7027 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u85 Z1187 85),Z4887,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1971 u101 101),Z5704,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6528,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3557,(R Z7154 u71 71),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z377,Z3822,(R Z7449 u77 77),Z377⟩,⟨Z1409,Z5157,Z1409,Z1409⟩,⟨Z2227,(R Z5956 u70 70),Z2227,Z2227⟩,⟨Z3009,(R Z6786 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z737,Z4197,Z7584,Z737⟩,⟨(R u32 Z1573 32),Z5287,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),(R Z6128 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3206,(R (R Z6933 u70 70) u77 77),Z3206,Z3206⟩⟩,⟨⟨(R u116 Z1019 116),Z4764,Z7787,(R u116 Z1019 116)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6360,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,(R (R Z7069 u71 71) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1236 96),Z4948,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,Z5746,Z2020,Z2020⟩,⟨Z2783,Z6582,Z2783,Z2783⟩,⟨Z3614,(R Z7302 u77 77),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3658,Z7352,Z154⟩,⟨Z1311,Z5065,Z1311,Z1311⟩,⟨(R u112 Z2071 112),Z5809,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2828,Z6696,Z2828,Z2828⟩⟩,⟨⟨Z519,Z3860,(R Z7486 u77 77),Z519⟩,⟨(R u96 Z1451 96),Z5198,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z6020,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,Z6829,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4397,Z7616,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5353,Z1624,Z1624⟩,⟨(R u112 Z2432 112),Z6250,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6964 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z4817,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨Z1846,Z5603,Z1846,Z1846⟩,⟨(R u116 Z2664 116),Z6414,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3462,(R Z7096 u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3708,(R Z7398 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨Z2869,(R Z6727 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z565,Z3878,Z7518,Z565⟩,⟨(R u85 Z1503 85),Z5233,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2311,(R Z6062 u70 70),Z2311,Z2311⟩,⟨(R (R Z3131 u53 53) u57 57),Z6864,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4617,Z7700,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5396,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2468 48),(R Z6294 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3325,(R Z6999 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z1139,Z4864,Z1139,Z1139⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5679,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u113 Z2712 113),Z6494,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3514,(R Z7132 u71 71),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3765,(R Z7420 u77 77),(R (R Z321 u3 3) u5 5)⟩,⟨Z1390,Z5138,Z1390,Z1390⟩,⟨Z2183,Z5870,Z2183,Z2183⟩,⟨Z2989,Z6765,Z2989,Z2989⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4025,Z7548,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5263,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z6106 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,(R (R Z6897 u70 70) u71 71),Z3167,Z3167⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4729,Z7749,(R (R Z986 u67 67) u81 81)⟩,⟨Z1730,Z5473,Z1730,Z1730⟩,⟨(R u112 Z2485 112),(R Z6336 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3380,(R Z7033 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R (R Z1975 u70 70) u101 101),Z5717,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2769,Z6544,Z2769,Z2769⟩,⟨Z3564,(R Z7164 u71 71),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3827,(R Z7454 u77 77),(R (R Z400 u70 70) u71 71)⟩,⟨Z1413,Z5165,Z1413,Z1413⟩,⟨Z2231,(R Z5970 u77 77),Z2231,Z2231⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6791 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z4217,Z7588,Z743⟩,⟨(R u32 Z1577 32),Z5293,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R Z6142 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,(R (R Z6939 u70 70) u77 77),Z3211,Z3211⟩⟩,⟨⟨(R u116 Z1024 116),Z4769,Z7791,(R u116 Z1024 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5549,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3433,(R (R Z7075 u71 71) u77 77),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1244 96),Z5003,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5766,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2787,Z6596,Z2787,Z2787⟩,⟨Z3618,Z7309,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3666,Z7359,Z159⟩,⟨(R Z1328 u10 10),Z5069,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨Z2833,Z6710,Z2833,Z2833⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3864,Z7491,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5203,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3078 u52 52),Z6839,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4449,Z7626,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1630 32),Z5362,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2436 112),Z6260,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6969 u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1113,Z4839,Z1113,Z1113⟩,⟨Z1851,Z5627,Z1851,Z1851⟩,⟨(R u116 Z2670 116),Z6423,(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3489,(R Z7102 u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z259,Z3715,(R Z7404 u77 77),Z259⟩,⟨(R u74 Z1353 74),Z5104,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2164,Z5836,Z2164,Z2164⟩,⟨Z2946,(R (R Z6733 u71 71) u77 77),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u10 10),Z3882,Z7524,(R Z591 u10 10)⟩,⟨(R Z1515 u77 77),Z5247,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u37 Z2315 37),(R Z6074 u70 70),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3146,Z6877,Z3146,Z3146⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4637,Z7713,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5402,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z6300 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3331,(R Z7005 u70 70),Z3331,Z3331⟩⟩,⟨⟨Z1167,Z4871,Z1167,Z1167⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6506,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3534,(R Z7136 u71 71),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z353,Z3773,(R Z7435 u77 77),Z353⟩,⟨Z1400,Z5142,Z1400,Z1400⟩,⟨Z2205,(R Z5883 u71 71),Z2205,Z2205⟩,⟨(R Z2993 u121 121),Z6770,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4045,Z7560,(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5267,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z6113 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3180,(R Z6919 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z1010,Z4740,Z7760,Z1010⟩,⟨(R (R Z1737 u33 33) u50 50),Z5483,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R Z6348 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R Z7058 u71 71),Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1215 32),Z4916,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1989 37),Z5727,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2774,Z6556,Z2774,Z2774⟩,⟨Z3575,(R Z7169 u71 71),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3831,(R Z7460 u77 77),(R Z405 u70 70)⟩,⟨(R u32 Z1420 32),Z5173,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨Z3034,Z6796,Z3034,Z3034⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4237,Z7594,(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1581 32),Z5304,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R Z6156 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3234,(R Z6946 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1029,Z4776,Z7795,Z1029⟩,⟨Z1808,Z5560,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6384,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3439,(R (R Z7080 u71 71) u77 77),Z3439,Z3439⟩⟩,⟨⟨Z1255,Z5027,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z5785,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,Z6640,Z2807,Z2807⟩,⟨Z3633,Z7316,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36614 ok36614)

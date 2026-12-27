import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s42846 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 693636814174634006) (lf 1138821)) (node (lf 99517413499013) (lf 1116994973108994106) (lf 99517413499013) (lf 99517413499013)) (node (lf 181425459019851) (lf 9372026940224896368670) (lf 181425459019851) (lf 181425459019851)) (node (lf 778329) (lf 17248993398) (lf 778329) (lf 778329))) (node (node (lf 112710479093899) (lf 3219847) (lf 130852219371546) (lf 112710479093899)) (node (lf 8855234388183685070992) (lf 8043465042451602014224) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092016033906830) (lf 8043681238323460374586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 738665108095533064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 1134996726496591896) (lf 7748542328248197529636) (lf 46731190542357)) (node (lf 104466222637210) (lf 6862945483724127797272) (lf 104466222637210) (lf 104466222637210)) (node (lf 1098999269854716100) (lf 693631310643806220) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050111280234678) (lf 130851279847436) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043492070650799079562) (lf 837764099630121004) (lf 135247849472042) (lf 8043492070650799079562)) (node (lf 1548465) (lf 9371765730346996776988) (lf 1548465) (lf 1548465)) (node (lf 50033349713947) (lf 17248206870) (lf 50033349713947) (lf 50033349713947)) (node (lf 3358983) (lf 10066509844) (lf 3358983) (lf 3358983)))) (node (node (node (lf 882795696314450053) (lf 3457357) (lf 135249997512726) (lf 882795696314450053)) (node (lf 12416524425) (lf 1117004868713644108) (lf 12416524425) (lf 12416524425)) (node (lf 12249052440094493458444) (lf 9372080991117006307372) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2105565) (lf 134151224066098) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3473791) (lf 1098962979258777626) (lf 1171471)) (node (lf 134702859460773) (lf 7822131135164449013776) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 9372026963314640552008) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 738665109035188232) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 100615582834835) (lf 981874339434151964) (lf 13288128554) (lf 100615582834835)) (node (lf 8389107741) (lf 6715425574329711493144) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 1107974028415385612) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 1098956382188765198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736230924) (lf 927848737299611694) (lf 891820483057057842) (lf 85837127663781805736230924)) (node (lf 5167980613) (lf 8855419025868775440412) (lf 5167980613) (lf 5167980613)) (node (lf 999920078253801626) (lf 882794047985975322) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375385) (lf 11006148628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 84122371432581) (lf 3359067) (lf 9002893895968383074326) (lf 84122371432581)) (node (lf 846773498580074636) (lf 1117009266760155220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 9298086850338686091310) (lf 14832738445) (lf 14832738445)) (node (lf 565285) (lf 108862456676422) (lf 565285) (lf 565285))) (node (node (lf 783713206245908618) (lf 918823943845543952) (lf 11006263332) (lf 783713206245908618)) (node (lf 135252279746710) (lf 9371864802941729341456) (lf 135252279746710) (lf 135252279746710)) (node (lf 133605361361107) (lf 9372026973210245202010) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 9127804936) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107194376) (lf 900827138461597726) (lf 111063828348996) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 9371909843336049639448) (lf 4228309039) (lf 4228309039)) (node (lf 5973401685) (lf 141296774627342) (lf 5973401685) (lf 5973401685)) (node (lf 16980353213) (lf 8781388847497343172622) (lf 16980353213) (lf 16980353213))) (node (node (lf 86441664369572614550798358) (lf 927840490224205876) (lf 115456908869682) (lf 86441664369572614550798358)) (node (lf 5839118407) (lf 7379472335485979164702) (lf 5839118407) (lf 5839118407)) (node (lf 16980353243) (lf 882795697723179044) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 15972810772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624254603) (lf 3441009) (lf 90170288537626) (lf 13624254603)) (node (lf 3288703017) (lf 1144046259834699888) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 9372026952319524274228) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772262573) (lf 134151224115316) (lf 15772262573) (lf 15772262573))) (node (node (lf 114908697059469) (lf 878296495538143256) (lf 891802890870865956) (lf 114908697059469)) (node (lf 12416639129) (lf 9371648634557661675544) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045589) (lf 88519813251080) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440148023) (lf 7305586270103599759372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270064576834289691) (lf 810740302842593320) (lf 13556990026) (lf 1270064576834289691)) (node (lf 9371806279240076607646) (lf 9150296715071022415900) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564368537) (lf 111055640731668) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 78073513197582) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 963877534855512118) (lf 9076870056433054236754) (lf 1318945)) (node (lf 114912455614601) (lf 7600869293167915466782) (lf 114912455614601) (lf 114912455614601)) (node (lf 6376054815) (lf 409633) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 8187691028) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7453223278585886048278) (lf 1204363)) (node (lf 810740302977712260) (lf 927851485340483656) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410282221707) (lf 8043618178033072422952) (lf 120410282221707) (lf 120410282221707)) (node (lf 761889) (lf 17247387690) (lf 761889) (lf 761889))) (node (node (lf 112710479126669) (lf 3342715) (lf 84665751126042) (lf 112710479126669)) (node (lf 168229171806259) (lf 6862891436130552741904) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 9371864826031473524794) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 1098953083653881864) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039680132481045) (lf 756694358065217564) (lf 909817292870205476) (lf 1243039680132481045)) (node (lf 12617998490) (lf 7527046284777389129752) (lf 12617998490) (lf 12617998490)) (node (lf 65426781003799) (lf 1157515273583230988) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070710259286072) (lf 76969169731596) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043618172539877081226) (lf 954857689941966892) (lf 945864778902454314) (lf 8043618172539877081226)) (node (lf 1515681) (lf 8043618171436002656284) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357961242) (lf 945844442500841494) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 945838390622994452) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188431) (lf 3162451) (lf 909809593067323414) (lf 188431)) (node (lf 163831125213227) (lf 963883580894396494) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082829) (lf 6863008546213539004462) (lf 114912724082829) (lf 114912724082829)) (node (lf 1777825) (lf 17247977522) (lf 1777825) (lf 1777825))) (node (node (lf 5301854223) (lf 878285499884830736) (lf 7748515301152875118618) (lf 5301854223)) (node (lf 134152768102564) (lf 6862963493724590800912) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027399313) (lf 9371927886321861476428) (lf 14027399313) (lf 14027399313)) (node (lf 16175194321) (lf 9002749773083725561864) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782161559) (lf 1144003926019784732) (lf 16375513130) (lf 118209782161559)) (node (lf 16980091067) (lf 7896026202248525037592) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164759) (lf 725164211931660302) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946306041455445753914) (lf 7453160223793056235534) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 846764701413228684) (lf 963877534318641198) (lf 107760327360562) (lf 846764701413228684)) (node (lf 117111747322053) (lf 9372026939125384740892) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869909) (lf 1157540563290570778) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 891802890870751252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187370117) (lf 3408225) (lf 7748542320551616135190) (lf 110511187370117)) (node (lf 131403519221903) (lf 1080981569252753494) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 9371927869829187059758) (lf 61028197556295) (lf 61028197556295)) (node (lf 16711753897) (lf 1157559258209747018) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837191354310794) (lf 963877532305375248) (lf 115459727441956) (lf 927837191354310794)) (node (lf 3825655861) (lf 5829873772398985314328) (lf 3825655861) (lf 3825655861)) (node (lf 120410953375891) (lf 9372081032898448162936) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 1107960283043086344) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 828750302635278472) (lf 954852741804097566) (lf 135253084520516) (lf 828750302635278472)) (node (lf 8523341871) (lf 6198817663272125448220) (lf 8523341871) (lf 8523341871)) (node (lf 5973385289) (lf 90162369667092) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634747966) (lf 107761669537806) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014032031895) (lf 981883685752750132) (lf 7748524331441874059332) (lf 105014032031895)) (node (lf 113263121064130) (lf 7895981169550786134046) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832803997) (lf 1157536165915082788) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 3355787284) (lf 3424553) (lf 3424553)))) (node (node (node (lf 909811796654784651) (lf 3539313) (lf 7453223280784909303834) (lf 909811796654784651)) (node (lf 7583703081) (lf 1144052856904466556) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 9371783759039157452854) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980222125) (lf 76974940848136) (lf 16980222125) (lf 16980222125))) (node (node (lf 97316510998665) (lf 819744752580083736) (lf 1098968476816916516) (lf 97316510998665)) (node (lf 16711622837) (lf 6641539518842936737816) (lf 16711622837) (lf 16711622837)) (node (lf 119311307530437) (lf 945844441561317384) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672243) (lf 693631316616495116) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120407194837147) (lf 918826693899681832) (lf 14093860946) (lf 120407194837147)) (node (lf 499745) (lf 7379454319987958022172) (lf 499745) (lf 499745)) (node (lf 9150562459341049888920) (lf 141301337702420) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056881) (lf 1098956382189010958) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 1135007172595253302) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 7527109338470707314718) (lf 14027399365) (lf 14027399365)) (node (lf 14967070935) (lf 13153894433) (lf 14967070935) (lf 14967070935)) (node (lf 3277107) (lf 108859839004692) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 10066673686) (lf 1597587)) (node (lf 1333096279248805896) (lf 1080973872671359048) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8634004080183119200394) (lf 9371765739143089799212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 106390194915959185433296928) (lf 134151224066090) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835717) (lf 3441021) (lf 945840589646413850) (lf 112711552835717)) (node (lf 64325524299827) (lf 6198817656675055681552) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 9371900854828492554298) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374734) (lf 675614714251886600) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47830836387863) (lf 819744752848519196) (lf 945846089889234980) (lf 47830836387863)) (node (lf 4094124077) (lf 8043555118842196099096) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215052822) (lf 88520081686540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130777) (lf 1098955282677383180) (lf 16712130777) (lf 16712130777))) (node (node (lf 51129237069845) (lf 1135001675037114412) (lf 111058862293034) (lf 51129237069845)) (node (lf 2105505) (lf 9371783744745506291740) (lf 2105505) (lf 2105505)) (node (lf 121510733373595) (lf 738675003700289562) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440913) (lf 738675003700232212) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3293523) (lf 82471559708694) (lf 1122313)) (node (lf 24741897609229) (lf 1117005968225271886) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 7600896323561772761134) (lf 14832738507) (lf 14832738507)) (node (lf 1990891) (lf 1098986069003108385) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 756694357259911184) (lf 9002920919765170602010) (lf 113809185431691)) (node (lf 65424633258007) (lf 7527109330774125920272) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618231379) (lf 9372026966613175435342) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 9127215112) (lf 16443662547) (lf 16443662547))) (node (node (lf 819742003801809042) (lf 878296495940796446) (lf 13288128562) (lf 819742003801809042)) (node (lf 12684992669) (lf 7600896311467144855576) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 17248141326) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 693632411296284686) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224588) (lf 1080971124630487086) (lf 1098987168514752562) (lf 990895282853224588)) (node (lf 954875284611965122) (lf 6862945487022662680606) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241820749) (lf 141297579933722) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 1098968476816801812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 9002956946363166375958) (lf 110512261243017)) (node (lf 130853696299150) (lf 1144031964036055126) (lf 130853696299150) (lf 130853696299150)) (node (lf 100948774286038799349235726) (lf 9372062977818008420398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16644636840) (lf 1098993768604794962) (lf 16644636840) (lf 16644636840))) (node (node (lf 26939175854089) (lf 1134996725959720976) (lf 11006853156) (lf 26939175854089)) (node (lf 3825639465) (lf 6862891440528599253016) (lf 3825639465) (lf 3825639465)) (node (lf 8929188018558074372242) (lf 141296371138568) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863572) (lf 1107960283312078856) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972878685320454280) (lf 981874339568369694) (lf 130855172161606) (lf 972878685320454280)) (node (lf 12819325087) (lf 6862900449926877265948) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 17247322132) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388959) (lf 130851414065166) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365592731) (lf 1144013272338382900) (lf 909834885056249924) (lf 122608365592731)) (node (lf 40136939708425) (lf 6641611579735509680158) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298154428528259072156) (lf 1098968479837356068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244331) (lf 134148203560980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42334217707533) (lf 3375481) (lf 9076536759274302636058) (lf 42334217707533)) (node (lf 11879702673) (lf 6346364587667236257808) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 7896161326730020814902) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554170245292) (lf 78074452492296) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 7674638256168252850316) (lf 918823944382414872) (lf 7748515306650433257508) (lf 7674638256168252850316)) (node (lf 1531963) (lf 7600770210677578252312) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 1107974028146950152) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 7231862344203410636812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603019) (lf 981877088682983464) (lf 135256305746036) (lf 120407060603019)) (node (lf 401441) (lf 9297933718055750565916) (lf 401441) (lf 401441)) (node (lf 51133398212635) (lf 141303619682324) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105585) (lf 8781541969884674048014) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 918836589504331834) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 9150422816960100646942) (lf 14027399305) (lf 14027399305)) (node (lf 14967038159) (lf 13288874054) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 1098993765584617492) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13221568645) (lf 3293515) (lf 111060741341206) (lf 13221568645)) (node (lf 101716168319113) (lf 954875282128011340) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 9298140892434703007788) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105567) (lf 107762944606258) (lf 2105567) (lf 2105567))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 882790193923768346) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 6862900443329807499280) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 9298140900131284402234) (lf 14027448525) (lf 14027448525)) (node (lf 1144045712696787118) (lf 9076473698983914684424) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838725143) (lf 918823944650850332) (lf 1098968477220110372) (lf 5838725143)) (node (lf 4094074909) (lf 7379481339386699038744) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 1157536164304470028) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 9529622542) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85835946946058649289785356) (lf 837765199141748782) (lf 1108016358136594474) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 141297579278362) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 882790193923571732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 1098960780235522070) (lf 22541666230281)) (node (lf 11879686285) (lf 963886881576763476) (lf 11879686285) (lf 11879686285)) (node (lf 14027432077) (lf 9150422825756193669166) (lf 14027432077) (lf 14027432077)) (node (lf 1990819) (lf 107762945048644) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 810737552788455440) (lf 9076870025646728658970) (lf 96217938911371)) (node (lf 135802505322647) (lf 7822320286348798918672) (lf 135802505322647) (lf 135802505322647)) (node (lf 185823505596499) (lf 9372081013107238862932) (lf 185823505596499) (lf 185823505596499)) (node (lf 8389599349) (lf 115457848393736) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 819744752982736926) (lf 16375513138) (lf 1253401)) (node (lf 4228341815) (lf 9371783742546483036184) (lf 4228341815) (lf 4228341815)) (node (lf 9076770979996205891734) (lf 909815644944941070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025498824769596) (lf 693632416128122894) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915343) (lf 819754099167117364) (lf 1071967769371164722) (lf 52228882915343)) (node (lf 954875284410613892) (lf 8043537107742221467678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6241755165) (lf 141298250367012) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 13153894420) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900812294652502148) (lf 3309935) (lf 1071939182874443798) (lf 900812294652502148)) (node (lf 3288719405) (lf 1135026963804553306) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 7822257255745224917044) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 141301338030162) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 734173610880778264) (lf 1071946878649974820) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 7895909108658213191704) (lf 8120639529) (lf 8120639529)) (node (lf 64327135158341) (lf 1157515273314795528) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 9395404812) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 1134996726899245086) (lf 115462277578826) (lf 50031738724379)) (node (lf 17114325175) (lf 7822131141761518780444) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 107762944606228) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708850118846) (lf 78068681359374) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8191075032088930599054) (lf 927841589735833654) (lf 909835984567877702) (lf 8191075032088930599054)) (node (lf 119310502125765) (lf 7822203200455068467230) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604059) (lf 141298251022372) (lf 8523604059) (lf 8523604059)) (node (lf 3391789) (lf 111055640870932) (lf 3391789) (lf 3391789)))) (node (node (node (lf 86321394720907) (lf 3473785) (lf 107762474844186) (lf 86321394720907)) (node (lf 16174686381) (lf 7379382255796850196496) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 9298140897932261146678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 7453124191697502322696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 8781541981979301953572) (lf 14161207443)) (node (lf 32439015923739) (lf 8855148807692109463576) (lf 32439015923739) (lf 32439015923739)) (node (lf 990910679573217476) (lf 141296639574028) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822294) (lf 107761535320076) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008776331) (lf 1144006675268616232) (lf 108856349179946) (lf 102815008776331)) (node (lf 1564849) (lf 8043591149838238384156) (lf 1564849) (lf 1564849)) (node (lf 52232909905947) (lf 1157509776696098838) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 9002956941965119864846) (lf 3449251) (lf 3449251))) (node (node (lf 3557105701) (lf 963877535123947578) (lf 3557105701) (lf 3557105701)) (node (lf 50033081294923) (lf 8855419026968287068190) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 14094180434) (lf 14966972575) (lf 14966972575)) (node (lf 3440961) (lf 84672461881366) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1204357) (lf 3178821) (lf 90170020102166) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1135009371618508858) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 120410416455883) (lf 9372080983420424912926) (lf 120410416455883) (lf 120410416455883)) (node (lf 778321) (lf 1319034) (lf 778321) (lf 778321))) (node (node (lf 112711552835723) (lf 3244411) (lf 134150754304026) (lf 112711552835723)) (node (lf 32439284441139) (lf 9297843639466133225488) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 7822338323837052616762) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 9126969352) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 8781559996377811468324) (lf 46732801155093)) (node (lf 12752224443) (lf 7379454317788934766616) (lf 12752224443) (lf 12752224443)) (node (lf 1761367) (lf 725164211797442572) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 134149814779916) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263826) (lf 900814494413422636) (lf 945863679390810154) (lf 8043618172539944263826)) (node (lf 1548449) (lf 7527109337371195686940) (lf 1548449) (lf 1548449)) (node (lf 67626072694811) (lf 882787994900373526) (lf 67626072694811) (lf 67626072694811)) (node (lf 3383707) (lf 82466727706644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122889) (lf 3490125) (lf 10067329046) (lf 122889)) (node (lf 828759099802157192) (lf 1135019267223158860) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12249052440094493409292) (lf 6862999539014284247086) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1810593) (lf 141303619682354) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3506559) (lf 1107970178647736346) (lf 25840603766799)) (node (lf 103366442524836) (lf 7895918111459421437968) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948557) (lf 9372081006510169096264) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200477232) (lf 7231862342004387381256) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118207768879251) (lf 981891931620196380) (lf 13556596778) (lf 118207768879251)) (node (lf 12685107381) (lf 6862999526919656341528) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 88520082276364) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 5682272792713718054926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103914386186381) (lf 954858789453594670) (lf 909834881834975282) (lf 103914386186381)) (node (lf 5704851525) (lf 9150566931048665137180) (lf 5704851525) (lf 5704851525)) (node (lf 990912328639266970) (lf 891801247240732698) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408153) (lf 90162772344852) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 9076680872263355498518) (lf 92918464454789)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9371873826633658515502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712081609) (lf 945866977925742625) (lf 16712081609) (lf 16712081609))) (node (node (lf 927828394321764490) (lf 927831143100301328) (lf 107763145932836) (lf 927828394321764490)) (node (lf 1107989974287310998) (lf 9372026932528314974224) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 120410819158163) (lf 9372081016405773746266) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566517) (lf 1107960283043020808) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 918823944785068062) (lf 115461874925636) (lf 101715094462601)) (node (lf 4228309023) (lf 9372026936926361485336) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 141297310679060) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609204125884) (lf 9002749776382260445198) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614550798350) (lf 954862087988478004) (lf 1099009158747635762) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 7527046288075924013086) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 1157532867380150308) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 16375513108) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403045515) (lf 3457393) (lf 738675004102967322) (lf 10403045515)) (node (lf 3288702993) (lf 1135043456478969976) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 9372080995515052818484) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517069) (lf 141303619731572) (lf 16980517069) (lf 16980517069))) (node (node (lf 97316511015049) (lf 783715955561054232) (lf 909817289648783396) (lf 97316511015049)) (node (lf 16711622839) (lf 6198817661073102192664) (lf 16711622839) (lf 16711622839)) (node (lf 64327135043605) (lf 141296371384328) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 9076473701182937939980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769747) (lf 819747502097350696) (lf 130855977467986) (lf 87421711769747)) (node (lf 516157) (lf 9297870667660967264284) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 111061479538708) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 891790796242960398) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 981884785264377910) (lf 9076897093423981297774) (lf 270367)) (node (lf 14564270279) (lf 7896017198347805163550) (lf 14564270279) (lf 14564270279)) (node (lf 8523604047) (lf 1318962) (lf 8523604047) (lf 8523604047)) (node (lf 3522863) (lf 1071964470836232212) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 8781388851895389683734) (lf 1335435)) (node (lf 810742502000967812) (lf 954873083104755784) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314800843) (lf 9372026945722454507560) (lf 129207314800843) (lf 129207314800843)) (node (lf 729169) (lf 107762944606250) (lf 729169) (lf 729169))) (node (node (lf 112711552868493) (lf 3375485) (lf 882790193923702810) (lf 112711552868493)) (node (lf 1482805) (lf 7379400270195359711248) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 8855364999165921312826) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 6051207670890045292552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1243039680132513813) (lf 774708756574732316) (lf 8781596025174830497828) (lf 1243039680132513813)) (node (lf 12752216218) (lf 7600833261072361553944) (lf 12752216218) (lf 12752216218)) (node (lf 65427317907479) (lf 10805673996) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710125068344) (lf 891789696731267084) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1286173) (lf 963864889196724268) (lf 108859839004714) (lf 1286173)) (node (lf 2105529) (lf 8855274910680699322396) (lf 2105529) (lf 2105529)) (node (lf 104576584825608357357895706) (lf 1157559254720086038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 1071939182068416532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581647) (lf 3195219) (lf 1071939182068580374) (lf 581647)) (node (lf 163831125229611) (lf 963883583041880142) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849541) (lf 7600878309163263246382) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105553) (lf 891820483057057825) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 734172510832263184) (lf 9076680874462378754074) (lf 43433863667727)) (node (lf 134153036538020) (lf 6862972500923845558288) (lf 134153036538020) (lf 134153036538020)) (node (lf 16174948497) (lf 9372026965513663807564) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 9076536749378697986056) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985488019) (lf 756694358199435294) (lf 16509747242) (lf 100615985488019)) (node (lf 12685058221) (lf 9371765728147973521432) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068487) (lf 1157509776159227918) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122097210) (lf 9076473702282449567758) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990879889489084556) (lf 981880387217866798) (lf 909835981346619442) (lf 990879889489084556)) (node (lf 112713432342661) (lf 9372062967922403770396) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869901) (lf 1098966830100152346) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 909817289648668692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 9002920917566147346454) (lf 92919001391241)) (node (lf 131404458745999) (lf 1080981571400237142) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 9150666020136072118318) (lf 43435743043599) (lf 43435743043599)) (node (lf 16644964552) (lf 111061479931978) (lf 16644964552) (lf 16644964552))) (node (node (lf 1187857) (lf 981874338628845584) (lf 130852890460196) (lf 1187857)) (node (lf 3825655849) (lf 6346382606463792283672) (lf 3825655849) (lf 3825655849)) (node (lf 133605092909203) (lf 725156514947497992) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028021) (lf 891787501197901832) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972865490711134344) (lf 954870333990141982) (lf 13154336836) (lf 972865490711134344)) (node (lf 8523341855) (lf 6346391615862070296604) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 90170758299668) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 108861181181966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076311) (lf 1080962877555081268) (lf 8781541999571487998020) (lf 122606218076311)) (node (lf 117661167575234) (lf 8043555122140730982430) (lf 117661167575234) (lf 117661167575234)) (node (lf 16980353229) (lf 945846087204503585) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 107756703268884) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3211639) (lf 7748371185964799000602) (lf 1155085)) (node (lf 7583703057) (lf 5756068777307456864272) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9371846809433940754486) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554573144268) (lf 7305541231908302716936) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 114908697043081) (lf 837759151089598488) (lf 1107975676205875236) (lf 114908697043081)) (node (lf 12416524441) (lf 6862900447727854010392) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771155) (lf 1157540562082611208) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538391) (lf 90169349013516) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102814874558611) (lf 927833893154439208) (lf 134156391448686) (lf 102814874558611)) (node (lf 466993) (lf 8043537106642709839900) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 141303216979988) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 7453367389375915655182) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 1144014371850010678) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 7822257243650597011486) (lf 114912455598217) (lf 114912455598217)) (node (lf 14967070927) (lf 13154656324) (lf 14967070927) (lf 14967070927)) (node (lf 3309875) (lf 945866977925742612) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 873787397950750852) (lf 3162443) (lf 10066739222) (lf 873787397950750852)) (node (lf 10920724719606218129416) (lf 1117002669690388552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058123378647646346) (lf 7527109346167288709164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1827037) (lf 141303619682346) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3473789) (lf 1071941381091835930) (lf 112711552966797)) (node (lf 29140480991253) (lf 6346391609265000529936) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 9371909862027747311674) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374702) (lf 7305586267904576503816) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 9003083054849314373668) (lf 3691192343)) (node (lf 4094124061) (lf 9150359763266782461976) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 882782497342234636) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130745) (lf 76974001635340) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025421) (lf 1144008874291871788) (lf 1098993765584617514) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 7822338307344378200092) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245066955) (lf 738678859909857306) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 10334978068) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3342675) (lf 891795194289471510) (lf 1677860873)) (node (lf 11068316686594672508940) (lf 1135020366734786638) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793849485) (lf 7822257252446690033710) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925315) (lf 1098986072023400516) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 774708755769425936) (lf 909811795312066586) (lf 96217938927759)) (node (lf 11437260579666835947542) (lf 7822257235954015617040) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1522266157846528083) (lf 9372081009808703979598) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191877664914) (lf 783715955963707422) (lf 13556596786) (lf 963857191877664914)) (node (lf 16980091053) (lf 7822257240352062128152) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571270) (lf 88520215838734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619388) (lf 7305604285601620901902) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 1116988376039227438) (lf 1107994367903711282) (lf 1302559)) (node (lf 7822338331541218279556) (lf 7379454321087469649950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369941) (lf 11006148641) (lf 8389369941) (lf 8389369941)) (node (lf 3326235) (lf 90168141053972) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756688309946753156) (lf 3539297) (lf 9076743922658138800150) (lf 756688309946753156)) (node (lf 1071961176731410574) (lf 1144031966183538774) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 9372080992216517935150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355549610152) (lf 1108000967859552338) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 44531361882121) (lf 1144003925214478352) (lf 90163309264932) (lf 44531361882121)) (node (lf 3825639449) (lf 7379400274593406222360) (lf 3825639449) (lf 3825639449)) (node (lf 8929206032956583854226) (lf 725162012505718792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863540) (lf 6051171644292049518604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 981891931754414110) (lf 134153707094086) (lf 1269787)) (node (lf 17114325179) (lf 7379409283991684235292) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 10804936724) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 134149948997646) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014031999119) (lf 837769597188259894) (lf 945863682075279428) (lf 105014031999119)) (node (lf 12101460473106039095304) (lf 7379481342685233922078) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826911) (lf 1157559255659610148) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 8187625492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 738675009471676442) (lf 42334217805837)) (node (lf 16174686383) (lf 6420151563962208682000) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 8043735279319965663286) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554572898476) (lf 639585916695986184) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674638256168252850312) (lf 927831143637172248) (lf 9002893903664964468772) (lf 7674638256168252850312)) (node (lf 67624059232299) (lf 7822131139562495524888) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771141) (lf 88519813840904) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 9002749775282748817420) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120409073885339) (lf 1080956280485314600) (lf 16375562356) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 6862972507520915324956) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978075) (lf 141303753916436) (lf 67626206978075) (lf 67626206978075)) (node (lf 3252619) (lf 8781559984283183562766) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 927843788759089210) (lf 1351843) (lf 1351843)) (node (lf 14564270217) (lf 9297996769550045495326) (lf 14564270217) (lf 14564270217)) (node (lf 17114587351) (lf 17248600134) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1099009158747635732) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 11074117765) (lf 3342667) (lf 115458787917846) (lf 11074117765)) (node (lf 12416524453) (lf 963882481382768716) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 9371927868729675431980) (lf 51132458688525) (lf 51132458688525)) (node (lf 1826977) (lf 108856349179937) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 891797393312727066) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 7379409277394614468624) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 9371927876426256826426) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 675614719083724808) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 927831143905607708) (lf 1107975676474867748) (lf 47832447049751)) (node (lf 8389107765) (lf 7527055291976643887128) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 1157540562351046668) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711884985) (lf 78068681179150) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127537679366701088780) (lf 900815593925050414) (lf 130850071887914) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 8043735265026314502172) (lf 1728707) (lf 1728707)) (node (lf 999920078253867210) (lf 88521021210650) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 945840589646282772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 1107967979624480790) (lf 40133852274697)) (node (lf 12684992677) (lf 981901277938794580) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 9297996778346138517550) (lf 14832738501) (lf 14832738501)) (node (lf 133056612024482) (lf 909835981346619425) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 113810124955787) (lf 819744752043212816) (lf 1071941381897699354) (lf 113810124955787)) (node (lf 104465954168982) (lf 7896107262643771342864) (lf 104465954168982) (lf 104465954168982)) (node (lf 120410953392339) (lf 9372026971011221946454) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 130851011411976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 837759151492251678) (lf 16509747250) (lf 13745439023113)) (node (lf 4228341807) (lf 7822320290746845429784) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061472918) (lf 945844441963970574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 90169483231246) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030431771) (lf 837768497676632116) (lf 1098989367538040882) (lf 52231030431771)) (node (lf 1630279) (lf 9297915704756752678942) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 90163309215777) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 13288128532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3342703) (lf 9076897045045469675542) (lf 900812294652559497)) (node (lf 3288719401) (lf 1144034163059310682) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 7896044232040197341236) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161549) (lf 1099009161767583854) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072136) (lf 878288798956634136) (lf 1098968476816850980) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 8043483061248158040088) (lf 8120639513) (lf 8120639513)) (node (lf 46734814781461) (lf 10805641224) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 76968632680460) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 1144003926154002462) (lf 130855440597066) (lf 50031738740763)) (node (lf 12819226783) (lf 7895918118056491204636) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 108856349040660) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 891790796242894862) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843104918) (lf 927848737836482614) (lf 945864781586907206) (lf 8191210140627843104918)) (node (lf 13490512069) (lf 6715425577628246376478) (lf 13490512069) (lf 13490512069)) (node (lf 6376087583) (lf 344097) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 115454224252948) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95117487743115) (lf 3506553) (lf 108861986488346) (lf 95117487743115)) (node (lf 11879653521) (lf 7600743184681767469072) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 9372026953419035902006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856700463) (lf 7748272096877392019464) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161240211) (lf 981874339165716504) (lf 9002902910864219226148) (lf 14161240211)) (node (lf 67623924949035) (lf 9150296712871999160344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1098999269854716114) (lf 675616912134291468) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371822262) (lf 108861046964236) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407194820747) (lf 783720904101576748) (lf 111055640870954) (lf 120407194820747)) (node (lf 1564833) (lf 9371756723147742019612) (lf 1564833) (lf 1564833)) (node (lf 52232909840411) (lf 738672804677034006) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 9003083042754686468110) (lf 3482023) (lf 3482023))) (node (node (lf 3557138469) (lf 981886984287633466) (lf 3557138469) (lf 3557138469)) (node (lf 1486237360290627659) (lf 9150566932148176764958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114587295) (lf 15973228654) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 693636808805924886) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1335429) (lf 3293509) (lf 738672805616582678) (lf 1335429)) (node (lf 810742502202319010) (lf 1144016570873266234) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113813212455051) (lf 7379508369780556333096) (lf 113813212455051) (lf 113813212455051)) (node (lf 778273) (lf 2105466) (lf 778273) (lf 778273))) (node (node (lf 86321394720901) (lf 3277179) (lf 135250265948186) (lf 86321394720901)) (node (lf 168228903354419) (lf 9371630615761105649680) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 8043699252721969889338) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735759) (lf 74770146295816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 734173611149213724) (lf 9002920925262728740900) (lf 46732801187861)) (node (lf 104466222637210) (lf 6641602569237720039448) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426781003847) (lf 1157509776025010188) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515480) (lf 135249326424076) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8043618172539944263818) (lf 918828892922937388) (lf 1098986069003108394) (lf 8043618172539944263818)) (node (lf 2105533) (lf 7822257242551085383708) (lf 2105533) (lf 2105533)) (node (lf 67626072629275) (lf 882794047717539862) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 882787994900283412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188425) (lf 3359055) (lf 82466727870486) (lf 188425)) (node (lf 32438747504683) (lf 1144026466477916236) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 8855247898978539700270) (lf 114912724082885) (lf 114912724082885)) (node (lf 1777873) (lf 141303753916466) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3539327) (lf 84670583029786) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 8043492064049366286352) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432081) (lf 9371873843126332932172) (lf 14027432081) (lf 14027432081)) (node (lf 1974511) (lf 7453223270889304653832) (lf 1974511) (lf 1974511))) (node (node (lf 100615985504407) (lf 1116982328255512604) (lf 14093533226) (lf 100615985504407)) (node (lf 12685107373) (lf 7379508360984463310872) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 141296773791758) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 82472901722126) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 121506572230797) (lf 954870335063883822) (lf 1098986069003108402) (lf 121506572230797)) (node (lf 5704884293) (lf 9298140883638609985564) (lf 5704884293) (lf 5704884293)) (node (lf 999919527894007962) (lf 909811792090505242) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 90163309215764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 9076689879462610255894) (lf 110510650499205)) (node (lf 61026049810447) (lf 1144030864524427348) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 16712081577) (lf 1098989367538040865) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837190414786698) (lf 954852740864573456) (lf 108862657576996) (lf 927837190414786698)) (node (lf 135252682399894) (lf 9372062961325334003728) (lf 135252682399894) (lf 135252682399894)) (node (lf 133604958691475) (lf 9372063014101892137072) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329169461) (lf 1071931485487251464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 918841536971112478) (lf 130855037943876) (lf 119307280507017)) (node (lf 8523341879) (lf 9372062965723380514840) (lf 8523341879) (lf 8523341879)) (node (lf 8120901719) (lf 88521021014036) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 9529802766) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 963869287243235380) (lf 1108019656671526962) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 7600833264370896437278) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804045) (lf 891802890870751265) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 16509747220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624270987) (lf 3482023) (lf 738675004639838234) (lf 13624270987)) (node (lf 7583703085) (lf 1144050655733727352) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 8043618185729653817398) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517037) (lf 141303753949302) (lf 16980517037) (lf 16980517037))) (node (node (lf 114908697059465) (lf 878297595049787416) (lf 945846087204618276) (lf 114908697059465)) (node (lf 12416622761) (lf 6346391613663047041048) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632852) (lf 882794046778015752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684415537923154006) (lf 693631311247785996) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 87421711769739) (lf 837761900606865448) (lf 134154512400466) (lf 87421711769739)) (node (lf 516145) (lf 9371657643955939688476) (lf 516145) (lf 516145)) (node (lf 14564270233) (lf 115454224113684) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 909805195020877838) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 1080963977066709046) (lf 1108016358405095534) (lf 270365)) (node (lf 119310502125705) (lf 8043591150937750011934) (lf 119310502125705) (lf 119310502125705)) (node (lf 6375989279) (lf 1056818) (lf 6375989279) (lf 6375989279)) (node (lf 3195187) (lf 1098987168514752532) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 9002749780780306956310) (lf 1597579)) (node (lf 1384489) (lf 963880282359513160) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456770) (lf 9372080988917983051816) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 729121) (lf 108862456250410) (lf 729121) (lf 729121))) (node (node (lf 95118293049477) (lf 3391869) (lf 891797393312661530) (lf 95118293049477)) (node (lf 33538661834789) (lf 8043483056850111528976) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 9371873833230728282170) (lf 5436448841) (lf 5436448841)) (node (lf 131407411798191) (lf 82472499068936) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237015) (lf 783715955829489692) (lf 9002956954059747770404) (lf 1237015)) (node (lf 1548349) (lf 7822194189957278826520) (lf 1548349) (lf 1548349)) (node (lf 65426780905495) (lf 88520081621004) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130805) (lf 1098955282677317644) (lf 16712130805) (lf 16712130805))) (node (node (lf 15944730714125) (lf 981879287706239020) (lf 945866977925742634) (lf 15944730714125)) (node (lf 1450145) (lf 9150422815860589019164) (lf 1450145) (lf 1450145)) (node (lf 121510733439179) (lf 1157560354231730198) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 1098960780235292692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 581655) (lf 3227987) (lf 1098960780235456534) (lf 581655)) (node (lf 1417261) (lf 981897979403911246) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 7896026214343152943150) (lf 13758980293) (lf 13758980293)) (node (lf 1712289) (lf 945863679390810145) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 734173610343907344) (lf 882790197547794458) (lf 87420906365067)) (node (lf 1098981675520925860) (lf 7379508356586416799760) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8855378520966094717072) (lf 9372062994310682837068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974481) (lf 738665113867026440) (lf 1974481) (lf 1974481))) (node (node (lf 118208171532435) (lf 878294296917508126) (lf 999466) (lf 118208171532435)) (node (lf 12685058205) (lf 7379535382582227583000) (lf 12685058205) (lf 12685058205)) (node (lf 122609976533143) (lf 738668406630522894) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702429936633724986) (lf 84671925010446) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990895282853224602) (lf 981891932828155950) (lf 945864778902454322) (lf 990895282853224602)) (node (lf 117111478853765) (lf 9372080982320913285148) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369947) (lf 1157560354500165658) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 945846087204503572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 9076707893861119770646) (lf 110511187435657)) (node (lf 104465417232526) (lf 1117010366271782998) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028197556239) (lf 9298239972726016966702) (lf 61028197556239) (lf 61028197556239)) (node (lf 16644964520) (lf 141300801159242) (lf 16644964520) (lf 16644964520))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 134151425392676) (lf 9346855575561)) (node (lf 3825655833) (lf 6420169582758764707864) (lf 3825655833) (lf 3825655833)) (node (lf 8929206034056162730178) (lf 1157502079175065608) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641074869) (lf 9076707886164538376200) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454294) (lf 963859941058854942) (lf 111063962566726) (lf 972878685320454294)) (node (lf 12819325111) (lf 6420178592157042720796) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 141298250317844) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 111060204470286) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 105014032031887) (lf 1116991674574110772) (lf 7748542345840383574084) (lf 105014032031887)) (node (lf 117661570228418) (lf 9297933719155262193694) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832738461) (lf 1071946878649925665) (lf 14832738461) (lf 14832738461)) (node (lf 3506473) (lf 111055640805396) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3252619) (lf 8781388854094412939290) (lf 24740957921293)) (node (lf 11879702701) (lf 5829855753602429288464) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 9371864823832450269238) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554573144236) (lf 5534662808028219293704) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 114910844559497) (lf 878304192119652376) (lf 90168141168676) (lf 114910844559497)) (node (lf 16711622825) (lf 7379409281792660979736) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 1071945231127920648) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 738667307521572876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 954855490918711336) (lf 135255903092846) (lf 120407060603027)) (node (lf 466977) (lf 6862963500321660567580) (lf 466977) (lf 466977)) (node (lf 67626206978131) (lf 134148203487252) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105597) (lf 8781532962685419290638) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 1144021519950659638) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 8043618172535514284062) (lf 14564270277) (lf 14564270277)) (node (lf 17114587355) (lf 17248583748) (lf 17114587355) (lf 17114587355)) (node (lf 3326259) (lf 1098989367538040852) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 107762206408726) (lf 9463472261)) (node (lf 97318121808009) (lf 1135017068199903304) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 8043618180232095678508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1827033) (lf 10805526570) (lf 1827033) (lf 1827033))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 1098962979258712090) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 6420178585559972954128) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 8855419042361449857082) (lf 5436416017) (lf 5436416017)) (node (lf 1080995317913600174) (lf 8781325793804024987656) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447000599) (lf 878304192388087836) (lf 9076870031144286797860) (lf 47832447000599)) (node (lf 8389107771) (lf 9371720692151699734552) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 882794047046451212) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114393) (lf 891789700221157388) (lf 16712114393) (lf 16712114393))) (node (node (lf 51129237069837) (lf 810743601377476654) (lf 1108000964973576234) (lf 51129237069837)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 122610245066907) (lf 10805788698) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 84665214124052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751602697) (lf 3391829) (lf 909809593067388950) (lf 2751602697)) (node (lf 11068316686594672459788) (lf 1144027565989544014) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 8043618181331607306286) (lf 13758980237) (lf 13758980237)) (node (lf 1925283) (lf 1157559257807093828) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 783715955024183312) (lf 9002956948562189631514) (lf 113810124972175)) (node (lf 11437512784544570728470) (lf 8043618164838932889616) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 185823237144659) (lf 9372026969911710318676) (lf 185823237144659) (lf 185823237144659)) (node (lf 135256306770130) (lf 108860778528776) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 963870386017198226) (lf 878297595452440606) (lf 14093533234) (lf 963870386017198226)) (node (lf 16980091037) (lf 7896044216647034552344) (lf 16980091037) (lf 16980091037)) (node (lf 8191327264458147414166) (lf 88520215904270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 7453178238191565750286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 1135002774548742190) (lf 108859839004722) (lf 17044242358287)) (node (lf 918844288368394372) (lf 7600815249972386922526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6241820701) (lf 11007172644) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 344084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609028) (lf 3260783) (lf 9003083047152732979222) (lf 900803498022609028)) (node (lf 130854635823246) (lf 1080983768276009050) (lf 130854635823246) (lf 130854635823246)) (node (lf 100949364644900102929432590) (lf 7896026217641687826484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 115456908869665) (lf 1958123) (lf 1958123))) (node (node (lf 82208726765350394861289480) (lf 734172511369134104) (lf 882795691481841700) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7526974227183351070744) (lf 8120639541) (lf 8120639541)) (node (lf 8929206034056095482002) (lf 725164211529007112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004367540) (lf 78074720927756) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 32437673631771) (lf 1080953531370700830) (lf 135253218738246) (lf 32437673631771)) (node (lf 12819292335) (lf 7526983236581629083676) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 17247387668) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 135249460641806) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218043535) (lf 900819991971561526) (lf 9076870048736472842308) (lf 122606218043535)) (node (lf 12101460473106039078920) (lf 7527055295275178770462) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 6376087639) (lf 90168141053985) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 107756703334420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1206988891270283277) (lf 3424633) (lf 10335109146) (lf 1206988891270283277)) (node (lf 11879686313) (lf 6641512492847125954576) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 9371900852629469298742) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 639585917232857096) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 954852741401444376) (lf 9076680879959936892964) (lf 7674638256168252833928)) (node (lf 67624059232283) (lf 7895918115857467949080) (lf 67624059232283) (lf 67624059232283)) (node (lf 134705007206597) (lf 725157614727577612) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 9395585036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102815008776339) (lf 1116985077504344104) (lf 16509780086) (lf 102815008776339)) (node (lf 1564861) (lf 9371729701549977747484) (lf 1564861) (lf 1564861)) (node (lf 52232909905995) (lf 8187551764) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 9002920913168100835342) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 954865386523361338) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 9371783745845017919518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967038111) (lf 13556596769) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 1108019656671526932) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 13221601413) (lf 3391821) (lf 130851950936086) (lf 13221601413)) (node (lf 11342749833) (lf 981896879892283468) (lf 11342749833) (lf 11342749833)) (node (lf 12249052440094493458500) (lf 9372026947921477763116) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1810649) (lf 108862456250418) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 909811792090644506) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 7526983229984559317008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 9372026955618059157562) (lf 16174948559) (lf 16174948559)) (node (lf 1657395039200723024) (lf 84671522357256) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10256777044239291973655) (lf 954852741669879836) (lf 409642) (lf 10256777044239291973655)) (node (lf 4094009373) (lf 7600842268271616311320) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 1071933684510367756) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 945833992576466958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 918829992434565166) (lf 1108019656671526954) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9298113862040845713436) (lf 1613893) (lf 1613893)) (node (lf 8191345281055680184474) (lf 141297579343898) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293461) (lf 1071941381091704852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 7453367393773962166294) (lf 40134926016521)) (node (lf 11611185293) (lf 981901280086278228) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 9371783754641110941742) (lf 121509793800333) (lf 121509793800333)) (node (lf 958533) (lf 945864784204152902) (lf 958533) (lf 958533))) (node (node (lf 113811198697611) (lf 837759150552727568) (lf 1098962979661971482) (lf 113811198697611)) (node (lf 135252682408119) (lf 8043681215233716191248) (lf 135252682408119) (lf 135252682408119)) (node (lf 133605092925651) (lf 9372062999808240975958) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 134149546344456) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210772) (lf 878304192522305566) (lf 999474) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 7896107267041817853976) (lf 4228341791) (lf 4228341791)) (node (lf 9076798001593970114710) (lf 1071945231530573838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549821) (lf 7231862345302922264590) (lf 16980549821) (lf 16980549821))) (node (node (lf 86440483642843358226989070) (lf 900818892459933748) (lf 111058862293042) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 6420241643651337650206) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853205) (lf 90170758414372) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 13556596756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 1098960780638715926) (lf 9597722763)) (node (lf 3288719377) (lf 1117024659922944112) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 8043618184630142189620) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175161517) (lf 1157560360137310318) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849055752) (lf 756694357796782104) (lf 90168141103140) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 8855139800492854706200) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158293) (lf 17248092168) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 76969169551372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064574955225115) (lf 783718705078321192) (lf 134153975529546) (lf 1270064574955225115)) (node (lf 17114325167) (lf 8043492070646436053020) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 108862456250388) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708313116862) (lf 909805195020812302) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8191210140627843104910) (lf 954863187500105782) (lf 1098987168917782598) (lf 8191210140627843104910)) (node (lf 110514274869385) (lf 6862999530218191224862) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376054863) (lf 1318954) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 130849266090004) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112709673787531) (lf 3539321) (lf 111061009776666) (lf 112709673787531)) (node (lf 16174686377) (lf 7822104113566684741648) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 9372062982216054931510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 9002650693891923230728) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 115459056910483) (lf 1080953530968047640) (lf 9076689887159191650340) (lf 115459056910483)) (node (lf 67623924949019) (lf 9297870665461944008728) (lf 67623924949019) (lf 67623924949019)) (node (lf 1098997070630109380) (lf 675616918576742412) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1117028513516011702) (lf 111060070252556) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 120409073901723) (lf 810742501865848876) (lf 115454224252970) (lf 120409073901723)) (node (lf 2105535) (lf 6863008536317934354460) (lf 2105535) (lf 2105535)) (node (lf 67626341195803) (lf 738678859641421846) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 1071934784827932686) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 981891933633462330) (lf 99517413531813) (lf 99517413531813)) (node (lf 181424653697099) (lf 9298140884738121613342) (lf 181424653697099) (lf 181424653697099)) (node (lf 9371950412022486253726) (lf 17248927854) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506497) (lf 7305604289999667413014) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1597573) (lf 3342661) (lf 7231862349700968775702) (lf 1597573)) (node (lf 774711505958748292) (lf 918844286085726280) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314784459) (lf 9371765736944066543656) (lf 129207314784459) (lf 129207314784459)) (node (lf 761937) (lf 10804936746) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3309947) (lf 10335764506) (lf 95118293082253)) (node (lf 168229171789875) (lf 5829873768000938803216) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 9298077849736501100602) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 891787497707831304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039678521868309) (lf 878288799225069596) (lf 9076707901557701165092) (lf 1243039678521868309)) (node (lf 104466222637210) (lf 7379472332187444281368) (lf 104466222637210) (lf 104466222637210)) (node (lf 47834326425623) (lf 738678858970333196) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 9396240396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 927836092177694764) (lf 107760327360554) (lf 8043618171440365453450)) (node (lf 1515697) (lf 7896044218846057807900) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357961290) (lf 909809593067249686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 891795194289242132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581641) (lf 3457359) (lf 891795194289405974) (lf 581641)) (node (lf 163830319906859) (lf 954876381639639118) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027432139) (lf 9371756733043346669614) (lf 14027432139) (lf 14027432139)) (node (lf 2105561) (lf 10805526578) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 7453367395972985421850) (lf 43433863553039)) (node (lf 134153036562613) (lf 9297870661063897497616) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 9298113888429124780108) (lf 16174948553) (lf 16174948553)) (node (lf 16175194289) (lf 8781388844198808289288) (lf 16175194289) (lf 16175194289))) (node (node (lf 118208171548823) (lf 1134996726765027356) (lf 15972810794) (lf 118208171548823)) (node (lf 12685107357) (lf 7896017195049270280216) (lf 12685107357) (lf 12685107357)) (node (lf 118211661586583) (lf 725162012908371982) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104218) (lf 675618012249899022) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 121508719730843) (lf 963865988708352046) (lf 1107993268392067122) (lf 121508719730843)) (node (lf 1459212463857270853) (lf 9371927859933582409756) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810525) (lf 1157536165243994138) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 882795691481792532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 891795197779296278) (lf 92919001325701)) (node (lf 11142328850567662002190) (lf 981902377450422358) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028331806795) (lf 9371909855430677545006) (lf 61028331806795) (lf 61028331806795)) (node (lf 16174882985) (lf 1098989370558283850) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354318991) (lf 963859940119330832) (lf 111061680865316) (lf 927837191354318991)) (node (lf 1515577) (lf 9372080975723843518480) (lf 1515577) (lf 1515577)) (node (lf 133605361377491) (lf 9372081028500401651824) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 1098953083654127624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007063) (lf 927831144039825438) (lf 134153572876356) (lf 119309428007063)) (node (lf 4228243487) (lf 9372080980121890029592) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 141297579147284) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 9529868302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 87421577519247) (lf 963877534721294388) (lf 134148606820402) (lf 87421577519247)) (node (lf 963883583378350274) (lf 7822194193255813709854) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353237) (lf 909817295487451172) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 999444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624369291) (lf 3506545) (lf 7231862351899992031258) (lf 13624369291)) (node (lf 3288670225) (lf 1144052854756982908) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 9297996782744185028662) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174915757) (lf 630578715964833800) (lf 16174915757) (lf 16174915757))) (node (node (lf 114910844559503) (lf 810737553325326360) (lf 1071946878650040356) (lf 114910844559503)) (node (lf 12416622745) (lf 6420178589958019465240) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400518164) (lf 1157532865501102088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537855774774) (lf 693631311784656908) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 102815008792731) (lf 900812295390167080) (lf 135254024044626) (lf 102815008792731)) (node (lf 499761) (lf 6862945485923151052828) (lf 499761) (lf 499761)) (node (lf 16711884953) (lf 115459526115348) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 1071934784022134798) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 1116992774085738550) (lf 1108019656939978868) (lf 270361)) (node (lf 13490512009) (lf 7379535385880762466334) (lf 13490512009) (lf 13490512009)) (node (lf 8523603999) (lf 2105394) (lf 8523603999) (lf 8523603999)) (node (lf 3227955) (lf 1107994367903711252) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 9076536757075279380502) (lf 1335443)) (node (lf 10920724719606218129416) (lf 981894680869027912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8043708269824413548682) (lf 6862999537914772619308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 663585) (lf 115459526115370) (lf 663585) (lf 663585))) (node (node (lf 112710479093893) (lf 3416479) (lf 909811792090578970) (lf 112710479093893)) (node (lf 33538661834773) (lf 9371648630159615164432) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965261) (lf 8043735281518988918842) (lf 7583965261) (lf 7583965261)) (node (lf 140203773255855) (lf 675614713715015688) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 9076743930354720194596) (lf 30238650343447)) (node (lf 4094124085) (lf 7895981166252251250712) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 141296639754252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 76974001569804) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 1116987276527599660) (lf 1098989367538040874) (lf 33537051025429)) (node (lf 2105521) (lf 9297996768450533867548) (lf 2105521) (lf 2105521)) (node (lf 121510733439131) (lf 88520753365014) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 1107967979624251412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1179981586754551816) (lf 3277139) (lf 1107967979624415254) (lf 1179981586754551816)) (node (lf 26941055131685) (lf 1080977171206242382) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9150404811357684154414) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445732885817342951584) (lf 945863684692525124) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 891797396802551834) (lf 96216999387275)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 9127149576) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 13153894450) (lf 118209782210711)) (node (lf 16980091061) (lf 7527109335172172431384) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068439) (lf 10805690382) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 693632410759413774) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 1080959579020197934) (lf 1071965570347876402) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 6420223629252828135454) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869853) (lf 88521021800474) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 1071946878649925652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 8781596017478249103382) (lf 110512261177481)) (node (lf 130854635831471) (lf 1135024764781297750) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028197523471) (lf 9372026949020989390894) (lf 61028197523471) (lf 61028197523471)) (node (lf 16107765928) (lf 1098993765584617505) (lf 16107765928) (lf 16107765928))) (node (node (lf 26939175854093) (lf 1116982327450206224) (lf 135250937036836) (lf 26939175854093)) (node (lf 8120639543) (lf 6641530511643681980440) (lf 8120639543) (lf 8120639543)) (node (lf 8043744303020015894674) (lf 725157614459142152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664330421) (lf 9003083039456151584776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 963877533244899358) (lf 115462009143366) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 6641539521041959993372) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 10804871188) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 115458251046926) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122606218076303) (lf 1135006073083625524) (lf 9002920942854914785348) (lf 122606218076303)) (node (lf 1646665) (lf 9371720695450234617886) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 1098968476816801825) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 115454224187412) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 9002749782979330211866) (lf 42333143965709)) (node (lf 11879702697) (lf 6198790635077291409424) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 7822347328837284118582) (lf 131406606491847) (lf 131406606491847)) (node (lf 131957100478636) (lf 5682236760618164142088) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 7674566190327676371080) (lf 900809545872900120) (lf 7453367401470543560740) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 7526983234382605828120) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 1157559253780561928) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 738667308058443788) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558603) (lf 963862690173468712) (lf 15972909166) (lf 102814874558603)) (node (lf 1056825) (lf 8043555121041219354652) (lf 1056825) (lf 1056825)) (node (lf 67626206978123) (lf 134151224066068) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105593) (lf 9002893891570336563214) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 900822190994817082) (lf 1319065) (lf 1319065)) (node (lf 13490495625) (lf 8855274911780210950174) (lf 13490495625) (lf 13490495625)) (node (lf 14967070879) (lf 13288128545) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 1071972167417741332) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11074084997) (lf 3260747) (lf 108861718052886) (lf 11074084997)) (node (lf 11879653541) (lf 1144024267454660680) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 9371783753541599313964) (lf 1679437) (lf 1679437)) (node (lf 1827025) (lf 17247977514) (lf 1827025) (lf 1827025))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 84670582964250) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 6641539514444890226704) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 9150566947541339553850) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788145326) (lf 9002686722688942260232) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 3691241495) (lf 900809546141335580) (lf 1071946879455838244) (lf 3691241495)) (node (lf 4094074925) (lf 6862972505321892069400) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 891789696731193356) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 9076897039547911536652) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569883) (lf 819750800632234030) (lf 115456908869674) (lf 51131384569883)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 122610245001371) (lf 88521021145114) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 84665750994964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751668233) (lf 3424597) (lf 945838390623223830) (lf 2751668233)) (node (lf 11879686309) (lf 963886879429279828) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 8855274920576303972398) (lf 14027432133) (lf 14027432133)) (node (lf 1990851) (lf 107760327360545) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 878297594512916496) (lf 945840592331096090) (lf 113811198713999)) (node (lf 135802102669463) (lf 9371783738148436525072) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 9372062998708729348180) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 111059801817096) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 810737553727979550) (lf 15972810802) (lf 963870386419851410)) (node (lf 1564735) (lf 8043618169236979400728) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 882794047180668942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 8781343811501069385742) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52228882915351) (lf 1144009973803499566) (lf 945866977925742642) (lf 52228882915351)) (node (lf 954873085387358340) (lf 7895963155152276619294) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389369933) (lf 17248321572) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 409620) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631236) (lf 3285391) (lf 9076870023447705403414) (lf 900812294115631236)) (node (lf 1450033) (lf 1117012565295038554) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 9371765743541136310324) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925323) (lf 115459526443090) (lf 1925323) (lf 1925323))) (node (node (lf 82209907356971112272592904) (lf 878287699444989976) (lf 891802890870800420) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 7600761203478323494936) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 738678858701897736) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 738667307118788620) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 50029859676187) (lf 1116982328389730334) (lf 13288554566) (lf 50029859676187)) (node (lf 12819292319) (lf 7600770212876601507868) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 107756703195156) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708850118878) (lf 9530458126) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 7010483411371519295630) (lf 918834390481076278) (lf 9076707920249398837318) (lf 7010483411371519295630)) (node (lf 114912455614661) (lf 7600842271570151194654) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087631) (lf 90170759004196) (lf 6376087631) (lf 6376087631)) (node (lf 3326251) (lf 108856349179924) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1207006484530167821) (lf 3449251) (lf 10335174682) (lf 1207006484530167821)) (node (lf 11879686289) (lf 6862873421732043227152) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 9371909859828724056118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 7305550239107557474312) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 963859940656201752) (lf 7453376408669798318116) (lf 10403111059)) (node (lf 34638576115755) (lf 8043492068447412797464) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 88520081440780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 9395650572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194820755) (lf 1134999476013858856) (lf 107756703334442) (lf 120407194820755)) (node (lf 1564857) (lf 6862999529118679597084) (lf 1564857) (lf 1564857)) (node (lf 67626341195859) (lf 10805526548) (lf 67626341195859) (lf 67626341195859)) (node (lf 3416479) (lf 8781596013080202592270) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 963872585778118714) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8043699237328807100446) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 13557309514) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 134148606820372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13221798021) (lf 3440973) (lf 134150485868566) (lf 13221798021)) (node (lf 11879653513) (lf 1080976071694614604) (lf 11879653513) (lf 11879653513)) (node (lf 100344237589254090412032012) (lf 9372062976718496792620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1810641) (lf 115459526115378) (lf 1810641) (lf 1810641))) (node (node (lf 7527046286980976582788) (lf 3441023) (lf 945840589646479386) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 7600770206279531741200) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448465) (lf 9372080998813587701818) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200722992) (lf 90169080578056) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 87421443301523) (lf 963859940924637212) (lf 13153894442) (lf 87421443301523)) (node (lf 8389107757) (lf 7822203197156533583896) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 1098966829160628236) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 1071934784021889038) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280076) (lf 927837191689322542) (lf 134148606820394) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 999920078253867162) (lf 882790193923629082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 1098962979258581012) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 7748515298953851863062) (lf 40134926082057)) (node (lf 12684992653) (lf 1080980469741125716) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 9371864819434403758126) (lf 13758931085) (lf 13758931085)) (node (lf 958501) (lf 1157559257941311558) (lf 958501) (lf 958501))) (node (node (lf 113811198828687) (lf 900809545336029200) (lf 11006197796) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 9371846788543219826704) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211795902611) (lf 9372081014206750490710) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 135249057988616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 900809546275553310) (lf 108864805060676) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 8043681219631762702360) (lf 8523341883) (lf 8523341883)) (node (lf 1777753) (lf 88520216494094) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 7453223274187839537166) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664234464075638292494) (lf 918833290969448500) (lf 1098993765584617522) (lf 86441664234464075638292494)) (node (lf 5839069255) (lf 6862963501421172195358) (lf 5839069255) (lf 5839069255)) (node (lf 14832853197) (lf 882795691481792545) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 14093533204) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 1107967979893473302) (lf 10403029131)) (node (lf 7583703087) (lf 1144046257687216240) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9371864822732938641460) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980467917) (lf 1108019659557224564) (lf 16980467917) (lf 16980467917))) (node (node (lf 79724190736521) (lf 774708756306296856) (lf 882795691481907236) (lf 79724190736521)) (node (lf 12416639145) (lf 9297861658262689251352) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610133) (lf 88519813185544) (lf 64327403610133) (lf 64327403610133)) (node (lf 69827109511223) (lf 82472767504396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1270064576834273307) (lf 878297596123529256) (lf 135253487173706) (lf 1270064576834273307)) (node (lf 17114325151) (lf 8855148809891132719132) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 141300532297748) (lf 16711885013) (lf 16711885013)) (node (lf 9445881518900173848766) (lf 1071934784022069262) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 963870386754863158) (lf 1107994368172539974) (lf 8191210140627843072142)) (node (lf 14027399367) (lf 7379508364282998194206) (lf 14027399367) (lf 14027399367)) (node (lf 8523604055) (lf 2105386) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 134148203626516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95118293049483) (lf 3187075) (lf 115459056353306) (lf 95118293049483)) (node (lf 16174686353) (lf 7895891089861657165840) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 9372080996614564446262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740299874350) (lf 639585922064695304) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 29139004497941) (lf 1116982327987077144) (lf 891802894360690724) (lf 29139004497941)) (node (lf 67623924883483) (lf 9371657641756916432920) (lf 67623924883483) (lf 67623924883483)) (node (lf 1098999269653364932) (lf 1157507577001721868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050661371592886) (lf 115458116829196) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6862900449933387776138) (lf 819749701120606252) (lf 134148203626538) (lf 6862900449933387776138)) (node (lf 1548473) (lf 7896026204447548293148) (lf 1548473) (lf 1548473)) (node (lf 67626072694859) (lf 10805755926) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 738672804676943892) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 1080966176089964602) (lf 95119098552453) (lf 95119098552453)) (node (lf 181425459003467) (lf 9371927861033094037534) (lf 181425459003467) (lf 181425459003467)) (node (lf 778333) (lf 17248977012) (lf 778333) (lf 778333)) (node (lf 3522881) (lf 7453178242589612261398) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p42846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43b7864d00a2192a63ec76f0ed61bea63dc0fb0025203643c886510192dee081810116f51f3e3bf87ce98eb1dbc3b6838b070a1b641dc801f054531ae0fe82ac9823019c0094c078e161adc28049ed84d6125c06e436b98221dac3b78c7d0ee21db431386210cd627b41b5854b0a9e31d463583a909f12e0613584970d452cae18d873886d727b43b8876d182219ac336876b0c420e441c2920f06d62e0404981b086d71dac3b78c7d0ee231ec3b68c7f0ec2189c1c8838b0b760c8439c920d111a0dac16c82db0eee301c595885f02a21a8c028849318d5483e3b5876f18fa1db463f86270c421adc35d921ea41b0c842dd870b0e7231de4398aaf911e22324f6c7710eda3044335866d0ed61dbc63e8c7b18fe1d843108391070a27b460382d904d24b4463b870b10e621d43bb8779111a21843518607092e1ce4557832101164b3263bd20d03ea1dc43b68c110cd61dac3b78c7d0c4e18842a2854b0a9e31dc63a8c6b097a0ea49078500a41b4b443b5877118f627b460382690ede31f416c87610c4e0e441c5920d0e16182c2a986a3165621840a8877900621f2410952d18eda1dac3b78c7d0d7231fa906c76b0ee231ec134876f18fa0b643b68c110cd619b43b0862b07220e3c43a88790ef21dec43087cb0d46084c24b8031155e022c07a4dd38d76152c2d9870b09ca20d44394db79b6e19046f64805908a20124f6c7710eda3044336876b0ede31f463f89eb13da0e2c1c2837d18da494c62b86bd1c464b42636c6b10c751eae3bf87aa98230e14608838b0ede18c43b6920d1ba530463b5876f18fa1db463f86b918da07d43b5877118f61db463f876100d608f46088265063e08d43ec87db0eee1dec42f88930e72181c3514c6da5b2195c318876b0ede1dc463d876d18fe1d84315862107220e140d88b810b760c8439c888d0eee217c96d86d123ee4a343398c6d03fa123c60392dd84d21a8a96dc38507160a9a96cc6310ed61dbc63e876d18fe315c36992d78d7a37fa96ac1fd0c994b4e3b8864aa5a30c0c63452cb82b2398e3918db09c47398c70982fb1c45374e3b5876f18fa1db463f838b070a0ab462b86bd1ba64b2c6b852cf8c420e441c281b0a59b06c45c052cb8526388a964c06303114b1e3b8876d0caa19aa962c30303114b0e0e38180a583149c95552bf81f6018c00952bd8afe12da95dc2fb050d4ae63b585f70c5d4ade1a8817903b94ad61a082c906e54ace13a81fd04452dc6959831506222dc2959cb6d063e2e3a958c7670a8a175430852af8a8a1d9c16783410dc249ba956d26d0ff14aae1cb83cca51f128494752a986fa18640ee416b82de05ac00952a780be0262952c32d254707b40d652698c2249a4273529f8ec616a43928611253e1d2a950c611246e4a7e92f8846a53b0cb40f6816d035949be1b9926f0ff1226644c889b11154a6e0f68327069a0e4a94cc35505754a5e941859ca52b0e1c949c37704994a4605380a515cd4a3e1d483f4830b157427d4183830a00240c15279872a126c2f5928b24f218bc201855d07714a361d485c508854a2e2de85bf077135366a68d4b07254a262018478a50f2bc40518b1ca50b1fdc1b95279893649e431752838b42133a940c395076d49869308372a4ff07cc111527d872a0ee293dc6af0df549e61ec8478a4ef0e5c009527580be0252939c7630ece2d12938c77f10a549be384926d8ef221d2935c6110f6e223c4245269909220d64478834909f1df44278610a21f43f4283910ea4cf185423c47dd8b6e08d421187dd1047214441152658fb62194449526385921b8c1b9923724c31fd492fc89b11314446201859c8f3f22043cf5109a222160488447ef911e1fba92ec4b724b70584436c82d0f5b21b43d64dc39b8637041c9525985fa45da57dcafd0d7a2bea684c275065607f4683cd091a0e0e4a92bc275065607f41204dd99bae37641c9525583de491c3138392a4a707f419582a4829307bc0a441d783d6075a928c77d0ff9493e6ee8ddf072549361a68300a497215c3e94d519a9e35441c9524987fa47fc114414f83de15940a7524783de053a922c3950c75490e1ff9241902a20b291fc7b1247b21144435235864248d23a7c7630bbe1d3a91dc70d0df90f1e1cb83c6a4731d8c2f1874ea46f1d8c3a752358eca16ec1b981a10fee48ce44787b6a4631da4350922f86e6218c43287faa45b223c42f522b905a220e43688829077226c41d522991362092913d1ff07fd05de310861907220df40bb859f01f2076a908c05d24211dd63ba87d6a44b10048ff822aa4471dc43b58690902b21b440a52218c82374a90fc4fb18e9485e3b8876d242d21fe1cc801d085e0ee23e8c7710eda10bc33547738fa21dcc41684b68f3321fc3cc521d831a057a90dc287242612da418c845106120be42b882ea4330f6c3255217885a19aa90ac4b90512484e41888450fd5484600e80129c9318fc724520f8ede1db41c58385241b0a8c369520b852a0a1a3c2c87f0f09482642b87e8a40f017406252058dc63142901d1fd080148061c2837d060147fe3ea91fd908a2062401c87f100547ee3b7876b0a4a1be28fcc05d01be03128fbc7710ede192a03bc18d00ed47d600a91f380ba004a8f8c20d0c9920264408808a3df21b43e851ed8c6618c48f5c52709a947a624982690d41) (q (ReplayFast.packedGroup 6 0x1dbc6628545195a0dcc424862707220e2c1c28151023e313c00b8cff855a1adc3854c4f87220e2c313815101961dac3b78771198a151452f8a610ec20e1402b8c4f00264c5415386b70e0d313e3b5876f0ee233142a2876d198e16ec0f287b70ec218ac30c8cff180217841a38611189e12442458ac119624c3405e840507ba11e267fc7710ed618641c8812506d60ce41a08c9d189e02e495b411f87220e2c313815100621dac3b78771198a1514424878f0eda331c2dd81e514be29843b08051008e328424a86112562036c2f08cc10142300408f92a902f6004a068c76b0ee21fdc3b68cc7064207943b78cc50ec2049c0948c0106d60b3c1a183730ed61dc40678c610ede189c1c8838b02a203446568ac30096194a656c7b70ee21dac13382631816495c60e40d18ee21dac02680511586099c60540cf8fee1efc3d1876d0ed61dc4663832103ca1edc3b78cc50ec218ac1c8838f05aa4c4c5a18cad0c0215142a78cbb19424c44093812918020dac1a18373038a02840788ac301a21dc43b5862707160d9413380cf181607140288c01024e491a068c76b0ee21dbc6628cad0a9e32842a28cbb0c021e8c9898b4305aa1fdc3df876d198e0c840f287b70ec233fc093812918020dac1a18373038a099c0688c0b00a23332656c76b0ee21dbc66282d50eda331c35e8caca62b1dac3b78771198a048c0908cbb0dc20daa989c2d503ca154c07f813c9cc7055c73147cb90ca1f2a440c1e711014bce29282bea4f71dbc3b5927aa5af1dbc3b684f10d621b4271fc0f71c6b017c00947f986e604fc3fc87a590ee1e92712ce351c7d36b63fc83729a830e4402e92f296f718841c8838502c606b23dbc7710ed6297c530876f198a4ca496b8d41002603dc3db8c01025604b41b58cbb0dfe1b846d68e252402399417e8c9c8f6f1dac3b892d72652298452f8d4100264c4c5a18b7b0d6e1dbc66282db0aa61d843db8cab8eee32aa3dbc76d0ed61dc4663838525ae4ca45308a5f1a82004c07b8621072206b45d483210b764c4c5a180f903ce01ac30c87b7033e055c2cf8cc09a831dc43b6876b07220e3c1be805d00be350412692a9189e30040518ac300fa01ec3394b7b8eda1dac3b88cc70ede3314313862107220e2c1c280f901ee0a9c27d81ad18c232d45bd86bd1ae14b5e994876b0ee24c4c5a18a5f14c20e2c1c28d81264e350400992d7054e1dc43b7876d0ed6189c30c838b06fa4c5415d86d106d6045465d84bf18fa14da96bc7710ede1db43b58c6126561db43b58771198e1dbc96b8cc4a6571b4c98ac7710ed6189c30c838b06fa1abc35882c30a6e4c52994c7710ede0e3c1c5801b002a088c3264d418eda1dac3b88cc70c4218641c2837d00ba017c03083070b42350464e872319814c9e6c0876b0ee24c4c5a1861907220e2c1be80a103be300408782bb06d54c961f3864aa64711cc98fc6550d214ab69568372a6371e9443b8790a62b32ec08a836aa6274c4498a87710ed61dbc662811f2626048c09080f718022ea465d836b0dfe1b8498e8daca62b4c54988810d00d61dc43b58a5f14c20e441c2837d0026017402f8061243e4aa45d48c01263e0dac0948cbb0bc24c6c3b6876b0ee2331c19085bb03ca0e141be819f0f6a1e0c3de81c1067a4c6298fc76d0ed61dc466383210b760794310861906864c7c0cf87b50f061ef40e085db26431684660531f8ed61dc498ec38506fa4c6a3f8c89b0fe14c6e0aa93198602327298bc6b70d7a0a9c63053158c4e0e441c5801502a14c4e3108391070a4c4407b81aca43f18841c88385243d4c461c8838b0c4e0532987c1e502ae176c935d26b033d4c363b8876b0c5618841c8838f070a110c204806500ce101466080f1035e4aa46588ac31752300405281571a554c2e43d930990a21ea271accef07a238d2983c06500254c160949246a6070c840d04b2b8d7a2caa980c7710eda19b297fc61101b21dec42652fda5f2211a3c9c7a510ee212a3bdc77b0f254bee42e92f991361ef2440c141173206823f2c6e70fca21ae440886aa5ef1dbc3b6876b0d5e1be437d86d30a060abc14584b525eb484c14252ef8ede1dac97752f380be4aa2978c76f0ed60e2c1be82bb057a1abc977c5310df14bb610e8208a5d71dbc3b686390da54ba603d8012841307cc10452e7968a1b845a052e58ede1db43b58cc90dc232fa971c6110e1649b442552e185b6483296fc7710ede194a96ac3ef07694b463bf8796a58f1dbc10687710c9948b63b7876d0c4e188436986d90d6213e23ecc265063e08d4351922d0fb1487e02f81ac8ef30dcc3fc877910ea1c2a656c761195721cc3854ca98c560e441c7804f01e9317e3b8876f0c992b0662f8ac10eda1dc4339876f25aa322262fc76d0ed61dbc6568caf18be30fc96b4c898eda1dc490f8672987f1dc43b7876d0da618c43354b998f6e223c3d14ac18ede1dac656876d195e2b0435e92d118bd2b063b687710ce601ac3b58cab0ec218ac30c838f06fa19ac963865719122e640438ac103d209ac24b86a310ce1df43ca80d90142094c23e8c3f014e3292644c76b0eda32bc3b086210c320e141be81e50b760c8439c88950efa1eec0cf8153060e1684644815919514b663bd8862a5a31db43b88673047a0e2c1c286b705594b362a9920ca43f0e3c1c28240a41f) (ReplayFast.packedGroup 6 0x327c19085bb19361adc1dd80cf0ec218641c8837d02ae2fd40ed83070f8e396439a85810af2222c726878308ce2094646848908a11f1e2c18d1b031a35a2183c39701f21ac48f54177951e05dc17e82ff1c11094e3b6876b175a2e9c5c88723151e05de70b82f91c5101a635b862107220e140bb81af00d201941838253070a0df41808065157e02843b6876b017602f428587c7175a2d945d38b910e46056c6d84abf8c4218642d047c7870a0df41808abf03ca1db43b58761193e326c5fa85bb06421ce42ed834702ae225c0e1877f8efe1f1a55fc76b15862a3e6cc8db105f63672183c06900ca02843108385072205dc0d780010d6e0e5c3b8876f0eda1dac315861906fa4c0431886d10ce6110c94685a1060e4b5c1e483cb016202ec05e850b151e2ea455f8d191a1e341468d82250b02326a55fc76f0eda1dac3b0862707220e2c5ba815100da2b145638abf150a153c9704ba98eda1dac6108bcf1836398c60b4b7583ca033c12f876f0eda1dac3b0862707220e2c0188055029a04a41b58b75092e01b406d8c21183e1e54190925119fd2dd63b7876d0ed61d845628ac7157e0b3c2a7920c951f033c3b6876b0ec22a3c5b8849704d62dd4446877710be1a8a5bac76d0ed62eb43b086210c321ce42d685a1174d2d0e91786a2958705640aa8bfe84a70e5c3b8876f0c9a0f241ed862b0c42110c64481fd245901a60bb8621070a0e440d7837d071e0c0403487710eda195c3358409080a488c129850b1bbe37f4530c2451a61142e3b5850b16e91ede17f82288a171db43b58c5318924b2c61e41778ee21dbc3b68177187e19cc92b864c82ef019c31580010ee21dbc0bb928d0c9505de310862b088603461cb83db076d033e3b8876b0c420e441c287b7019e06c45d440cf8f6e1dac3b8862b07220e3c1c5838506fa033c086817701ea49545618b4301a22b040378ccd027633e2068c76b0ede1dc4662838f06fa0e141c580cf021a05dc92a8b430c560e443db80f5158603443b68cc70a16298435d86bd196a31849468ca125be00ec666806d18d63072530c76b0ede1dc4662838f06fa0e141c580cf021a05dc92a8b4305b6154c3b68cc70ec24832285c62b0f6e034431084430ed61dbc3b88cc5071e0df41c2838b019e04340bb925516860b6c2a9839101ea2b0c3b68cc7064216ec0f287610c4e186435b92d70e7222343bb884910e61c1c36d8537197614242858d1b19d6034c30841778eda1dac3b88cc70ede33143b08cad1686154c16d81770d6e48320bbc76d0ed61dc466385bb064200c40bb8cad16861dbc662855305b6162c07f92db18c1162e0f2858a82ef0344067810d0ee21dac310861907220df40a981db1802055c99040d1819e04343b6876b0ee2331c19085bb0ede33143138391071631dc0a980d1006205dc65a8c4f0deb152c0f282db0202162e0a08b99033905de0688c770ee21dac2c58cc10b32019c06786270c4205dc27c87710ed6297c5308019002505de2cc810d0ee21dac52f8a610c4e188430c839107160df40018177029a13e46008b43021e04441b58cbb057e14d437a863b07ba101c1da40d18ee21dac2c58cc1019e043452f8a61071e0e2c1c2837d24aa2d0c06881771802043c088836b19760afc37a811f8cae18ea068c7710ed6047c0688cb4823f1dac3b78771198a0e3c1be83850716033c086925516860b6c2a9876d198e1d8435d8cab023d03463b5877118ee019c52f8a6100261dac3b8838f06fa0e141c580cf021a49545a1862b07221edc07a8ac318ee162c6608599193a328496f803b199a01b40378c1d158207fc0688cd90c82339a64ec6270c420eb427c458b8ee21dac2c585d51976033c08686270c32175c658837d0722176c60081df08ce14d463b856b01f6019c0c58187070a0c0a2c5c76d0ed61dc46638d47193a1c8c2c552b1848219b26a3c38506fa0c0a67fc2cf06820dca2c5cc7702a60fdc3b6876b0ee2331c19085bb0ede33143b0838b070a162c420878311164c5c39a4c77819e04343b8876b0c320e441be81db180231dc66081571b621db43b58771198e0e141be8723263131de067810d0ed61dc431383910716313c63b876b0ee20df430c80cf021a0e440ed8c010c42044465d8cff196a12ec2cf4cff8202351a656c0cf021a4c4263bc76b0ee20df430c80cf021a0e440ed931d1801313e0a68b4298170c842dd8735180f31dc3834653897613e2068c7710ed600641d583af194232d406886528fbb1dc43b68672819f033c3bb888d0eda1dac3b88cc7064216ec3b78cc50ec20e2c1c28b2b0e72318435b82a68ca71dac3b8862b071e0e443db80f51586189c1c5815119a200ec5a1411f8ed61dc4446876d198e0c842dd876f198a1d8435d873881a31dc43b5862707220e2c08081511685033e3b6876b0ee2331c19081e50f6e1dbc66287610c56189c3108391071e1e8c43980cf18c203445a1855305b604fc09e8031020203d465a8ac3007200ec6058ca1023e07d40fe8c1d00da301c131839d07522b0424887dc823f1d841c5838519fd03463138391071605343db876b0ede1dc43158391071e034456180f50096013432940d18ed61dbc3b88cc501a232ec0678c61195a313c16c811f1815313e3b58771019e31840688cbb0fee07943b6876b0ee2331c190876110e6))) (q (ReplayFast.packedGroup 6 0x2b063b6876b1582328c315838f07221ddc0798ac7000609943b6876b14ce29a41c886270c4218641c5838502a206b45a38e3f01f605b401d84fb0a6a330c6758cb9096232fa560c7770c4e18ac1fa801d151e1dac3b6839114ce29a4310861907160e141be8151035a2d1c71f81df1a86300c08782bb18fd2a3e132876d0ed6299c53483910c4e18841c5838502a206b45a3805f002603ec0c282a71972040c6314a8581f638d23d4c2650eda1dac1c58385175a040407f8cb918c60ea415681fd013d1dde3b6876b0ede33248fb877723ee2a141f787a90ed61db4547886310ca21e43b78cc90ec24b1c6068051043a2d1c2a987f70e152a3e06787610d4522063b68771045a19ca3d4c03104ca1db43b5876f1992033c1c8862b0c4e18841c7860b0c0e125c2478ac7195e03c4027804d011602240358c0d168e30845d682d9063a220408087a8950b033c3b6876b04d209ac606804f158d27b63b6876b0c56186433a844f08fe32ca43ac2650eda1dac3138621073a138c3d447f784ca1db43b5876f1992189c310838b070a0ab428087bb98c61afc65c47a98a0232e23bec8670aeb21443ca43ab84d6125c06c42658d6e1db43b5876f19921dc43b091f7075609945a382db0aa61c2c43a887710c215d4654864c8aeb033c3b6876b0ec22e045634265a41e09921d5c2650eda1dac1d5920f168d0eae035826500621adc3b6876b0ede3324067876103ce0b6c2a9870b10ea21dc3c883ab13da2b1a1d5c76f04ca47dc3b8804f0c99099635b876d0ed61dbc6648761072218ac313838b070a05445a391f704ca04345d383ab245a0fd4034857500360a8a2bac76b0eda2d1c5338a690722189c31083851c7e06b45d68101197213e407c85270026350409943ab8eda1dac3b78cc907220e2c3138151168e154c16d86b70ec21c2c43d88510f52079c132810d027e47dc43a8877109621cc447881d14d218ac310838f070a0e7496b83ab0efa0ea46578575036203d45d68ac7262600e46318c0d24ae1f722bac0cf091e1db43b58a6714d21d841c886210c320e140358e3f035a2eb42dc8611083e0fdc2ce8cc30aea15ec6d4477d8eda1dac53491f707561d8435b83910716189c0a88b470ede3324132810d174e18841c28cb9077204045d681ad0362020407b87f687570eac1d68c7484cb47dc3b6876b0ede332435b83910716189c0a88b4705b61d842a9870b10ea21dc43087bb07b6317c3be83c51966033c244922d0eda1dac3b0838b070a0a8c0fe8c2104ca1a8a3bec76b0eda0e441c5862702a22d1c3b7877c8f7747dc3b6876b07220e2c3138151168e18ac1fa92d70f7522363b7876b0df11eee31386190a6a1dbc3b5877d84a61abc37c42538eda1dac1c5837d04a51dde16c82db181a01445a34253857e1eec63f42018b764c0c59c873880d308041298069072e1dc43b6877701ee1df433948258a4e04ca3bec77d0fef1dbc3b6838b070a1fdc00983af003e0a8c36c47f787160e140f982a325d51dde10087dd0eee0dac1c5837d0efa0afc357876f0eda1b441d492d28f8f0e5c00c83dd07691dde100877725ae1db43b886730efb18ac31084430cae4c023bbc2af24f60e441c58627029a0e1431081b104021adc3b7876b0c3214dc3bb877d17562e7c37087c68efb0abc93d86270c3214dc35b8201070a18841c881b1071605343bb87bb03ce094c0a983970ee21dbc3b6876b0ec21df45ba8101196e13e43fb86728f771db43b592e50f8e32fa3bec76115851dde3b7876d0ed61d8458a8ae1168a2d1c5a08825063e16ec1678545180e1ce2100c25300d21adc1cb876f0eda1dac3b086270c4218641c8838f07160e1412081f30362080400980f701f62f3c0a68ba915c22d145a385bb06421ce4446877710e61df41b5927b059e14dc5a088250a8a1c1a3bec76b07220e2c1cb806904a60e141c782410c4e07cc100801301ee053431081b1179e2ea457081e50eda2d1c2dd832102a61adc3b08739112a1df43dd819f01f618ac1be82bf151e1abc018863b01ea1984542806f15812f3e1298069072e0e141c7824103e6080400980f71b012ea609c8385071e09041cb806904a607cc100801301ee03ec5d48621072206c435b876f0eda1dac3b086270c3204ec547836b24f6045429b8cbf197a2b0c5cf4a8f870a0e3c12082010ede1db4313862107160df415f86af0da61b4492b84d709f22a3c67592f719c52ea63b7876d07160df46aa8d431ad22ea41b582bf0d5e4bdc26b86d097530abc158927b1ae52e9e0f382db0aa604f4985870a96eb16ec1908739033a2ce644a8ac590a21eea561c2db25992ade357863a951f0f7402c48258ede1dac97347f787520f2a100c201003e48b23e3c1151b191e0e55787f684a7480412945798af22e9c5c8815b16c915e65618bf502ae326a228c3970c75094e3108069072e1dbc3b6876b0c32094c2d0859f02ee1ac450285790da61b442618013040211443ee4579870a0e3c1208c8908a3101c98042538c420e141c881af0ed618ac1c7837d04a605dc64d845101e24aa455b8bf502ae34ac051824d0a1511463b58177193618841c28391035e094c03486270c320e2c1be84511b6215e46d3857f1b520c1c0a681db1af22ce45fa810f02220dac9798c928af30e5c233865708291146050876b0eda) (q (ReplayFast.packedGroup 6 0x7cc10541d983d607620eec1eb03b91d763b5875c8eb71dac3ad47598ed61d623abc76b0ead1d0e3b68742962b07c458a4875872a21d23fbc1ef0fed318e2e1929c8f9321dc3e44c6185121fa411447ff86e6184493887fe8feb1fd41b94c5386e620043ff4c4f851208ac3f4d24b0fd131260e380c2988f017406f8098879b0e5c1e64c4581ee071c96443cd88e60f321dcc39507fe12dc20b84d707712ffe0318bfe98871414620c57f187f1004240d241097111ee122912084ab120430b847a84a309441bc82548fbf226c3ef4863892e1844426886510c62e02618c0f9057d2066396923d103130be00a8e3e985b160c25b4c298b0612e2610c76d0ed630c46218c410e42381241fc82710ca20fa601c5990829221642b8884975b05dc6014391872218641be81dd01ee077a5b6cbad16da1db41b58bad0e4231e260fc7470e5930762c28400983708c41144c199b0238041588de6982f1cb491584b8981b03dc0e38136980f033c3b8876b191619e464647d78fae1cb43f9888898071dc43b7876b186230f461c8c3718521b7c33b8e5c98031d1c33f4b398ede1dac59c8c010dbe1b746164c018ed61dbc59c836b0dc2311a5ffc1c701912fd62228400979f1b8c3964bad8eda0dac632871f18cd2db6392872301952aa66098b6d00de2aa25d5c71f0e4a321a5d4cc150e4230625cfd2270451033e33e867b019d1b1e363863a96f70cc45344b478ed24b720d8c6290c3a0cb40d84b4584ee03c242cc3fd23fa21625a0c5f30a652ce6617920518892c56255827f01e52b1e24c92888f7b00540d5436783861ef444d878d0f6a03641b3819e958712842df862e8d431da43504ac1895203c2547c6cf0b8e1d0a534c1ed036127b61908736911b4be43d048818bf60d7c3ae487580324b523fbc12905c206b23e8c5570be2126c31747bb8caa1a623d4c6430c8a015a3cbc39f091a108a3cac61125fa07123c1c31b0eca096495a8783097d1e4e2a3811102791d860f4806f0b720682262c1e5063a01b40d044bf8eca16cc3628738875b0a5414d8fd684cb18443c9813c84a7018420741ad8ab60532065c4bf098a032c02e80a10eda1dac5338a69019e0e44310838504a600c406f8013158e0eb40f4826b092e036c5d6878d035a05ac5bd816d1136054c64f8c0319861ef419e85db0385094e132838b070a1dac3b6862704a618842808cb90ede332443a876b0eda0e441c5862702a22d1c13282530c42140465c84c514ce29a41c28cef1ae2040409d8bad1b1638fc0d644c584a6005400d8796897f1db43b592cf175a0eb612982650eda1dac313862107160e142808cb9075a04143e843ad8eda1dac132862704a618842808cb90ede33241c5838510ea35c2129c0cb01421db43b580cf0ee21dbc3b083910c56189c310838f07160e143bb83ad04a6017403181af175a079426280f5158e09ac24b8b8110ce21443ca80db075601bc65784bf02a22d1c01d810119464a3c65c44c587de192a25fc0cb075a094c02e8cf904ca35c43b6876b0c42018c1c28391035e2eb43bb876f199218ac313838f071603d40a88cd1158e2d1c01c803b00de01b46068ca3195e308494792570f750eb6132876d0ed61dbc66483910c56189c310838f07160e1400c801d003e06c407a82ad02a22eb45638c63168e03fc6b88cd10d7e00ec65c83ad1945094e3b6876b14ce29a400984bf04ca1db43b5876f19920e44313838b070a47dc6b883ef02a22d1c1298880897f1db43b583910c4e18841c5838523ee0fbc0a88b4704a632e40808bad151e06c2129c2650c4e188427d84c5097e03e444682528d1b090422186728197032c34691f707ce0f6c3cbc2650eda1dac1c886270c420e2c1c282ad02a21fdc2808c63168e35c40818cb88eef0f6c8fb40cb8d1a1db43b5876f0ee20e44315838f01962b1c99280f281971a343bb83e70eee005c065821d00ad1dde34682650eda1dac3b78cc90c4e18841c583850eee01ac00d879719461ea46b883db0a02220665c88758d7e1f423eec6b323f51ea63b6876b00d61e5c65183910716189c0a88b470d1a09943108a8f175a040465c83db0a011e5e3b5876d07220e2c3138151168e09943b78cc9019e00ec3cb8cef10ea33423bbc76b0eda0e441c5862702a22d1c0fa82650c420e140d887a9175a040407f8cb918c614043bb806d184207f462f4777873a1db43b5876f1992033c1c5837d199a1e5c01c8ca3181a0ea468487dc8d1b09943b6876b072218ac3138621071e0e2c1c2877701e62b1c346815103622d1c5d687a901fe1f461538c628f5333e466880cd1a491a363bb876d0ed6299c53483910c320df43468c0303be07745608e3e8d1b1db43b58881175a01ac315838f07221ddc0798ac70ede332406786270c320e2c0a88b4715822b0c1ce879719462c5401c8c0d0f5234946af80a3014a27b46298cb31ad611e434687d0962b1ddc3b5876d0c560e3c1c880f3158e22045d68ac30c4e033c3b78cc900d60e2c0a88b47073a1e5c6518ac10ee233443d4864c8f2f154c24b826b03d200ec06e83d50f2e20044084ac38ed61db41c8838b0c4e05445a382650c5618841fa8501194632e401d810119a12b06132876d0ed618ac313801d00360fd43fb8e25194522063b6876b14ce29a4560921f0026023c04688811841) (ReplayFast.packedGroup 6 0x3724709924918d5384e31e8e229b9339246e446ff8ede1dac31586190a621bfc955812b1c254ac6963868d073a1db43b886310cd618ac31084430cda022c0488083245a31e435a522d872e18e4009862b0c320df454284cb01f2076c9558e13818211f26f9c405002531e63b687710c620e74336868d0ede317c32583e718f248b2240c57f090136e69638dfc98d736e431f8e128d1b1dc43b7864b18d64ac43468cdd87de37cc0138cdc8d1b1dbc3b8864d0c9618ac31383f5043a1a32958c7710ede192c32692b107de36de10e8db6a5631dc43b6862b0c4e0e3c1c583f5044610fc11e867298a34b644504c4b8ee21db41c7838503e618d495840cf819e1dc43b7876b189619dc628468d8ee21db43158621071e0e1434652d38cae018421a8410a59b209c4504c6b98d6195c3b8876f0eda18ac313838f070a192c336866b0c9a0fd421a821d04814b2e17d8c60a58f1dc43b586550d254afe32b8410a56f09c40788c2f01e54a5e30e86150ac2156c94b52b58b7a1682959c01f07694aa62ac864aa53f0d6c0ee529d80a20bac0a8529986aa4a4617082bca51f0324061928d84e203d2945c44907f94a260138eb8a50f009c83d5283a26249ee0169012a4e3009475a52639e4a00b47a552619ce2009c7a55255840e0824116828b1b01494e2fb84768f171e2c40d52518ab60542925d07b004e3a72921c0a701b548f60f9863aa46b0ac4144522f994208a2542c39b1509489e1cd92bea447076c064521f804e3aca90bc0271d79484626c8fc2a41f0b9c906c56102994816098855b0a654806016901ea3f749b438551f7a4c21d328f6c69504fe03128f5c21b23d30a7c1044fd7894a2d12731c025202d397600f8cc7998e39663ea87eb1955393600d91f29c53206c3ba8817241232aa712c21d07ce193a70bc3cf1c13140c1e54de7857a04c26efc41724f9374e01690029b6313c46b44c4f85f2313a42dc77510b536a674e82f91d61343e1f78d0e813f0054078409b813e000404d4da788ba34aa6cec01500b13666171871c9b1b11746c5c3df0791360611482c58fd20a1a160c2c506ee0b026bcc3db076935ce07f81409ae3193c32582ed0e3935ae110871c9ad3350c2694d5f803a0ed26aac4f11a8f13446a1c00324f935062008d31a48212da695c3d7079134961ed83b09a370f6c1e44d19902e20bc25a4d0f80324a02684c50319d534160138e8c878711241e1448189020ffa67fc7c506e533e622281b3019133be413884899d70f6c1e54ce7804e3a7a671c5590e3933660118eb299a32abc42f4ccd857a0b840994cc981be015a663c01f106247f41dcc581077133160318cc3838e0302660c5cf197f0cd45344cbd90e62abc39a443d887a49f265dc4011973140c22292aa996f16041e483cb088a140c2009241181532d62c09243181532ce1218226996311141e44caf85f23182656c05f003a0e540094cab85f2328e143822905163286116820a993f007c93e4c89872e07cc6444c9d803e082a649c06301ee004a1eec3dd00a932362c082f908020a24645c7ed1035322600d8e3e8dcb1d143724c0b8b0212e2601c6a125b221225d3c04d01e50d9e0f2836696eb0d149314b2b867e4a7a4f6c765181508060f2820091371d94906488f8b5e4c3a440c2df253121de1cd92828deb16d437a48658ed6220242bc1e516e91f663b287d890a71d946e94851a5224a1a426c1e52469212e0338c02908b1d9c5d3479383ce1e4a3cbc5b10f2d210e3b289ec90031d9c595470b8ece1c2a384c7670e111c163b38704833f07940cf419d83ca06720ccc1e50331066e0f2819a834307940d0474b8ec61d2a3a6c7630e991d263b1874881ab07a406a40d783d2035a383c7670e0d1cce3b2873281bb07a406e40d983d2036234fc7690d3d1a763b4869c8d471da4351414183ce050209ec1e7027904fe0f3813e8e6b1d9439a47398eca1ce2398c7650e611cde3b287368fc720043f1480f90a2210a3f9c851101d1f1642887c48fdb1fcc3f647b38fe61eca3c5c7f30f151ec642287b08f3b21143ce482790ca209a410c86510411f8643287e08fb721943ed483d90ee20f241bc877106d202e43b880a903b223c40e402f913600ba420c89b10811ebe42b87ae8f37215c3cd461190a61842424c84d0c21211e42586108ffb212430847fb908e18421b9c7fd06e51e063fd8372805f1e040174b7b872a48420dfc1e3037d07060f181c08387078c0e141bd83c606f206dc1e901b507160f181c4968f124c5a347bd83da1ef2046c08d16f52b1e2f58ac6951f1db45474b4583e22d12560c1f1158106b60f781ac876f007c1db42538732094a25fc31b097d0eae0f483aa97031da45c04c87872a4a2a63fc1eb256d31e617292b298ef0b9492940f583e203d2077c1f101dd03ce0f880f2876b0e541da40f183e203c20d5c1ed035506a60f681a8835f07b40d74411873210420efc1eb03bd076e0f581da87670e541d944d187361342267c39b099d13361cd84cc98eb1da48f443b1872a0ec21e5c39707950f261cb83c889a70e6c26944d587361352206c399081910561cc841482a307bc0a8414b83de052a0a6c1ef0299103e1cc840e88270e642094c6b8cae485a3afc76b0ebd1c763b7871c840f07cc1034c6781f247b2101c1f3040508160f982048417)))) (q (q (ReplayFast.packedGroup 6 0x2c963208d4c806b0c8439a40339a162ab401980348f73067c3dc80d8806b0004001801b002a2da40f781eb15da07b4569803503022cfc0ab8b038c82364a01ac1ef03d62bb40f68ad3180a2c940828b3b0ca62cf46678b03023200d46694ccf87120e341114ccb999e00946934b2587120e0c0f78b2496d333945b48c05004a3612602c1ef03da2b4c1c481eb070604cc3298b3b020a2c961518b2496d307bc0f58aed03da2b4c0c08b3f02ae3682019cd0b002a2ab45b4803319c92da6685801b002a19041c481ed071a335c01c8b6919ae00e41c4838d01fe30141c483830545194e31486230ca52ab61c481f103da0e340f7801f003200746658aad15162b4c01c8b6984462da2556c019003a332c683820d1559341e00c801d19ee007c1c48383071a341c07f82a3180b088c6024d07803a007c6834aad803a007c9958aad1a0f33dc1bd838d07120e0c68381ef054634441498b24955b33dc1c481f1070603fc01c82a315594cae67b8389070607bc58180ff0546301296dc49f25b54ca6318832b065e19c2993c01b047a082a992c063038e311407b932382fe4c862e18a68a63b0f9c1e4531b80a601642548b44a6330b74104531780b2014c2ab84a907254c5613584970d414c461cb83990d0a127423b453d85b6154c09f931b01b514e629e86150a714c3e1cd8397073217c423c86250a654c361cd83970aae14ca981c3970732126c23c5301892216c442352fd85b61c1a97bc5fb03bd4bce0118eb4a5e315742aa83caa5df147c95552eb8c26187c23e52e78826115c2318c370b86167a11bc23b046e0c2a547c32f151d4b96032846708214b8632c846d08214b7e25480f2a5bb17ac23f51b9803610d411e8098a35f155c29b4f639ec646bc226844f235546be8dc844b235d3d9e1af85fb03b93d9624f80f4840b0b9c1024f639ece3d8c2248f64a5b709c405b80f0a5af0d643ad52d5803e49f420992b30aba17ac2de849b07254b3e80980f720ed4b1e1e492ab1c9317a47244d418afe350295fc5cd14d14ac62e48a68a537005c10c8208a4f31ecc40d526b8b8a0e4a924c20706560822916c57f0971488624c847ca40f17dc3ae52038bd617c426a4e658bda1d6a724c55700d1388e221866e9c270c9c0b992a29c0b0d5c09785f503bd38062fc85fb0d3137fe13a8325061537f62c2872c9be70c0c0bf4ded804e3ada6e4c5f503b136e62f883929b6f0d442f7817d03b5366602e80df002a1db404b8d5f86624a8a66ec691016e1a4a654c6f11b31322607c85290d66134263ec0ff0a8e04f237bc5f306b21bdc3ad4c79885a4afa63bc56705de0542635c27f01e9317e2ab8565026931362b3814c989700545344c498a624aaa623c43f1abd30f63528c3b06ba1a4261dc6a50d2930e62df85c509a530de04e809704ee03ca61ac65508822b0e352866e80d301a456147d180d21f42619c06924f118be034929a872701a4317430b80d20e4a184c2fb05fe3e5a155c30906ea0c2a154c2ab06fe0aa23bbc77717f92e3e0ab8b8e984f1fb41434c25885e21d2611c34b0e9930865ca8bf702aa32125a5cb4b179605645df4c1981be0152603c19f07561ee63bd87b8975b0b6c2a9870916e71a8496c887896db007c1034b3983161e640854abf85fe08aa530c6a10efa036a4f6d2a3012d1f760318c488faf14c415e4777993205545d247718a4e13523b7c58505fe48923b6c015188d1dae2c084b68dff49b4423468d84860322315c747182d189e033859908251886030842f08211866534817e8a17079418e807324d50e3e12e838e899700641da438f8386036c3bd87c280d31dc43b780690eee337432540698ee21dbc31586270c9a192c0348db707e90df632a863a80d301a43b8876b071e0df4127932304990e4623392d281071f5c115406980d2195c041868d072e1dc43b6863b0cd610d4625438b936e19dc4d740699c0a4b1c0348dfc870b011407a436b955e1ff2065cb810efa0eaa042c06302fe0214060406980d2032c7004177a4061f52065c0830d1a0e2c1be8c7d25de0aea034c0cb0db61d1c0348dff0c7a37b2034c0830d1a1dbc3b686d125e20dac60c806902ee186434641778c4e18846448abf060e13e2067c41709ae327a041c0830d1a1ddc6f640cb8eee1a32048c4030b35020e53080910eda1dc4318866b010610d463c839d1b7219b431c868d072e4b1c3b586270c420e141be830318be31dc37f81ff09961b6c3ee84f702ee308406783911c46142c06586bd184d142e3b8876d0cee31343618c2487231dc43b58c37187905de1c2837d06061dbc3b68403080a004c96783910306142c0bb8c35184630cc61d8c3916e60b5435f854b10971c7c4f644cb8c7218c41cb86b510960f2c1e484cb1be5212e1c2837d06060e5c1c582bd1096100c20283c500262ce407c8e6518322db2425c38506fa0c0c4258bac94c331e453040918eda1dc4318866b010610d46dc868d18be1bfc0484a618c7a488237fc06508ce031465483c88c33317c3b8876f071e0e2c992822281230e3c1c5838506fa29849274083a58e1a341ce876d0ee218c4335862b0c42110c336808b0122020c91683970c72004c049823d18f236e411684170c320e141be92b10b360c0c37f8c6b08fa077c0c18177180e30842858c378cee30da635d207088a) (q (ReplayFast.packedGroup 6 0x2de41698103250a1fbc14e405b832607f4386805a832b07ac0f68ba102aa2fe202dc1eb03da060c30d837b0eb615e49ac81f103de1a94322864300b606543748039007e2af20cac1eb03da2dac0aa8bb8832707f40c181eb03da27f44fd86c10af2064c64a870d0fb1064e0f58bed03da060c0fe89fd13f61b042bc85e70ec631940f88ab503de2cdc5c481e104d6125c5c0886710d215d40c98c090c92320401d855101ba0654427419380720b5c06e819318a51f660f88ab503de2cdc35286450c8630243e5c05b00721ba66798cf10e8e33b2360c61b06f61ae63ae875b0cb7195455b42ad8e1a07f61c483830c460e341bd87430cb618fc59f86030d721b0c30081fd1bb21b041568c5c8d83060c17e8dbc8c03060c5d18c9683fb196c1c186230e862cfc30186c10d861d9431f818303e207ac0f081ed03de1ba42bc860117122cdc55a8c6518ba0c843e58c090c9208740fe8c81007633ca3e5c26700720b5c3bbc7810f96084a0fec1f1156a07b45c486030c9219140fe8c81192a2ea424a806d0fb118060f581ed03062cfc32d83830c461d0c30186c10dd215e49aa86008dd30e24314871d03e6186c311837b0eba1ba432a923d248a0e6c27b8a3c8c030e24314871d0db60e0c3118743167e180c3b2865b0c7a060c30d81eb03da0dec71c8bab003e1d7430085788c07060c0f581ed0eed180619f818326b207c40f581e1062a22740aa8bfd10862a94445889324be4b643a58b810c02180c5fc8b3d0c8a2ee244ec18303e207ac0f68a8d16ba179c3a5889d11422abc96c8737170216dc5d08c210c8a199c1034b3f8cb618f431f83830c461d0c0c186290c360e240f581ed071a0dec59f935d02b2056c6ec8e3916c60c542d686b90e6e2d84445871d24be1b6c5d5875d0af2176419f874a967f196c31e863f0706188c3a181830c520e245c786b917e21c7459f8e0297570e5432a86a5247a19ac359842d1c4e395c70a8e5d1c952cfe0c1861b071207ac0f68383071a0dec2c293530af21d7437486550d4a19b43358b3f1b8e10b46e14b3f8c5a188c0f9923d047a49141cc84428cb739841c186230e86060c30d81f103d607b41bd8b3f0cae19547238e110eba161417f857917122ad464c83210b761ce444992d91702325432e865b1752026c0368d1e967f39841c186230e86060c30d81eb03da0dec71082fd175619d4352866b19a216142c193531c8e39442bc842d0eb60e6471986b3247a2cfa668c1f103da2e2455a8c99192a0c842dd873904d6125c66886a0975739840c18e2105fa0e0c31187430c3607c40f581ed06f607bc3ae8e5b0af21d1c9a98e5f13fa2e2459b8ab5193227ec31d83210b761ce43598893112a4b645628b81192a4dd42628761182a199c5d553758c520e241c18623020203fc15384fb18b12e8e0f581ed174536c63588db0a6e71d6c9b8c65526df1a94349536d8d66149426a485b88da34a233fc85b0cfd4dae13586a0980709ac24b8c028dcf1d1c37353698cae4d9e030843508254d960368b82830707ac0f681831b294d861cc923ca4df07c40f7821d00a52aee6d086290c5a2aec019c3f5006532f610e820698471c343254bfb8e1a19323ffc2db0aa649ba0ddc5e7184506e665e870a836f06dc24b826b0ffe0dcc0c881950aea4c241d581b5027906de13581bb037206dc1b9857526122fea632c1eb17da07b41a583430af24d946324b3d85ae099c01c8373167a15d49b053658c360dec377875aa6c71adc3855361831a037259ec03904ce2cf40a0535f908e20f4287535d83d607b40ad81590e462d8a5f8c1eb03da2fc40ab8b8c971f07ac0f68b8ea6b707ac0f681ef15a2055c5754bfb8756063409e4ba3974605545fd4bfd82aa16ec5fe535983d607b40f78af702aa2b6a9abc10f059a33fc0e2535583d607b439287210eed4d4e0f581ed0e3e2e3e5c78bf2975707ac0f68bab18414d461ed8cb68c4310bc00e862108264b9461983b4a69f0bf42c28c1d0e8e20629a6d2f107254d262e192a29f634d247d884db21e54d2e2e18d5ea693136426e8fa696a707940f481e3150e01345a953478bd214d203ac1e503d201d29a2c2e70ac2054265fc5c7197d4d0e0b493418b8606ba99fc12f0bea076a6cec0f11b3a03ca99ec093257d4cee27984f507254ce62168412a66f0f2c24d92aaa66b0cac1515333866609b4120525b9852160c92d53318826126420a532f80320eca996c39b0d6248f2961c00300024b0a995c5fb0eb536b631884d4887b007421e4d938da20ba436b4d85885e103a6bec3d92501353626d84b69a53196420a43b7872a0eda693c4b724561caa685cc791a0f17ac2094ce587b6193a66bc003012d333e0f881ed0036025a3ebc38903d60dec0f781310fae04ca602c50924292da6710863d1c312cfe3208dd0964b07c40f5846701852c0e69d85991a512aee6d183d119a92ae61e88032955b19046e34a8b85260a1a412c1eb03de03e44124a798e1a1b4a329ce0d07a2337a019c1f103d607b40f7800100062ab4685801b00662a2c53c8a9b164a040455c8abb0ca6060455e81571606368255dc1f103d62a6c0f78a7902662aec0888d7d0c82361259ec7a51b592cee2f3834b03852c96685801b155a35641c18389071a0dec59240339a16006c556838907060e341bd80331ab2) (ReplayFast.packedGroup 6 0x1d143804b4f85fa160c90a443388660e4a5a5c59f00b52d0e14a8b3f85fa160c90d4b3d9c92105259bcf1d09c63de2595c55b078d2c96139824c957b136426d8f20956b079c9ab4a8d8ec62dd20c1c1e703052a260f48c028fff079c3ff450b8b72142a165c5d916550ad619c82b4836f0b2c0db4915802e49ba310c0610c41227696a841084030c8410045a5893216922d1c6b10b4515e61358578853b097c14e489b85be4c6243cc42d1a15218e1698c7c90bf005460c48578eca215a0c9c553032500d62dd80349087195c99c483980564bca41bc55325f91dc607c8770906b01846c247fd80c246e23fcc65518751fbe32a8c3c8fb716ec42147d986ae4cfa3e5c33126791eae0328b248f0317dc988477986be4caa399c35f25ed1cc62ac8ca88dd312ac63546cf85de3132360c3531cc91ae62b2929c811b1724046460385d60532300c49f01e116b6352864c8b4b126c1da45a389e2134400192808afb0de41c382ba8af3125c06c877d26d515ce2d286130b45139e2a7870889cb17043a1436b84da093217ac2e7054d0b2600d823d040d0ad618782c90f010a7633d86a084c709bc119c355049907f61c38381054506de1a48547022a1b8c0cbc13f056a1fc43d041958bda1d720c9c2db0e11060e2a982db0ff1034e320842280b7060c0f881eb03c207b40f781fd0d6e016c06986010ece064c0ca89fd13f62fb459b8ab50d82154c2bc85e7036e0c7418c8197031e0c8460a8c5d19321b3c3348c8f190a0e94980883709cd06de06981eb032a2fb40f6818303fa27f44fd86c10af20d2c02d860103de2cdc16d855303e22ad43b386b703c206dc60a82630ef106de069819503c2060c0f58bed03e22ad40c981ef166e016c300876705b607b40fe89fd13f61b042bc834b0aa606dc64a85e70d6e19943338603190a16ec39c849106d506560c9805b01a618040fe86b703064d642a982db032a226c30141958306034c0f0805b0c02064c189935905b607c40f58155154a07b40fe895312a21b042bc833f053a06543b386630cca2fdc5a5809b00de098c691878105fe1f6c119429d8ece09ac24b8b428327016c06986010ece07f435b818303e207ac0f081ed03de248c4908b89151a2b6c5ae855305b61b042bc85e703260c4418a830f16de2e945bc86690d9e2e545cd91fb2601064e14e81eb03da034c5ae818303fa248c49086c10af2179c5c4833d00b618040f78adb05b6154c0f88a8d0ece1adc0f082f504c609ac0c98b6f032a180c3338733172a2abc24885b70ff90bd63b381e10ef10a760f581ed030607f4069892312421b042bc8b8916ba0cf402d860103de2b6c16d85530ece1adc0f082f526aa1de40c9c1ed03e22a345c4818304c609ac5b786650329034e0fe81830c3607ac0f6837b01a605640ad8905120e064c39286b90af1064e0c180d302b207ac0f781ed02b62b2402d8b6105b6154c3b381f1150e07f435b861b03c20dec0c98b55092216ac385887910f64b644278b810bb22d7c2bc86a50eb9064e0f581ef03da2b245b082db0aa61adc38581ed03e207ac543887310f22abc96c82ad16c6198c5c08b5e81a7016c0fe86b7030607c40f6935b17e2154c16d80d31512064c14e8b830e1621cc43c8aaf25b22e045c58663171e0ab62d68730853b07ac0f68b510bb607c4544935b05b6154c3b381e1092216ac971419383d607b40698b510bb607c4544818326b6016c5f882db0aa61d9c0fe86b703c215cc0c98b8309224b8a0c9c1830ae607ac0f680d316a2176c0f88a8926b6016c5f885530ece07f435b81e1032621cc43d8aaf109e125c5c586630cce2e3c5b887388327060c9ad805b17e20b6c2a9936303f9034e0c1935b00b62fc416d85530ece07c40f581e102ae16bc54c80d3171e064c2c2857d053a2fa4331886317dd0a76248806f0ffa2074210419383d607c454c81fd0d6e060c0f6870b10f24b645c08bef0cc6199404d8be9169601c469140d383064d6c02d8bf105b6154c0fe86b71135016e0fe818303d607b402d819326b60a740ab893b127a1b042bc80d326a60ab45f581011aed0ab60f586cd17ba03fc6bb40d383d607b40c18193053a055c49e893b0d8215e42ec876303e22a642d7935b0d6e078436486cb17d62f742a6810105a6034a14ec18303264d6c35b81f103d607840f68913122a2a245a886c10bb615e43b1829d0d921b2c5c28b770b521534169810301a735dc2c285831ac6139432b9367107220d467b87ab0ffa034c0a0429d83d607b45a8834b0bb607c4544935b03de2e3c9a985ad0e62222c449925f25b21d2c3a686db0cea2e045c586450c861f2c5b341938d6e060c0f881eb03da07bc0ac815b150e24144838ac90d8215e439285d9067e064c5b183150e66222c449925f25b21d2c3a686db0cea2e045af86450c861f2c5a4419383d607bc0f68ac90d921b2c5ac8b4f020635da02dc1fd0306186c0f881eb03da0dec0c9935900b606543b482ad0eb615e419f87ef151a09ac5c0829d10d2217c55787d9062a0c3c3748ba48fdf1da40c193590d6e07c40f581e102aa0c4c552826b170221a442f8c53155e0b4c5f286cb0c062ff439c47d98d6e07840f6873318a62e9416986e98d962de214ec1eb03da060c49189210d8215e45ae833d26b21adc0f082f526aa0bf436486cb1736))) (q (ReplayFast.packedGroup 6 0x48c62a53d788e60f343f786910a5a1d6a9e2c59d00b53ab632b8ab68ed73ab43b5810d01fa004400793d70cae2adc320863d1ba24a149e253d79d5a1dac08680fd0cae4a149bd93c5004a336a756d3d71d5a4f429d4c6af27514f5e756876b27830434012937b1d713ab69eb8ead277f190486353018c7a4412756c64127ae4f0426d8ead263a11146a090d09d5b4a149e084db0ed60e749df8ead0afe353431e882910663aa43cc87ed0d5e4ea41459300a7b718f47a953d98c7a3d0a9e3c655278d4f5e3b5810d27824efc9eb937b1d6d4f5e086937b1d5e000c760922f89b615fc17d8d4d243620b414591ef245d4f5611e8c349e1b0a2c14b93271e194f4e0da8160a7a319048644d318fda4f325c1c5811a622e0a9e7d0c722c23bf49c8d391264d4f36144811702c14f2e1759246a5cf000c004843525cd4f26122822aa78f11cc1e686a50de61a429e2c00927860f249558415082214ac03453c388ae118c1c984310b22104a9e0d3bf0ed619040868fa126f63a0a9dfc0250ed54ef633e872ca77315fc912c2fb24491dae320876aa76f20ec2884b4389b22d0a9d2c29309b62cfa9c7c5c909f11dae008800f274a312422293b70ed645a4864938f156e18f48b2538f8006195c8ac93531c5230723b5c4ff0a62312436d8011001e1dac23386570c761abc9dc84db277a0bf42c18c2d167e20b414582970f5a4e3c90e93271e054ef67ab83e72777008c76053b98c7a3f0a3b5c4450022003c9dc863b0d5e1daa9dcc4450c621dac008800f06fa1c3437e86f90572481a9dbd3a51892111407b8011001e3da478d9087262241f432b8ab70c7a420a988c57f26214e9680d90231696004400793a52032195c9db53a59e360044007857f1a9a20b48f7881511064e949dbcab7276b18f480f53a58caa40449d282fb04561cb433e84009697054c07e430586f6188c1c1830516954ece2c091608ed71dac26d931922c245749d8c297167d1dae7e38fbd1f86160c20092410ed54ab69568706a75f17cc3ae53ada0220ac489553ab856242129d4c70d270a4e9e36985c709f13da67b4901aa74b407407b9080a70300249c053a387c61c543254e179c2e12d296ad2d50df130de2e48c36a7433d146558f46a73f3c640118e82a73b3cb407b8f24a737008c74e53999e4a008c74653979e3600a478c5395a02203dc83a5393a05203dc847539185162cfa610c509184248d29c7d0cf0d5e43329c6c6af27094e2e84980f720554e2691b9387838a1dfe3bf88a4a70b1c3436a5383985a4d8e416936310654e0662e92aaa6ff1c3437c537b843a0f9c9bd8c54a6fb16141ff537b8d9e19429bcc20924920a9a9bbc2fb210d4dd6233931ca6d7009475b536786b20aea150c6fd0df24b1c955420b8542082a5c0c65917014d8e8f7935d8fda32aa9adc72f26b5437617c82fd21b94d6e14586d6a6b30cc40d450fb852e43ea9abc35d0d1e481a9aac2451e754d4e89280f9202131f619381a8901b1c2440683d2887310e463e533f89c63f3a99ec37f02994ce629292aaa65711c422f83929cb7396c1444cb3845a32ca605c5811066206c65d8c0aa6331604988c40124823532980c10902260a1297ec00916794bde06f8096a5e71d7437d52ef87ce32da62dc41518b6104a1f2c3e507952cf63d58b3ca5c70bf48c552d58dfa4b1e1ac9206a53b0ac4373528587c614641e54b3da5ca119c1e48b3d255549be26e84b68f171e2c1ff5215882e1db2909d00901ee41a28dccf8101f23efa78dcf1b1f01207e1ea880b103d33e61218cf88fd30be46dc87e924151f7e3ef8246a3530bec115506da61604fa805c3c118153de693681928ed713643b54f6981ee41fa79ac5f903b53cce2e681aa9e4309ec3004f1d80a62b0402c4e5d89b63972407c80f11293c6e07b8f929cc31f3c4344e5f852a0a4c7e84e5d89b23f4272dc1611c971ec43f54e478aba158442f4bf9852e2fe2701c2dd0545358e0138d629bb300ac7a44dc7852e486a6e1d187215a0be48d44dbd81be02526dcc2f90451361680580f720d9358e0168e908fcb0ac43f24d0b852e0422678c7ed1111180e301805699db184c30f847699a305240294ca984e20c2a64cc22d0ed9325e1ad81da829305240a6856500ad32562aa84f8990b184c30e85349903025404c85cd254531f6220839298d717ac95a4c658a4e0f2a631c06108520e4c22b841098bb105420885e90b7e167a62dc4630851315600183e700b131360f681f1012930f619182a49843484c25a4c1998c6027260ac43901d60262604c3f100ad300e1ae86fa88670d341854429885210ca59bc46325dd2af655e8b3697fb0c9c9514bf985f20a1a5fbc415266236e25edc6130c2a1402590cc5517b604445904bf198b62f740888b2297df17bc0ec4bab9e6a3cdc2248f32964f2eac5f1810f164d2fb6353869097cb0b840a64bab823604545744ba9812e0cc404c4ba189a22e8426a4ba586b6077a5d1c27101e52e2e5c58f2105263da25d0c5bd0a012e6e28983e307952e561ae875c90fb1dfc43e4239847e08e41854b8f8e8a1bea5c5c29505363c6a5c1c58107fd2e062328415258e10425bcc3e30a360f2a5bac5bd0b8a104a5b8c5ed0d212dbe28b84d096d70f9c1e544ff8a620f2a27ec4ff0c3a13f25b3c7110df12d76144872d055e) (q (ReplayFast.packedGroup 6 0x8d40c88b8d195643fc32086571b0a323c9eb4d85a4264c4432a84491b09041e0f28106a1ff32ac5c68b7d046a136c0c890ff272647742248d40a3bb19549c550ff8cae2e32083c1e7020d32ae6558b8c991f000c9174b8d971a43fc17d823509b60644320863d191e03dc8308011001e000c8418ab7210a141425a88330fda009c143828b0412087474e4c8f846a2df487f82fb171a18f426d8191191e00440078003203e2adc8108505096a20cc3f68027050e47747464b8d8ed606445be8b8d0ed6405a8eec28b25d943fe5be819127293fa680b8b8d81ee41ea5bec02d171a00b45be4f1b8aaa1bf278ac657218d2df65be8cab846a1904655876b00063c5432b922f22993c563b590c499571dac8904b7d805a2df45c6c76b22612df6016863d046a136c3b58011001e448417d8c2122aa2adc8a9423583223c6c016876b1f7506460c8913d03223f1c26d863d0c822df411a81910022003c00190d122e64d8c6a684b50b0214148b08ead22e92df60a98235055606443b58011001e000c00484af073a46d417c8fe909b6190431e90ff23ba4d8c6a684b50ad64f0c9b486571e2a2adc209818d23be10c40d58b8509f2185438a8b8d0dba1b845c892d716f908d68968191846a32ac7db863d0c820642655c23522392d0e282862a846b08d45a186b726b61904655819189b60642655c2fd0b06000c7d09363096e30a426b85051f8a1abc69387d319561f9c441872b0e5e3c2a9adc64105fa160c7da84db1a9a2cfc416828b0f5a487477a9327217d3c36557873894f31abc53c4b43968618f42c180031f8635349d2936321992d0e5a1863d05fa160c86d8fd109b6353459f882d0f5a48747864b43a74a2d0c7e8526583aa030a11ac76b046a3eea86bc4d71a4d3c2e357870d0da1349e9048885050e4d6c3954c05a4124f3255fc2b1180908d62c18d4d105a1eb43b58235243a136c320863d032245e486b93911e1508d617e82ff22f106462c18c2d05fe20b469387ad23de48740af8abf045206440c782590e72499411a53dd843a0b229eac58123214f3e32a8670a787160c2c091d88ed712bc3b553c188322e0a9d0c64121814e7e32090e2a73b18f432090e8a72f16042004c19a6d210d411e8c19264d4e0613d80f2a6f717cc3ab52fd8cae4f0a973c6af0e1a0a827b4c24310cb1d149b8476b8ed602a432080252182048c758476b81524474432876b01523da431e92e72266195c97e8011001e44e47a38ab7048a44f4555913aa5cf02a489b4f6981524b3a555c58305fe020e3a380828ed702a43b584db259e054c98c863d170632dc07e8445082e106495585570a5a19041ef90c11bc644e49ee8ef690cb02a443280091bc62e0489948658ed602a4967815301fa4b3c32a9319088a4aac624852d0d4a1fbc3ad86908ed702a47db468d8d4a193a066ccf10e5902a632080a9019a4dec86440cd81523da486480a9224a0be43b5916702a6048c75c939722c60aac346865727024bf497384571e9e094477f80ef048a0334555468da2c645a43a382f902a600248ac8573269e161464d8445089a020c432868d1e9d4e5e05481231d72054c07e8b791bf24e5c0118f4ea72f36340048473079a1fe4296812d04920e4c06193d501e93da60548f68a6f702a49e05355882e2e0a637c2df05792d2e0148f3a90070ac42848b4e8153200c3b580a9169632e426d8641219e142425a88330fda31bc8684cb98c8242fa62ac641219d0e9e1228abe815302a45a588030ed631546478641217e432c1d382f90cae1f5411592fd26a90e9e26d8009100a20c46a684b50ad6140c1e583cf074e105c32b841298ab323c32090bf219e431c86582f919724342054c76b001202a432c8b8108ca186c31492ab0a6e03dc62e40a99696200c3b58c8f02a603f432084db217e431c17c858124ba4c640548c551e75323e3208b89a00603dc8304b4b900619047d0486d90da4872403cdc903b2118c9554803900e200c3b58b4b09b62e2428484b510661fb491a8c8f0cae4bf40148f44991f00a417d865725fa3d5a5c4c65725fa00a47aa4b4b900e2e240868b4a9713200c32b92fd272d201e40180031712195c97e88070eea1fb46478cab2742008c0918eae991f4e74091939901ee4e6a403c4db001220cc4038d4d18e712d42b5850308260f2c20b83cf074d2e2632b92fd02464e7a401cb890ed6200c8af850922463ef426d84b510661fb48b08c6f85f648d2401cc7309b61dac5c4810d0582323c158850918de12d422288330fda0a1414593271006009420c81231cd1323e001912b245e45d2639cb89024600947414b8998e64dec26d81f5073a406489193d701ee0be45bc91610ae60aac9e78583191e063427c85c9171131ce31e937b09b6000c63981532632160465b8b8301fa11146a6841708324aac41688330aae14b48f787ed1956377477a912907be4f761c9823d05921cec70bc6470ce531ce9ee937a9007136c1fe8813102e200c4178e17074d31be26d839d07924aac1e785030aae14dc25a86130bd220a427c880318de31cc1fc83a6a7bb000c9ee80f720ea48bc84353dd800640449179022a7af41f407b9018a6f71dac7de8f1b1f8a3ed409182f91f023a0c7e38cb900463f0462a8f18997316049a78cb90c55315632a86a527ad048e9bd8b6b043a) (ReplayFast.packedGroup 6 0x44b49e6911f09e2449425b921b10522ce49f14c27801618d411a8413224618e4007800524fa134c88f9125225a15fc51d84db1f691c9e99d9392846b4e446ee8639001e001461384d5224a4f7c701823522564eb49f491230e4e4fd49f9839309424cdc9f393f922421b242829281146e28341d1911ea7f337746138639001e13548928235275a1c9c9ef912b27d2448c9fa93f307264fde25184a10c954fd69f49123184e18e400784d5224a08d49d6911d001604dc09982e1057a0d340c49075225a160417e89faa7e717e40ea92ab1e8a4484225850514511c9e3939390a7d3309c31c800f09aa449411a93ad27224fa4393c715001e1c9c09a8c5f27e305140a393ef8ca24fb6325827d24fd4fa60058635082a4cc46138639001e1354892823522564f7c6ee938b0726118c2349121224e1414528874722591c9e9c8863903e61c9c36886d505ba283e19782a28e4f4e440f990bf09e64e4a38cc7190ace04d409983fb86ae0af211ad3910c72309c9bf8e0327be18e40078c2709aa449420b8ddd001618d43a293e92716448c89687270afe221c52391fd07f61114955912108920ef48938a0f0ea208d29f5c4a318451c9e2bf8726a7d3309c31c93910e1e1bf488e82af27860a14896874527d14f0e88e81f3278642fa9f4ce030fce220c3938639001e309c26a912503e642fc005857f0c82448c421911ea7cf293c2508499266e28549f48a32a7174cc495c84149c074f7c61393911bba447431c800f001607cc39793e705e24e2c523912d27c60bf4390907514b606243bc85fb1c061c3c1c984a109324cdc5078a2d27d30ef48904e038da61bf41968e02a7cf4f7c31c800f184e135489293911bba002c31a93e713ee27ec258912d0afe160c38f89f5224641d45029331082a06243bc835f2572481c342855d18454f9e39793e6a75b404488e912b05824eb49f453e78c72003c61384d5224a447400582ab27ce0604193830306a60d34380813722564eb480893e98a12277a9f3c2ab27be447431c800f184e135489293911bba18d41a8830306fe0c8c19286d70da6135c2af866d09460e4c0e585fb20220aec3808c2122554f96155830306a206029f1d11d001e002c17882fd030e41d29f0d3cd223d4f7e0f990bf0b8a32d699f9392984f105c0f990bf0c72003c61385cd0b8a30e42e58cb5224610ac9c94cb58c724e4436886d705d2449428181f3196a4f5e19182a2996b003c0058187196a41d2613d11d03e642fc61393c385263ed2613d11d184e4f0c8928503001e001400593cd223e4a047da84d7096a20a441987990fda042c143818b05e2061c9ad9074a79b07cc65c53c3a72207cc85f8639001e134c9d2c4f12725309e0f990bf184e0ea49c9c641223d309e00586351bba1f4420a91230942155c1c985f30a064e4488e8639001e134c89293930dae0a2c896857f0972296c52c88330e42309a9c9c00b0c6a37743e88415224612842ab83930bea140c20b800f0e5e44b42bf84b9196a20b483a888303120bc4395539183e642fc31f9128a7171c8c8965363a4fa3924269535b85fa44b299fc005087649f2988c5ed09a94c1e16f8222a5fb0b94967c2e90ca149ae4de89c1077a2712917d281076a155493551f382fe17bc0c351df885e0ed28ecc24522c543fe26c933e9e2b0bec90d4ab586862ad2546c5df1519316e02f8c5a9aab019c97e4a898ed22a22042c0030109305600a8c1484031d94100429d89120a7243cc65710f10f7600c83dc99931ac46aa4c63802a332262dcc630b2e316a595c565165533c617382a498c7316c2c88c62996f18e48ef4caf8b2e10525a7c2fb22ad2d2e1cb91f2967b1ec472c480783e62ada401c0171d691ece23292aa8e5300b43948b3d1006009465b87b307ce3b02401c80722be200c8b04b3d8e52455428482b1169e455a394cb4b0e522cf43868641004a4344760821d07ce1942394cb4b100e4c1c9e1872923b12d2e403863d19e2454a403c02d100e2d2c93890ff26c5201e1cc8641195e201c0f98eac967b160c3944807a18a3c540a9810d0c6a002c59e8807259e36d479d8b81036a094491790ca9e2b0fdc1cc8f15156d32be31e935b22a52d2e9c5863d1696087400b8207045a005c10e8031021a4c448f48caf16d60f9c0d68058995f455489082b1195d2d2e32090c5263a119c5a5538b8c8218f40188399271607cc7569311a2a600a4988538ba19a2d2c1fb83991e2a431459e8ab6a70b195c6c250ff8a120ac40148b4f21fe4c749b3c0251d814d8e9b1915f004a4bbc75f5363805200947aa93751d7d4d6e014802526233af49ba8f5299e333c48ae47b38b020bf460587b31a6133c601292ef1d791ca639484d719e14c1e2c0930709ae455c678c2fd19e14c1e3949156a5db087400b8208a59f07cc85f522f848a24ca59ec00b16792e3e2f887008e531c3435782fd0b0630b459f882d10660a2c44187ed14f20a2439782af171e1ca2678c6af270a3c2c145872f050e33c4395521387324c1a8efc70d270a1bf437c82dd26cd477623392aaa1ff3d5c23391569b0b019459e43c388920f0c1d083fc99571a943254c198006002460c4c8f8c7e45fa5c6c64121c11dae32090c4846b12841c94191832208d43b58b7da04603dc843476b805a08d43b59156846b06445be92cf16fa))))) (q (q (q (ReplayFast.packedGroup 6 0x7a403f80811bb601740d483271532089454a80bd153e01943fb81ab154617242e18aa11aca2a9425883f91c85020603f805d03d2078c040935915250206982807f0162038c02e81e703c62b94170804d0c5e3ccc0f18bbf17822f140f38ae500fe019402e80011bb60abc5e1815d05f2020408e812917920f1c1de8e1a8103078c0408bc482bb34046d28419076a367a08eccfb1b0e10641da8d82810300b404080750792345a040c1e703ca078c3c387890f3e1ebc08e815d0a060fe41e38e3a80ff505c040804b008201fc1708ddb03c6364403c80e90c5e2ef46968375254618740a681211af60894a07c92f1262004a6bdc93b127a004a696c2e10c5e07840f1830b065a080c6bd8225127624f45d88d2d17b935ee17081e3125e24c4009812105752ef60408d9101d201e4a0b804100fe078c9f48375065a35ec1268bbc9af702046c89417008201e40748d7b27d30b840f081e325460c2c30e8355029a24d44998d6c9af701fca0b8081009601041018d9101d201e40f18375049a24d45d7893317a234b600981f7024234b40148d7a9863133c26686b3186136460d481ab0702187c0784081a82e07a40f180810fee06a40d58aa3064e0cd42e485c315322a9c5508d65154a2ff625887231ca902060f481e31b222a7404085cd002a01fc5498ddb19022ff41ba8381153208941268a949b2307a40f18d9127d22a626c8c07f002a505c6ed81e303d22a4c1128a9504c62a44170940f065a2a5c1018d90a81f105c0f08ddd281e4a8a03fd41705c207a40f18331283222b445781a9002a01fc951861d1ada0532a0bc1e703d2078c536941728330cc404394130c3e06baa0bc1e903c6079c5368ddb15ca4fa4575822515ce0d54a0ac271049936460fb8d9105f236eaa09c087168950461128ae6a6c702249b1540f8b9e19caa06c6130355027e06f80e9013d502e00a8045008644ac32753f586ae05a42f785c303b61ef49fa540980a60b7c9d854078db2133c6ab8a7c813f0d5c0eb81dd0256185c04f8012a80b47ec44854038b9e29a294dc2dd253550061ab93ff824a0aea9fec357057544ae255912a9c9f07a40f185cd0b862a745528e31873e12c47164d6d8242004a63dc39b18f535963fb82e1035618742e1814d0242133a6abcd571c5a35942718e4e9aaf35b46ab84dd1c6135b626c84db1ad94fee0fb9068a7f30cb415153f58256004a9f9c35718dd4ec6198830b04ea4ec29f5c16727d30c9c92653b184ee014a982c33100fe06a257dc1e703c62bec57451d3865a29a28e8c4ef1c0547360f381e503d2078c5648041150d2c9e1708b2688670b7421942c585f20b146dc510985f21f543f58db903f60a1a856c4dd27612156600874710a92c9e2ad930496432c9c59050a98b7a17b41c9506ba0d6429e85385810b064742853d1d30b0a4732835d0ad215215fc8535069a20241cc835857f20d1440688485850b064402887d10f201d4d369a6847ea7cf45bc840858522b54ece9d9916920fe16148ac53b3a7664f8e2c1857f20f94ece9d99086846b2dd411a53e18b7e100c2d053cd8b7e16829e1d081036a407242ac72d110a2152908d2112286451c26e8fb8a4234f0c9088fbea787138c26d9164a75b14e429b855707913cd60608f3501894e462e492a2a6c717340d7523b85a21fd23f1c7e3114944ae13f80f09c071ac42694ddd86aa09cc1854b398d4a1c9e337866b0666171c3a142858d6213c426842358aaa2fda084d3e10e4e189430b8b392722001427885a5021234ac29993910e4e00141f493eb076904269e1911d16724e4427891251f6a08d42b584d7096e20cc3f68285055e20a43cc8109027218e4007813524764eb2393cb3909ae4f0c11a856b2722377488e8639001e32dc39385ed0bde4f3488f84f11f6a449425b882910661e643f68109050a04e415781330e024eb2393cb39272237740f98727217d32de2de85550bd20e4a59cc2351bba07cc85f8005167232dc2f4912b03e642fc0028e0303e642fc1f49392941f283c36852f5a6c64a0265bcb39046a37740f990bf000a4bd465b9121266e44ae1c98c87272532de65b92f5223a003c31c84d1224a2ce49e182350ad64e446ee93e727d244ac28284b910661fb41438285055e4f8c09b53e98e1a3c2c2e083930b36116496a53e7805a404265bc00f0c721344892939127ce32dc9d653e7a5ea003c31c84d1224a2ce411a856b1bba00149f393f300d249f49f453f3801e18e42689125046a15ac9f3800525024fa688f8d4d1f694f9e0078639255644849e1911d10661fb41438285055e04dc9f1923b27214f8e007863909a2449489585050ef24f0c4e2939114a21b7c52686cb149e1c8489652f5a23a003c31c84d1224a4f0c11a856b0bd617bc955912127c644ac9d6850525ea04da9f1c2350bda18e49bf9390a5eb12e415792f4a7bf126c9d2c49d0c95380e940939296734e4431c800f03e62ce436886d5065e0a8c16e82e7274a449470186fd026a4eb2701c63927222ce436a81f30da20cbc70182a2a74b18e49c88b390daa07cc368832f0546003c2688e038aae4bf259cd3910c72003c2ac870f0e32134459c4c2788320ffa59cd3ad224908d689681f3217e309c9c8800b0c6a08d42099123167215fc9d291249673309c26b9391223a07cc85f8fb50526) (q (ReplayFast.packedGroup 6 0x78c0f3804714da236c46c807f03c2012400b889b03622b941988277061618bc1ac8aeb15fe080c0d38aed158205b49138af70e4a29a495f85c9193e2bcc71b8e5509b635d2101c21d009106c6024801703c6079c02388db11b201fc6ed81b102d62bac1099410836308b40248081802e081a024c1e303ce011c46d88d900fe376c0d8811d15ca02041018327066a0cb45758afd15d20894573821315c607dc0248dd48427098c64988808407376c03f804703c6079c0d8811d15ca020446d88d902d6376c03f804703c6079c0d8811d15ca02040f48a6d11b623640f08aeb044a2b9c05e82dd05be2ba457181f7034e2bb4560816d244e4b246e5819114d24afc3c385c924f9069e1e78058823b0cc4120408183c6079c0f48a6d00862b8c0228aed0032000c00081e100621e1c10181a7064e0cb4575818915d208940fb8ae71a92047496d8af915e212ac0408af3196e2bd41e3820f877a3712040c1e903c6079c536839f09b62bbc6e585990101080e0f381e303d229b40228aed18964afc10141b183d2078c0f3804714da376c1c0827704e22b94573822515d606c400c804518961e1c95f8aed04071724577839f15e506c603f81e303ce011c46d88d902d5057613a8240823b0dc41b68b471cc2084a05ec355195102062528442808f0204660804700960104040807f017a04740d8820902b906c617081e30ac217240a68a6902420e04198940f00c605c6078912b094a19ca0aec0bd008e0134020808100fe4a043fb82e103c60574534837506620c9c497893117922f345e38bbf02da30c45fe8bca82bb1fdc170861d0b9a170c0d3814d0242133c0ae816f84ee09020aec1e317922f045e18bcb1c622f1a08ec0470096010404082e100fe0cb48e981b10c3e053415181e1040e504c11b834d264902f6023804b00820b8411680bd065a081c15140bd845a011c026804b008202043fb807f1bb6078c0188203023a0c9c0b88bdf17c62f741128bd125b62f841e380bc823b011c0258041045a080c026808105c201fc6ed81e314d24afc30e861f0b92053499781210f0e161c005800d02de018c95b879f023a0e7c0ae4171845a080c0f1832702e22eec2c48bf282e30c9c11682030c120dc41b6836903c605c45d881f71a9236ec14b873911221f241074171845a080c112804902e207dc6ea417183c62ecc5d78bb725b60f1c5da80bd877a345c1188dc4809308b410181e305f61c8c6dd81f7125624b40b68bb8808f02043fb82e100fe376c0f481e31546012454a80bd07020cc41938335065a2a4c54c8a9702e215840a683b3002e011c548858983ee375417d8dba8767078c0f48355115e22b4649824c82e3078c0f48a97154e22bc45681530c120da455086c5076605b455287230292203c39a416d82e205b400943b383c607a454b8aa715421b1400c8017008e1e1c54881f71a92373c26d8dcb0d621b5a0a4c6090c0a1c8c2588588817b0d540f08a69257e377418585cf04da19ca024c0810fee0b8403f8ddb03d2078c1d98a690c3a053409081491536012402880bc829329a42e492bf079e4cbc0a443b386620c9c5498225153105260f181e9154629a499085c91542133c72740bd83c607a43fb8aa3115e22b417081530c120da4302816b02922a64090822512862a4c0b88331154a29a42e485cf15422a9c25887230b1221044458736810301fc17087f7010202f400a8ddb03d2078c1d988ad115e38fc0b58149153222041128a94876701fc17087f7010202f40d18ddb03c2078c02680e9011218bc1858355076624f411289348767078c6ed879f023a017c00a82e1076605742b0814d024230bc6bd822512650ece26b839f076637a205ec05f002a07a40f18a93125e24c45e4804d011230bc542801317822f0c0b6920d17962f1c1d98e30810301fc02f80150fee0b840f481e30126021c54e88ad115e2a8c617814d0aca158454d83b318f62a841cf8d831c5a141c1e58e2a80ff07a40f1807f010202f44a2894b002a037c0608a93048609b419893e89297020405e894505c207a40f181a903560cc430e8a93125e24c40a680411ad9251605e81e703d2078c5368ae5010e4d6205ec07f045a02f419692a3035217343b640bd810201fc0f381e903c602f400a80df14da03044a182e1024222040a440bd817a06aa4a1c1e903c622b44578012817b17342e4861d017a0b840408ddb03d2078c3fb8d65029a04842c388ad115e2a845518013003201247278a9a8b0f08b40f180410096013410183b30f0e161c4a0839f128625140094941929625240094587927e250400940bd810201fc6ed81e703d2078c5368ae901c631f4575822515ce0d5496d80bd035617242e68af315de078c0f3833515fa12fc4458893108220840d5841703c6079c19a8afd15e2183c30486050b86103c57b83f90e4635842c384db083902f60f181e715e207a453681e126c64d040d7830b15de103c57b85c90b9e0b8c1fc86d915f63912040c07f1bb6079c0f481e300ba020405e8a6d015e2b9c1128c7d15d502f6040822d00fe01740008ddb03c60b8405e80e3015e012c026862f1e6604740d481ab065a172410183b302ba1e1c1cf879f97ce08945e947879a2608c46df415d97d608945ec411d97aa08945f440bd80fe01740f481e3017a3ccc54e40bd83c6) (ReplayFast.packedGroup 6 0x2d4c48391cd0c1e18341b8836d006201d436d807f00f62d5c058801302420b0203fc09f07a501f61de845480eb023444881e303ca010c018802f008a47345a981e9150e012c5a4807516be241448382e10c1e1834304836d06d201f45ab80b1002604849068b5900fe0f541cf8b550d9e2d843318b630d761ce203fc1210fe621ec03f407d808607940f1802f03d22a1c0258b4916a6183c306837106da00c403e809f90221f3c108408d83c607940218031005e01148e68b530c1e1834405808d00fa2d5a046c1e503c6241448381e9150e02c40098121011a1b6c160408da4da07940f1860d06da01fe38486cf16c101f61e9807b85c20ef45ad8129035901d60f281e3169a0dc41b682110f92218414e8c7516ae19d433c92c716c9011e628874c808b00bc023804506ae04942fc81de808b079402181e3005e07a4543804b16a60114018807480f30184009407583ca078c5a4860f0c1a0dc41b682110f9a1fcc1df83d2808f011c022c1e503c6010c01780450fee2d6a023c503255600bc02181e503c6011c5a98b57077a37ba023c02f008b0d5c092809f03bd00be0218ddb03ce07940f481e3159229ac1ab802f1c0a2b64022804703be1ccc0eb86170bde17e456d8ad700ea01e4565808b15aa094c1fc8d8700f64aac71d407b83ce079446a8507150a390a03cc1e7008607940f18ac9005e0d5c02381d71bb6011439981df0c2e17e403a805f03d229ac0748079049a2b3203cc04503ce079446a81e31592235c1128ad102ea004a03ac1e503ce2b5c57081e914d644ac0788b4515ba09ec1388acb0cee1a5c68e8231040e3732023c043005e07940f381e31592381456c804506ae23540f48a6b11ae04ac0098047159609dc03d80f10c022b0430b84a515ae0f1c56981dd15aa0ef4033817b1c760fe456d404783ce079402188d511ae078c564812b1bb600bc022801303d229ac02384a900ea03c41c08271159a08945688179249901d60f281e703d2010c53588d511ae078c564812b005e01140098357185e01f403081dd15aa17bc2fc8adb15ae0fe46fa404783ce079402188d511ae078c564812b1bb600bc7028ad9008a004c0f48a6b15a6016413d8263159a08945688c7f0c2e17bc2fc80f115b62b5c1e3807d00c20ef456a83f91c7501160f281e703d2502c535402f83ca079c02188d503d229ac0f18ac911ae376c01880a101be02d40568ad7008e0434095812f00262b6400b804515a60f1c1de8d171ab637141188acb00ea05bc3c4833306561e6c56f8acf020e00bc44584be808f07940f3804303c62b241ab82bb03ca079c02181e914d6078c56480b3159a376c0238acb044a2b441ab804986fe0c0a023c1e503ce07a40218a6b01be011c1bf820e808f07940f3804303c64ff45644043808e0d5c03c80430256058c0d84043808e0d5c03c8043065a078416e830b00fe038c0468165017a09dc6ed93eb02d6079c0248202811b077430981ae80ff01fc0b58047065a079c0f48ddb27d60d5c0f082dd061616249d8814880ff0cb416e8049802e0a8a021c079008e0d5c1098171008606a40e382ba808705c4109808d02d6011c1ab8ddb03ce07a41938335057604bc0e380431152229c0a480b927ea004c3de85c9099e1cda021c08d02d601e40238ddb03ce02cc05a80ad040600140038019002e010c3de80450b9217341e3804927ea103c03f404983ce01241d98b1682e302340b580791bb6079c0f4858707020c9c19a823302e205222c3c0471c0a084c046816b00f20d5c6ed81e703c24d0c2c381a9061605943028c4b257e17242e784cf0e6e09fc339473783ce07a45408a7714fe29f45fe8a828c0b05b40d382710b1309bc0294213811a05ac03c80471bb6079c0f4838706fe0b8c16f93430426381478e80191896187c2e485cf01e2501a109c2130b0f059c0d44213a686084c05980b5015a079c2c3820382da069e0d382030025161e0f38019002e312c02292bf0b92173c20786d90b0e1e1c1d98b2d165e0e7c599458796222c145858b13160e2c2458683f90d7e0e7c8e743b383ce1e1c1128b1b16320e7c58f421383ce07a453a8a6f14e2014c0fb80171b6505265398a71044a29da046c16b00f2011c1ab81e10662083c9d881e1008e0d5c03c816b0662083c9a181e703d20c2c13b8a810c120da40468c4b035229f42e7815302ce2a0c15d8a770e461cdc097888b14fe21040a4420f870e4a6c120416b808e0d5c0b541b1a81a076a03cc04706ae01e40b5c2e127fd027e092861517c901e600a804706ae079c0f4807901be01744548053114e004c095816303b617e444091f880f3005402383571bb6079c0f0816b010e01e4074808927d6083c18581a3066a075c095816d0426027c46f82330361084e3198670841f376c023816b01d24fac03c8087002a0d5c0f3820f02c605b41098013049a069a109d2950405083e074801506ae376c0f381d7025608cc0b681a7013e080e46f81b1844a238a0d3c8e1044a23920b6c8eb11da004a0b5c015008e0d5c6ed81e703c207a4a04805314e2098c539822527d629da03fc1e716222c2c5878b09160e0fe41de8e3a8093079c1128b2d16022c8c59a8b3103ee083a023c1e7008e078c0f48a6d0092021c57280e901be01fc00a88db11b2376c0b58aeb044a08cc573404983d2))) (q (ReplayFast.packedGroup 6 0x348c1ea8d0c878f047c5b44277823e0e0c1bd830300b60e2400183c704ee03ec26484c3054e18143048e211c4e381c6888d9b1aa6138c17f87891905182639b81eb03de1a5c3cd860917e235bc6a28d77052a1ef46508d4a8d2f1e1c686460980b615ac39b81eb03de1e6c5f88297052636ac68f8dd1167a4872302c383071209dc153837b0606016c26480fb0e6e07ac0f78e191c66382c6ac879b052e2fc213bc38306f60c0c31483890c4613dc0ff82a70c0a38cc7058e391c5e356417d84dd04ed18160c88e511cae383c6b383d585f6138c13bc29718b1047e08f858707aa00240f881eb071a0dec13b80c1018611b412742778e6e09dc0148d3684ef1cdc0c880291a7507fe34b8e18823f0e0c1bd830300b61cdc30d81eb03da188c08f827702fe183c1618121080a031c0148d34818f031c39b81ff005234ca0ffc73703fe00a469f41ff83e207b417d81ff1a6e34e420c8c1326ca2ac2202c737005233d213bc38306f60c0c39b81f103da0db420282770c0a382c686806103ae025c66f86091c1a00a43d58d328c0b1cdc3cd86051a06368403081d7004a3352302c1f103da1e7c68a80610136333c116860505891e7e39b81f103da1e7c691806103ae025c67986091c8200a43d58d3e8f3f1cdc02d856b03e207b43de822d01361e7c11582430f9a1fac4439235050e1cac690828b0e5e29e23e6c56b0e6e07c40f587b127a633d403280c08f3f1cdc02d856b0f3d1ef639b805b0ad61ef213bc36d0e6e3864688806103ae09da202c36d07060dec1818737080a00a469a87ab005a3872202c36d0e6e10140148d330f5600b470644059b2a0db40358383071a195c202932d04811ef63db879f8faa1f4c3d88c04880b1e6c02d856b0e6e07c40f686710e5e10143cf823115511e7e9968dd6880b1cac44388890f6234c208fc009080a003c358839b023d1e6e17c82fb1b5d1e260f881ed156601bc5c247878e6e0e240f581ed07060e341bd81ef1c2a35446cb82fd031a2b445a88111170d1cd6007860e8cc303ec39a41d7802a075c3304737860a35fa0ffc30503fd183e0f581ed00ce183c0c0473583d607b439a41d783ae313239ac59900ce06020dec88d03790efe18283be8dd7336c18280251afd00ce03586290c5a007401946978322387a330c1f103da005404b460f8b32161a304c6290c5a0eec1fa8ab88587018c1614305860a03e40f581ef0c1214a4099460d885a0ed2304c30501f20e240f5837b03de379a1d7c3af09a50c162c380f7060918166ac82931b81180631e8e508b0f0c140f581ed07060dec1ea830300ce05fa182c61b060912e637d86810c951156283850d1ca509de0128ce0818f031c13b861b0c5a0dec22a836b08f21fe222ac40500c60db2204c417173d031e13b840903e207ac30d862d08ee0e341bd824f018e34ba204c02b1be110161b682c307a90efe6f8802d1afd09de13b836c86d3195491e427784ee37ec1bd83bf01420dac1cb83690c360f5432a923d0d664dca1eac61b0706188c1bd83030b36016a1dfc3d504ee0efc69781f103d611cc06143bf83e207ac1c6837b049e34f403180c084ef0db413b83bf07ab018c69743bf871a0dec33a824f03e207ac0608d2e858707ac0f6838306f603ec6f942778c3619d431680a108fa09dc62481fe84ef0b0c41287d70c360e0c311837b01ee09da161c37b0c3619d41df862d014211f41c6824f071207ac0f782c3080a2c745eb8c2b021e35fa1dfc38907060e341bd83d486d30e0c1c6824106d20f1c1df4405889a37da1eac245249d0f4e1f78c46878f07c40f6800919ad0efe1c6838304820da40f881ed077e025c113c05f06d905de0bb8226877f0e0c00081eb03da0dec6f9836c8767088c3274371800a001c31d436d8c36188c2d0821286d3075c1c68383048210fc6f5427786024f120ffc0291afd0786111865083af0e740f581ed070618b4311837b03c2110c13b81d70806101402d81ff03020c020ffc19103fe03dc07d8d89004a33a20ffc05b07060dec18041d784ee078433086230c5a0e7422181f103d6075c0048191082a030c0ff861b0c46167c07c8ccb004600a466941ff82a603ec581802319d1075e1c1838d03c21984311862d073a110c120861b03d607b41bd81ff03ae000420a93610d620c0c1b441d7873207cc1c181d683ff0db41c6838303c209040ff82770c4618b41ce84430732199c3308629071248f4327864d07ea1c7437592aa86db188c316839d03c2110c1cc838d070609040f981d786f6004c021840903ad0da60bf859e84ef07841c68383122a0902109c05b07060dec181420f99e600946c741e1847a078421a8aac83c3188c316839d07ee110c11e86411b69075e180805a836320c48fe8cbb097106be17581ac835315840a5417b8b8a13ea0bcc16b029905d603280c882e3157c268416b8ab61584268416584f603d20b1cf4d1ea211247a5414985fe0bec832412b8aaa171c1c9412180be01842d0410786ee02e61ba82a2815f0d5c09a81d8815b0cbc3a1409f826a076a046c6fd0eb501fe173814c80eb177c390874b11321cd2022c3b509f1010e1cc8c10805f00bc1709401008a00bc02181e503d2078c54391cd120e241403a80af002604841aa807b85c20aea03ac1e50086078c01781e9150e012c5a48045120a) (q (ReplayFast.packedGroup 6 0x24b42df8935030e1874309891312421c8c21c8944901f4f548cb431f8016003c476892d0b7e24d40c3861d0c2610e4774403592620c7c49685bf0c722274156885b0da20ba430985a703e600d440782a306ea250c391872112a2296c19e81550eb6067c37686ef0f6a291c4f192f90bc2046c0e0494383e618e444e82ad10b61b441748035101e0a8c1ba8931063e23b449685bf126a184c2d389fb12761c7c2ed8157140a067c3ad87b50db61bb4377883b13ee274c258811b0a82143a49ed08f0afe4242407c035125a16fc44e82ad10b624f43918721101e296a49ec8ed125a16fc49a889d055a216c4fd871f140a203e7858778806b24c418f800b001e23b449685bf126a061c31c8c39113a0ab442d86d105d21adc407861d0c26169c0f98035112a2b140cf81a102020a8c1ba893d13f623ec0aa815112a207744a18945920e3c3a4a1c005001636f249ec00f000a002c0ac815702da35ec367812713ee12c48b44931925a16fc476889d101e24c44c84935801e002c49a4931801e002c4988981126b0c8c9f24931931a242c007800b05e20564497c723030e421a496c89d101e245631a8670920f241478982f91dd1241617f82fb1dcd23b631c889d055a216c36882e911cb07cc9fc48e186e62b140ce48db82b222bc26c86538ca6424246bca0314021aec4fa48af82b242f484a82fb214122a685890b50afe42f244ec1f30e760aa244cc64120d12236028927e908326240398a18902301b40378984901f216c39d832b055a18e40f986d105d20a8a405c63503e6203a156c63503e617142e382ad00d6202c195880f8cd609e412042ad8b7a204440785c90b8e171431a800b16ea07cc42d86710d6e1b3499a832b06ee0b1c17382dd111a248449388d5124a21042a994050559223635b85a7111a22641818a59001e002c44dc1872765226635b86130b4e0c8439c8891112a49b4562819f1132278c52b88370db61b7c3ad8a5a913307cc8808641214d22360078005001623ec48083210e722254562819f02a60564180816c90b707cc1544845860605b2420c7230606244a412c689049d204600781f323a20aa2407c61f0c2607cc20282a8901718d42e385c50ce11fde320906a83fb07cc0fe42d985b21c223f9c26b01b51fa62f592aa8faf4aac99b85eb070507be09981370ac207ba3e8c1c702651f360c0832706051ef696087710a4e2de42f58789266e163c1c147ab8b9e0cd4951479f8f3e3a8475482971d011e7e3cf8ec705363a123cfc29505263a223cdc5f1076a1264314467f848a1d1c33f822a8f13134463584d48f0f0bec84c47378e761b5a39ac6b10dd713c40194697872e00540f98121043a048c974866187ce015a329d0b705f6427a0d3c1a702da211450041a78ca6069c1128845131d194e4718845136518b64ec89db002500ce268803325e902f601980bc8c5300cc917412b806604aa311c0331bb908d601982348c4300cc9c5461b80662fda307c033215118260198cb6886700cc219460580664d32300c0332761161e0198c5a887300cc21c44c980663552261c033265510a6019842888ab00cc5c04239806608e2202c03326750f760198620846f00cc11b43d580664c5a1e3c0331c910efe0198dfe875f00cc44e4069806601a21c9c0330fa10e360198c32871300cc95c438380660e4a185c03306150dee212837b000210421bdc3d7084a0ed21b6c42d1a490c16032885a840f007c10392b30cce193a161c06510f10afe5478e1684ef018c0e7928e844f005471a4213838e30340f8c13303df0b840a84033806607c40f786eb07ba0efa107c42d18f200041da41ff8032484a0f6c28b193907ae2248c1c83af10b432b866a822715fc1ff40c780060eba02dc52519d500ce019805b0e6a075a019c0c703ae00cc2038212818f031c182861b03ae016c3308629041e14d40a98deb0e6e0e240f6862306f607bc0c881ff0226359c27c81eb057e115472982b116fe2ca40808c7083d7075c02d8deb032219841cc8ab70c01031e10781d700b619846f18df90e6e07ac0f681d700b6019c0bf82f1030215ac3308deb0c52188c27c80c7005a3572107c20f03ae00cc0f581ed00b6019c0c08403263a1baa107c1d700b619846f580a903fd016e10783bf03ae00cc1c1837b06020f24201805a841f0efc1f386ea83af1bac0198deb0c4618b4221822703ad048600b8cbc823f019497041139c7a19846d140c78e6e07ac0f78d4d09b620cc3f682890226045c57940338c520e240f683830c460e341bd8303023e0f1c1538501018e00cc09082771c2a365c6a88e1105fa083a13bc1ed03de1e6c31e8dab1ade06345c28ad102062dda107c18d09c62e12090c1ed1c66382c6d08d59052e1e6c0c68b768067031c1b683c7023e07c40f680331c6634547058da100c2026c667822d0fd23702019c0c706da047c31486230a020e0c1c482a7078e0dec1818277024201943d5803307aa347a019c30503e207b404d81d7012e00cc1168abb0ca61e6c3de820e84ef07c40f68d4519ee35dc6a7809b05f608b43de412186da0e0c39b837b06060c140f881ed080a018404d81d7045a00941078cdf19aa0bec3de40c7823e18a4311850107060e2415383c704ee161c1bd830300b6186c0f581ed02fe183c1618121018e33dc68f8d1507ab) (ReplayFast.packedGroup 6 0x18e431a86d7267e270c11783210342059433589bf0c8a191c4e689bd0d760e7c8a34165806a18e40078c390b7e10c40b24321806a270c4e7861d0c2618d403584390cd6067c3228320845f00d406989c30e821cec4e780b90c6a19b44be822f0c8a08c4190c8e7139a040435d8200834307cc13a81a0845f00d406980b90d7226f430e82eb02a2012c45c84950062270c3a0873b139e0c842d386350cda25f43228231045e273406e86bb1e1a1e3a210c1f303430c9412041659392003c00589bb030e236c83540d38e821cec05c80350c3a184c31c800f001618d40f980d30cd619b42e285bf087210c413a82410dae0c940b281871229067e17580050016027404b8275009649fa0b2c61d0c2618e4007800b0c6a07cc335866d0b8a30e42df8439086209d41208325030e24bc184892d140627d44fd86c51151034e3a0873b017200d431c8005001609f4069816505d6223493f8a15009619144688a630da6153c0cf82930536041452185c51446025c0378f10833f0b5446883190b4e067c385887324661d842628a230cce26420cfc8d1000a002c14a86bf14861714511809700de3b720b2c7410e76034c05c827d12020b4c07f816524fe00c43228a630aa60504984887b0c7e1c2a0b2c74101a61cec48080ff006a02e431c82ed0da618fc7e140d38eca02e413e874106321cec01a85a70c72191432386d30fee284c06984bf1122224c44a87a510422b140b28a210b8a29043338105131e08c40d04165958a0c640f2861f0b4e123442781650842067c3cb857b148216f452b416580d601bc46781650062012c47f82d31ae512fe31a84bf0fb629042e285bd14ae1c8c4458a0081a71d0439d80b90c3e169c30585430a9215445268a4111fe18242e282eb14ae288493f804b119e034c3ed872310b62802069c06f1126208406947f78632169c002800b10021af444d88950a9e154c2a58ac511de282c17585c524fe281c0258097117e01bc3b082931e211d0605c80350b4e243c3fb8741124e19143238925122e153c44dc2d510021af4a0247f7806a243c05c861d0c2618e4007800b0c6a07cc3a089270cd619b42e28c390b7e10c421c82750dae247449082410d8a0c940c3891311521c8c17c91c68e8300142e385cb24fa003c2e089210c6a002c209863909a61d042bb81870fed02e601a8639001e002c31a80b90b82171c2e584d308261cec4878909124207dc48583330aee226a39dc8ed0b82227400785c10016061c00285c70b9649f431a800b0b82104c31c800f09a61cec48a892f061224b44fa89fb11523e6426c8f9a925f3f8414a8ff6925b0c244fd85850b063faa48ac293053604148dd91c72142161451d48ed800a171c2e5927d006a003c31a800b0b82104c31c84d3138627244768187137641ac39d88da91db170444ec3290aed225e2de85c510b5222e3da867090b724543dac3250aef003c00593e48a6f12141fc8452853309b412740b9806a0a644b08977121202e44b681050d8a1dca05cc035053225844bb831b1212187c30985a7001618d45ba85c50b7a25a44b8863f0e72225456280b9052644e4899840509de44bc89a84190b02067a05cc2990c7e02e42bb8fb685670c940c342998c7e14dc30f861305320acc2e285bd0f6a0a4c89c84050fe3190489747b5806a169c007800b139e243c4e483210e722254562819f00d608c44be880b064a24bc4dd42b3806a18e400786d7210644e414989c3056630e421d9210856700d431c86d7000a49f42e8858f24210a6629b803502a60a6414982f9055626ea14cc0350b4e18e4002800b0c6a379489c8de10dae1b4c2778b750b8a16f489a91330ce219ac2c08279124229644e48319031a0a6407f87391dee23ec4458897012e1b3c63b82ef0fe2043406f8239066e314c159825b13c608cc4d547738c721b5c7e145778c7e002c31a84d716ea1714338822d1f863ef42778fbf1b7216043b945378c7e00d430f86130c723f0c36b8405063f19047dc42ad8c82451a05cc97710ae242201ac92d0b7e23b401a80b90a6e0c7c3918921055a0bf417f818d1f910ab649685bf055a02e429b831f0e4628ec4768921006a002c0078935030e24c431c8c3910b61adc0f986530876215c26d908b0462419a18fc53711da24b42df8931126a00d405c8577063e002c00781870c7230e44fd891300da22f43da843103e641a4118893c8f6b27ec0078005001618d42c28583031a055c6bd8f67016a10547f5431f8016003c0c3892914b628140ac8723063d15de05c88ed125a16fc49a85370e421c7c4fd4537926200d4005800f11da24b42df8935030e18e461c81f3063e14dc4fd8913031a3f4c118843120d114de08481f304620be4876431f83e60c7a05cc0350016003c476892d0b7e24d40c38931113a07cc4938a0314b2056405c8a670e4a0c7e84b823120e502e644e82ad148624b42df8a590016003c4768935030e18e461c8a03124e056432984b1149e216c36882e90c2607cc37680b90eb500d6005800f11da24b42df8935030e24c431c8c39113a0ab442d86d10c3a184c2d38035124e290c5018a59063a05640cf8653063e1ed42bb84b10e4a4be45278a670dda14dc3ad8779021a0cdc0e08958806b23b449685bf126a0ab44a1803513ea28ec0ac8723063d250e005800f11da)))) (q (q (ReplayFast.packedGroup 6 0x19d441387fb114606ec2b78452928b00d41c1863907122e3c46e8963006a003c0f98383071217e42f88979026222a44b789438dc624c681d900f052a416a497c49f093622c4496c03b12cd249e1588ebe924300f44774917807622c248ac96b12ce0ef44b74909807200fc45f419986320662476c54d0aa2282a46dc10905f63b02468c95d03ee25ea465c963007e2752457c963022a25ba454c8a913be043c4a648a98222045449c489d922e247c1de891a912f040c07f891c912b02dc94a431d83e6258c18e93fb13c5224e80b90210a0a406a18ec97f010e2442189c313063a0c64607477f8bea04c429c42f785ee179c17c82fb03821dfc3a548918bc2179c528488b8d7e0b54383487383e60a8a42dc13702660d349484841801e002c155834f0f99202e59286908eef18e40078776900300d41e5851b09851fde4ef83bd13a91f6e137824c8f6b156465547778aba155c268445d88ba0e0a3b0c43f24f91d060078133253204da39fc639001e13442f484d28e7718e4007851f255617ac26a4737807600e44de864912c1174624c80988b9f041408188d48b97298c52186bf139d169e31c81f305520b9c50744ef801e001400589fb02ae35ea11fc56505d64fb2117c27524fd02be05781dc83cb003c00581cf019205fc1a780b986520c0a01ac635006a17142e380b9047e19c205cc0350b7a02e40f981e509de08bc2d382010b0a434c86e89fa8b4f003c01a85bd23a218d40058b750e6d08be00780350b7a07948e8822f017207cc8768fb3052e44622bdca050cfa2662277c00f006a16f40f291d1001617240c3822f017207cc832906f052e3e4213cc77906be14a40ed423f806a17242de87b483cb18d4005803516ea17242de80b9001e07cc0c384ef13f605242d390d305fa418a01ac0b90c72003c002800b0c6a07cc01a85cb0b82173c93e841309a609e43058a3b03ca2624199800f001607cc2bd41e5806a172c0f980b9000a49f400785cf0c72170426982790c16286448e800b045a01cc04e87da806b02e431c80350dae07940f990cc83cb08bc0f980b9047e00d431c86d703ca10f43058760847f08fc11780b90c72003c269858f0556052450186c513e905260f9814883cb00d4002873f0e8218e436b822f017218d40f985d10b7e321c3058a43123a2864420876506361af40f2806f101619ac52088c506ea0c9432286e913ea25b401886a505a20a644d1833b04b61dda2e8c0350e7e18e436b822f0ba21cec3b0c6c314851cee05c81f30e751cfe31c80350dae08bc05c800503e6173493e873f21be43cc14b8fa68e7f18e400785c309a600142e6927d006a1b5c05c81f30e7e182c50c8a3b08321d843edc7411de51d8631a800b0b86173420980b903e606948344741845e02e40f98ed7052e3bba39fc6350016170c2e684130c7200d436b8737845e02e40f990e3220a0a5c7d5423f8c7200d436b822f017207cc86990db052e3e8a117c737047e08ba39bc0b9006a18e40078005001618d40f985cb0b82171c2e7927d0826272426989c30c161cfc2bdd0690aee061a11fc0b9006a18e4007800503e608fc36b89c30af617342e1927d09a6182a2bdc23f0af600d400789c30c721b5c05c81f305561cdc26985d10e7710ec3054737817200140f98c870b1e182a2bdc035000a08fc4e186390dae02e40f989bb0af6321c305858f029305242d3460b9f6243c488684e31f59169e0f990ed21ba41ca2bdc0351376243c4e780b9001e002c0f989c9030e05643919072847f02e401a800f001607cc2de85c90af626ec11f818705f20bec839457b8b92225a277c00f001607cc0c39068898b1a14903423f9376243c4e7800f001627240c381590e464292100c58505fe27ea05cc4c50b7a17242e385c50c6a002c5ba84d7017208bc30f86130ce215ec14982951cbe3f3420284ef1f963f3c11f880b00d608042bf8fd2840324841008a58847f003c0058325047e061c76d93c11f2915ee26280b9045e187c3098fc9053645fc202864122ed131605c8cb4897f45fc14d8fc884f300d431c8736845f00d413c8639097e1cdc11744bf806a09e44e18639001e001425f84d30066163c15589bb098a138c7ca8fd305fa3f22262d177230e0bf484544bf806a09e44e1933f064343fc8c184dd1f9509e601a86350b8a171c2e485bd1116272448789cf001e002c4dd818702b21c8c84b422f8c72003c117919318720c8426985c904f10c868bf80350b1e0aac8cf909505fa26ea13cc035121e003c00586350b8e16f433889c90f6a26ec0c388ae845f00d40058635045e2dd42de918f139215fc8cf422f806a270c99f81659cba461205cc0b90b9a00d42d3818b0b92170c2e786390dae18d4338822d03e619ac13c811d00d6021c0d28165000a49f400784d32422270a0b2c6350016104c31c800f09a6001493e816505360a547ed8fd51fb23e5c2c084d91475059631a800b082618e400784d3045e0c840b291bf05263fc20b2c58102c90c867cf8293214108be7f682932375059652c8a3b143a232c18d87390922224c410842309b63f7c7cf8db905f2034e3ea87b102bd02e63a0873b017200d431c863502ca17142de866b0ce21ed406986450da5034e01a80d30e8205942de89c90016003c4dd81870c7e22ba0b2c7410e7600d406989cf0172) (q (ReplayFast.packedGroup 6 0x25b41c145019212248445343cf85623f1218ed16b052a44da14ec6350ea21a420ddc79f137100de0dd80d90e2e00140f982ed05d20b8c17782c7070e0ddc01b89b913b21e7c02c864313ca09a424482110f922184350829d0cea093c4cb4037863a00dc01a871b07061c4c0dd80d90e2e003c00282ed05c60bbc1bf838706ee0f3c02c83ef07ce190c39b877f0a021cfa422c99f145e19e451a4737806a0e0c39b8639001e002c31a8845049e1a442f6841509aa0c0c27b81892766484451d4845806a0e0c39b8639001e18d434a88450bda2e840db4203801e00140058202836f00d40db48458016032401a8639001e001431a841509aa13dc9088a271346250405581628e6f00d431c800f0c6a17d42fd85ef0d22135412781b789ee484447a8a45134606dc51b456f801e04c42fa8134879f003c0798eb1124e3a340ea8130863b00dc01a871b07061c4c0dd8717000a002c0f982ed05d20b8c17780531d621e7c4dc894b124e4a549328e8c837700dc06c803505de1c6c1c181bb063a23cc453803d11de190c47e83cf001618d41c38377018a030c12785fb0d210f3e31a92950d2a211c33d885c863b00dc01a871b070606ec39b80d90e2e003c31a82e305de00e448488bb11861c4c32188cd063a17cc2fa869111a604c44c788ac863b00e445d8639001e07cc9558135118e045449886e30ade234a180c52b255506ee1c38037006203cc39b80d9001e001400582e305de0b1c1bf8377079e06ec47488f3091222bc06488d9049e078c33a884504d20ce4187923083770e1c01b803101e60f3c34d81bb01b209a407a87370e2e00d431c800f001618d417682e3058e0dfc1bb81e7111e17ec0e785ef01660c0420a84d50e860c6c18e93b3145a291c4d58a5b0cf62a3218ec06b13d6265c4f4831d069203fc426488f8d3606ec06c82690ed2174c050806b0e2e00d431c800f001618d417682e3058e0dfc1c383770192093c33a86910bda1d0c181841509aa062418d88cb13b2277c49c89e3063a12242a3888e9197079c3b4800f000a002c55a89471af6122419c923086370c3c18d8a02879f0e1c01b803101e6002c1778377079e23f4457892f019122be31c800f001618d42fa81cf0bde105426a93b311f50f3e3898387006e00c4079873701b21c5c17682e305de00fc457864311960f3c08a810f141a17d449f43cf879218e4007800b12e203242fa81d50bde0f3c5064971870e0ddc497c6a5049d22be31c800f03e627940dd92ab026a292408a89310dc615bc52f4737806200dc06c803505d20b8c177838711ce1cdc01f88b9137a03cc2b18383115e190c4e548af8ba6270447389b9001e18d41c383770d3609a424481bb026a271408a88af132a1a5433d901c915f028412780b30cea24dc350834325f607120ddc00b0c6a0e1c1bb85f30bea1a4412780c8806f00dc176892f037612ac32741bb85de0ba417688af037624bc1c383771296245c127492f85de0ba417688af0376120c06c84a9094e22e44e58267125e252e45c89c1001626540628945814e39c2497c38706ee4a5412780a10cea2982457c00500a612a402c4037801618d401b88af252a24bc25484a701861a443898778925f00dc17689178d52193a457c41b006d211e471803911691d7e31f8f52806f0bbc17680d9070e0ddc127800b0c6a211c25484a107be0314208875f006e229a3afc03911e61d7c4714847801618d432783c90956128c48480c5082223cc47188a70ebf029c0b1441b8c6a1aa434a41bb8e2e07cc3cf40d98e2e00d400281f305da0ba417182ef070e0ddc4b081bb0e26245c4a2896b108e185c06c841b07aa093c3af895d12f219f4753892f1d89211e176894512d61c4c38b891703760bbc46e81e705d225841718963006a003c005863503e60b1c1c185d312ee190c4b987690912264409a896f115e151c498813f0dc61e843d2897925f2211c2f685fb082a25c4495894b0ae20d0c0e0499192e625ac46e8963001e18d42f985f512f21a44098892b131f19dc087901c92ef00140f980590f3d251648b82e905da258438b82e305de25b44a2491783760ba417689610e2e001417182ef0ab2158c02c891692db126c4b4c49d0c9d252e8259009052a40d2497c2951d9d245e46e800f03e604d44578e8b1d220a5474b41bb8e260bb417788dd037624bc4b586170e360ba44b082e30e2e0e1c1bb841b049e1d7c4ae89790cfa252c32789670956245a4a5c95d12d6002c25488b1018a21760538f508837036430b88dd03ce258c007863506fe0ddc33a8d8d0d521a5429d89731ae24a5409887690952071c458830104d64c544b292d9056903664b58617090623740f38963001e18d40f98377026a25bc45785dd0a8e24c437189790ebe19d4354869512e635c494a87690952128405088b112d209ac98a885d10ce48a42ba884f08a6106c06c41bb8e360ba4176896105de237417189630e2e00d431c800f03e60e0c4a2871303764aac09a896f115e24c437189790adf17b41e7c4d5112506ee38d871705da0bbc17182e912c225144b580350706174c46e8963001e18d41c383770bea17cc2f48131125625e44b8810f068606ec4b3864312e61a4433b901c83771d8c495896b0062079c00583cf0aa200ec243864f11622c5405080c9038a093c3e192f90f8a) (ReplayFast.packedGroup 6 0x400c9768d0487870e5480a93b50736406c1ca9015072e405c1cc9019169a400c7c084db16a640844498539096a28e4415882d0d9a202440a8b51078640725a9cb4d20063e041cd901b072a405426d8397202e0e6480c870d16a240742248d4120452d461cb90170b5a08746824b4d872a2d263209014968f4ed480a4b458c82400a59ec05d01be3cd259ac26f06aa093a103c21d07de081a599c3db0c964e8c3888a3a95f70f6c57d4b318186325c0624b2f87361acc1be4b2d8012000439a4b29a21a0a5c8724b2396463e3482084db20a12c8e26c8f8909c640fa58fd00d200a0a5c7bf44d989ba13647c2441d8b62107239cc5b30e711d3e371874e8123185430e8090963b112c9dc441d891a107242bc6c5020a215a58dcb1b163a16cc2da8b96963b2c6c5c985bb194d2c6e2d885b70b722e72507c03b141d10761cf841c96330e5c1cc80b508f12c5e149829b20710ba619782e894f326541a38a78941703fc08089c293230b0450b8a0b137a27544778a0d020604543718f8e9093096c01c9242904312342d88990864316c42a4884910421e5a0b2c32102ca464a589cfdb1fbe13647ea474f868a1d3a41ec83d0a1d182e0fb860a8d971d8c2ef86e325410ba617486cb05491ed62ab87b49623185c3128534884b10941c14b0f8bd617bc064473d8e1a308c328827d04451b6639e86d126521b623dec5310d661ef46444b0d89e2380a1bdc45706f52c2e1618065080a116c63c4b098dfa1bec1a993ae960f13542698b058a3e13b41c14b038802205c3d78c049603025c9a5809895ff126c25480c295fb116c2084afb87961e6c1e447bda66e4b0407c87bd0ee21ecc8ee8b370b1a181257cc01d23bd031e27886b10762031c9404af78f7231141938a6895eb165442e4af3894a0ed2237c56107051176237845c95e317341c14aef806a0f2c99b8c5f07052bb62338d1a954f127c55344b58a0a12d2575c50316d52ba62bf8f1495cf144c1c14ae58bd21682571ce7b1cda39d43948e6e95c30bec6c0409b813619c495387aa95bf2c540798add894a19ba56dc5830b0a463256cc62524cd1dfe9558d2b0efd2b5e2f78ad30b3e15cc03280bf0b7e104256ac26d25a60902569c5ef253d2b460d98503026d2b3e0018acd8a4a2b2e26a8ac989a216f695593370bd616f4978838286e7098418b8372950315942b086250c3a4a042214863869e0efa219c04d15010c661918432833b03fc18c886317320672562c5eb09320e0a560c5f10c51169600c8b6b1a1e1f1c98e85550b8a17c42d283829577157c78d4ab989ae4d5255ac82d102a32c42004ab386ea0e041264ab18d66134c268858d0a2a0e0a556c1b50a0e496a554c18903020c9c95f4aa7816e2e8a552c49f07052a8e9b492d30bd610d400e860d0b4a49f42ae8c8707052a86137929304450ede02c920d076d2a7e216811e907b20f444f4a9d806e0adc37e4a9b87e2015254cc1811286061a1f2c51b07c92a5e11a84d2952b17ac2c8845b07052a4e07280c295234aac99b8388950f17ac541c4790c3e166a540c27125bd24861af89208c0f04940ef45ff84fa0b7c185438f81460d1c2ff8607071d29fe026814e80fb121c03e426583ce16d4080826485ab1afc16a4a7d816a1cca53cc5e7015619f49c447e3a46e1f8c1234a7785d6088a53ac3db1a3633ac5bc85f108ae10141c1842b076129ae2f5847c879f0f3c7c0490586ba1d6a374cee5120a3ba221ec4ed076229ac64f83c5087a49f46b48001003218c4359841319da1ba43448a718cd64ccc3374a6f96764bec98a46e98c3e0f143098ced08f229bc37480f50d260de43ad4a6f81821de49b84a6b9a86133a533c40f14c3000493e4a3ba43233941768ce319d5289e2ab838294470ca41854a2187360e6450ec5ed0b35283e03780ff1ccd12ce41884b2940f4c543be87f28f2300442fc85f102650dbe3c8877b0f4a21241b7813e93b70bb418549918a920e7c934498f87da4a0216ac2d50e1525de388838292e31c541c143a989f20ea443a433d867a070a4b6c6c90e39222e08782cd027d152e2a5888a8bab12c42ea935e92970bbc2b3924692870d440ef492f824a24862fd81da8f734b0c649436386ca0d8c3dc49098b8a23ee25083829197005402e876d0662025a457c56705de1c7203ec5dd00f922563768ce2867f1da419f86770e42178c8fb47f3892e1fca447c55b07052176359852109a921367a791d9224920d6191834f06151f96352931e8f9331e4421838d0c191dfe43f860910691cde998852708aa119c23184cf16ea1812350c7e5246906de396822b0e8a090c3dd40d98afe0bec6a084b7105a47bc44193bd045500de17482e305de003c31c871701b200dc35086170c2a17ac2fc85f70be215bc26a81b70e6e18e4380877f1152236408d88f68eff07cc3bf87c90072239c481894311ed1f260f988d3118e250c45c477f806200d41c380f3098607cc44990032026407c14a89c48e6f00c431c8701006a0e1c47489df115200e445d80f30986224a0dbc6a10c2a1c5c17180370bee18e42f8800f0bd61354177856f0bf2036401a80050c6a0bb4174873700a601641f788950c8613dc34981b711d2278c4f589df132e27944ee88a90cf212c4827473783e61e7c5908e8c8e37158c24d83828d4300dc01a82ed0e36))) (q (ReplayFast.packedGroup 6 0x79c46c4d399a72172c35d89cc9a6f00d4005863507062e743ed8d36973b11845ce84ee8fb70d3c3ed4d3d89a64eb269dc7650ece298a69cc6c50b952f962f885f30d212f4e002805717a603945f24d378d26127434c4d35893219ba699c9c10cfa2652461c8c31fdd25262f381c4862f26244d1894913ba23d45208a45062e09641a186df0ece1ffa698c00f026224dc4dc89c311ce043c5914d2f816e0942674cce9006a0e4c327488f83e609bc1118377049d0f5602b83d5093e223a696c5f10706146423b4add89562b72692cbc1052a3d4a691c1f31e7534862ab84a90705347e2ac855b0df604c49d64d1d932a270405589369a2f0ac480e4d159272276405589969a273d8c5e0899e9a2334041174d0d8c823db2683c63f22b913be061847509dd340e24c847f186714641c14b138c52110a49dcc330c95230e7ce8fe31fba1ca47c548ad915a251c46180a3133d214600781310016030480e8f51115a21444a3810f13b1247649d88bd014626623d1cf6d0c823d0216acb130cd5066e3d19309246621ec0cd890f124a0b5448e4ce38706156c6714d01806e192a671c0f101de09ec1ea4b1383e60ccc0b7478f99c62c4c4c440cb81ae032c3c78a11147e287c40e8796939722e406589ca99f71bb429d4cf7a5fa4fba67acf490c823cea679c00500161994331809899df30646774c33806e30ca678c63903e61b441544cef800a01540f9864b006e0eca18fc31f1f4133a624e8ce5870615643284ce383e63b747d282311f9133862a985d70a6d282e12f826b1169225e44b8a0b121d337e1ad824e99b71bc432843ad976646c41d690e099af07cc15488f711fe239c477890111e61af41de8bb323611c1638282db20d9027e1af85670dde027a66ad0eb0c82469a669c9d9132e19f44f54ccf8ace08fa65ec1e91979332e342864a997b079c4534cbb87f604d2470c25911c132de2b2864a996b002c31a824923d932c6122810899530a547d74ca783e6113c2248b8b1e7d17562d485d49417225c50588e699431b542e74c97801e04d462f856727e124b636d85671746299246ec501116224b446e4c83821248444fa8989044a268a63fc1f31fe6470c149911298fb239c47a88d510ae240263dc6630c95173e00781350c721bf42e78c7b11fe239c47a86bf112e3f0a63dcc7b13ce26e44ee86bf02063fd263dc1152041173e5268a37138a1afc2e78fc298eb4114498926a98e34aac4494c6b816a367262dcc4d0705225e2e7889711e9316637c82c098a300dc3284c4d8aba1942625cb171f0530f644989c4930b07cc67840738702093a036c06d00e62612619c22f0c9d30c631a86930d2211841ad849b049a09bc3274c2b817e09425d1c357252129965d18a6514992f66149926a97472e8c52886df13bd2d661ad8bd892330b6c5ac490b857622ae16f864c834f003c002800b034d2046117866e8a7b00e429e407380da01cc485406d915601b440848ab915601c448c497391760a0c45e48b384aa28bc4f289ff13960a0c7b142b592e6258c4b289610ed20ad2408c8c100e7204403988b2983309d43274c079022301a609c8b30076237a608c1f304f6012c1114c0f806e0e0493f864e953b18e454e4c0584e6093a5fec0c50e652fde038857897e707cc5384bf185d62f0a5f5cb730e152fa6354864d0c9609bc24d841a97cf18d43374be58c6a127ca0a86948a6f14dc2d58cee97c700c45034be188c2002c31a80c509561a52073c4610016092407380c497bf1aa40f9864d0c960fc41114bdd932e046c4994a93801607cc1378223152609325ecc26f049d22b65ec8933014e22b25ecc0ab014a22d25ebc4ab17ab00143d44bd3800a12ac25380569257258c08d892a97a3002c060849f019116be2d785ab1231286605187948b6f16cc2db8a18979b18d424c849d0cd52f2e31c85670dfa003c0b583cb11252f262d386d49127224c5e491550a0e459a5e4c5090a1a453a5e3c00b049e094413880c294f729ec45488d8978b24cc08888e2847f08fc3284bc38ca2129c3264bc182123d1c1229136977f09444d34bbda41a28da5ddc9b70dba26ca5dcca050dba28025c3cb8720052ede025864e976b28144db822513252ece5d98293052a3f925d9d0fb1f512ec64e886dd13992ebe4bc86dd12e92e8e36e86e113d5299653286e313cd1f5e1e585630fad2e762558690972f046c4fb82f902112e4e1e585650fad2e3e86782931f892e1e14983ce8faf00d43eb4b8596d6252a5c0c45908b609422dac5b50b622462422c6430cd91fee2a183bd090e4edc3fd467b893e015a1c5c845071619f433d8a5e92a307cc61e460b83e625e452289930c162742277c46107050566277815902aa25425bfc7690ece29725bbc00b0c6a11fc683825494db29b47a74b6983e6022c0b74b65869a0af25b1c35f019129ee0d985031152046c47447498bce4e1c3a448218bce2082539c5bf0bd20e0a536cf2d1e8e3c943948f4890a3214453d8a6d015629ca5b0c5bf0bd644425afc5670d9e04dc2f7838296b74114826844b1e5520f6371883d0e9d2d660c98553261604f25abcb070b2a0e0a066c0cd24692d56216860d0aba49f25a9c6ef25ad2d4635984d490db160c4368c2c969b1edc17f80d29013018400d81f31832004a1e1c3c3072a40541cb90170c82) (q (ReplayFast.packedGroup 6 0x23ec15582e313ee19040a442e3971a0b8a647c2ab140628541de8dda971b23ec0f98d6527391b764f98a350e4228ca171d13d055644ec5c689f3146a1c8437186dd1466276451882e312d92e3647d81f3171a18d40f984490a1a190480290e70e821a6247dcc8f225d12fe01a8005250249f42ab88fa8537052489e84bf05fe0a6c184414983e605248694e1f83e60aa40078005001626ec6bd89f702da04447c18b172009323e70f8c8f1c5638b689e82ab20ee080488e429b85364282715d13d0556003c0f9909d22f60bfc4fd8d6f161a3f641548e2b2375323e70f8035001e15cc2d085e90e760a146478e269c570a6c4dd4e2783e60aa41558ddb1c430eb44dd4c8f991e44f41558e2105fe18fc8504e2193e60f044fb4e1f855600d40f990d3029238744f985730b4217a439d89f70782438270ed13d055607cc83290d30402438a70dc6350d32344a70cc639001e05ac28b8e17815e04ca70acb0b0f9138460688e0f882e135c1ff8e0da4824af2705cceb1a36140c2228c409c0f072c1c146278a4e03e40f843d787ae115c1e443dd87ba189a558c6b31562164c2694b0180c22c026ffc3530eb936b607d8dad0c4d083e24e84a7041d37ee2788cc907260ec2272c2fd050d075e32b81d7108613943374df989360e226fbc6570e4d35de22d8d7689cb0ccc2724df59e9a0914891484d8cea21326f9c0f90a4607540f74df1895603126f7c01d00c21f22533c6130c2a13ea21ec58d087a299a1c6c6e9071a1a62265c4ed19020e0c20984cb001213526f5c6590822104c22c8c809bcf47647bb41f183e204da6f2c0f903dd378e2df85c5099d378600c922690ef0e0c2ac855f10ed3776059929e819b1d1c0664ddb9bb645e4971908c9bb7376c21282ff2369376e84d82fb215d373e0c68b4c899b13c435884cc97b7135426786b117b510a605a8054884b0bf417c918a87bb18c426943c587ba147c289842508ae0f1458283b087bb34ac28f8513084a2c146408a6680f30f7400e8078881f01946408383081e10a461c80fb1b9d375e1bb822298670f5c1d884991a5514ae2958c329bab49f41e392809ba30f6c0634dcf966203d4946837924451096215842495fb195c03384c90821183632b8431084e29cc30d437b8cae0db4216837b0c12210c2068001078a1832265c5e90be210321f5c06515f90e1621b83eb099509c6649806317fe030c13883849b9b346c5bc84c29b970fac1da4dc58caa1dfc3fc86a50fde08dc5384dc185fe37026e1c733162136d699b8db5079537062c18c169b771d6c12686989903164c6404db98862109c1c14db39b861e1e6d982ff0f0d36ce92c908a96530a6c59446f387924aac29688fa88cb11943fc87e50d4a36cc37989049b6b0f8c1c146f388ca1f941cc84550f66002c379837c9b6719645f287b29b5f0f6c56748cb81be232a585c065085a2d54421927d190e2c2c27d4beb8a9e2faa6d5c2db027d369638e88af0ab204d26d1d28102f60ed24edc27513b53686032811f060a11b42df8bff019207542cf4d9fa29615fc8a14b7596ea15741c14d9b8d4e1a4a340c44504862ffa307c6b309a213541cd8ab71aca065438684eb0d02183c1f8864a9b2f2aa41d84d95802a01e26c8c1ab0b8647426c7c5f5024e076a6c4c55b14e5288e1a78a229b0f15646c1c4a514e51b2e2a186ca92bf257c4ae8012986f012c0984af98bca070a045c08b1fad07062f281c09587018c0644a1d8aae14d23bfc655158501e61cc80788813025404b822d0811102e3bc817f0312170c50e43dd80060024217887f15f20f7412987c725e20f5c2338463186e0e0a1eec3dd08161dfa6bfd331082610c41c14d7788d60e0a6bac02d218935ce17f867e87b30f6428983ca9adb35b49cc4d718ab6217a6b7cd6f238216148db4d6f8b02160c8de4d6d805200947384d679e92447c1229144990316341c141958e1a359437e83590329241e2fc80ae8fc71aac32646e98aba183a2eac9070dd23c2417e8f0e808f011c98a454d84da09c464043b786921f8a19fc019076d09962a68264862b0c5419f436f83ce0dba2a0c5410ba91cde07c8736832f0b340cb4075862a01d2692cd251a45344e12a8d129a734eac7fc474986961d2241ec5df10790dce1688372842703dc10942778c2e09da59cc65516712fa626b8d3897bf2fa45ef48498916212213cc5fb04f125261a5894890130e6440440918122242258cc5f916313596357937e8c0f0d5c303492f86ae24ba412c273104925b62af896c8fa303dc3e84d618bd64f82567c47307912b163598ace921316fc56243678aba24221b1c36306cd357638686af0da20cbc9c64b6d8dfa17cc37d42bf81ee04ca11ec43f047a0afc993404f8952013c9c042bf96da007c93e82bf256535660018afa95e7000c00480c901863564579928c990b0ac48a44b118e021bec6428b110bea356e2ac83829ab3002457f928e9aab0a4c7a04d3f86b60d5409848f1800a015469786890c9522c6018803b007e2a9c9f688b091b30b9415148219a7e236447788f524e6240c41088f09aa70b3416d89e69aa34264320906481a70be4069822a9a97343c1f78d4a964b0d3c5924d4f85461b526a5c6c90ca1352631a8695095622b26a2c5f10be61a626a1ccb103e6432a46fc97d11be040c4c44d3f83c6) (ReplayFast.packedGroup 6 0x18e400781750b3e09e46bb816b03e6052431080350066090c0ba859f05c609e46bb800f0c72134427582a914b23584155800500160d9c21480b5160206ac03789f113de05b445e89bb141e244a037c03502921884019824302ea167c17182791aee35840028b01035607cc007863909a213ac154829b0baa26fc487806f11710d9e0f981490c4200d4019824302ea167c17182791aee003c31c84d109d60aa42af846d25aa1d5c15581330582387c532829b164240ea13cc149001e18e431080350066090c0ba859f09a20b8c31a8d850556002c20880c50b7a0d9c25289ef13e627dc1c183bd09d6389a0bac00b161d052601982430c420b8c01a800b03e617a42cf84bb0292100c0ba80c9018a12946c18d890a2e076c1ba837726c60a8c13c417585c618840a48403006600d42f4859f0976090c007863503e62f0434a869909463624558875b06ea0ddc15189b50c4105261718621006a17a42cf803302ea002c31a84110726052465546d991be090c1128203061327d408189ba82eb0b8c31080350bd2167c25d800f006605d455883830a2e0b04289863902d6002c31a84110726052412182ab03e62ddc9bd83090f0e19443eb80b506c22b5459e822103560c2c36c82a904f12b561718621006600d42f4859f0292002c31a841107260c2412181750706145c2898b770f0e194431c800f02d612ec0f98cf704460dfc4dad34904f11f5e002800b03e63cd402a8dd68f0f002c1bc827f1e690c261718621006a17a42cf8033001618d420883930292192a13cc8971f6d05d6005863508220fac22c8bc0829317a401a800b0c6a15641c181491bd60fac5e04149806a17a42ac83830486002c31a84031b0e128c0628695178100ce171800b0c6a05d4019841102921564306414982920aac310817500160b8c31a80330822280413c93f714e509e63108175006a17a42cf82ab0292266428a8517120a0b0450286f513a500ce15581490c4205d401a85e90b3e12ec4fa8639001e00140198d61072627c44f7839f225d05d615581491332188417180350c72003c0ba82790bd62e042cf817182e20e0a13cc2ab029227dc4f983c100160b8c31a84110c4205d43eb81f321c2190421691a082eb0aac0a489990c420b8c01a8639001e002c31a81750bda4d5c5ca86870b3e104426883670c9505d6155814913ee18e437c8bb92275052631082e3227a18e4005863502ea09e43c384110b7a17bc0a483090df21d041608a6516e90c2600582e30c6a104489e83090c86198c95582ab0dba376c4bd8721191e293a4bdca51077a285a184c62100160b8c31a84110b7a17bc30b863903e61a441288bc701860dd41aa936315aa1c0433680370c4244f401a800f03e60ba44b68b5f112e0c247e441498f0e002c1718635082205d40a4913d03e626dc5dd8721136a19a4174897b03f626523c3c27902ea1884171913d006a18e400785eb1ac2167c2688787136e1c844da8bbb0abe1b241c1849d1bed2eee13c89a702ea44f431c86f917762dd685182ff23011e1e31082e30bd6003c31c80350b3e134452c8b81070605ac2af82f28deb1b7c89d42f3800a192c3288689111e34bc02a4279806a18842f48149227a18e42cf800f000a12ec0198e1c82eb1884171913d006a18e40078005001618d42f6859f16ea12ec01987871c5a10440ba890515621bb49fb417580160b8c31a862116ea44f431c80350bda167c0078005097600cc3c38e2d082209e40ba893305e642247ac8155115a2434252808919c50bce89e86390c4200d42f6859f001e00145ba84bb00661e1c716800b05c618d420883c70792376c4cd83d104f205d44d182ff05e63cc445684a519c6361c0448d891366243437a88e29c5b00d42f6859f097635849ab83931aa326744d1839f13352dd631080350bda167c0a482e3227a18e40078005001618d426885bd082229641da8e1c94b3002c31a849b16e916f631080350b3e003c31c84d105c6100c1b38db90c42003c31c84d10b7a376c0f984eb05520a6c935498d933e269c1de899a8c430b8c89e82ab001618d42098a971aa238c47168e2f13f6291c0a4907705fe45f428291810c4218e40f98a5b0df21c8452c866905d226340fd89c88c4344f41558e2f13f641dc17f82e31aa238c47168a47152e45f428390250c6a002c20a8035001e18842fb8e351c6604cc3428cb78ace32da717c2e3152e44f471790769c6b0d7c7b3846d240d38ce6a882e3152e18d400584150c7200140f98757240e4b541ba837706b20d7c2b1855f0e1e159c1529281053634c2718c6350016105401a86391b0a1ecc23183cb1782094438d89ab13324b543928757136d354631a803500160b8c20a83930be24cc40028629152e44f415581f31aa238bc4fd82ff223938be2c191349c5b0b8c54b913d0556426c6ed91ad1c57160c4fd4a978c72003c0058635152e135270ec6410f0d35be01a8db491f700d42f585a085c70b8c01a8639001e001447d87890be20e4c2d08e1d09a615541c18499076a35bc32091a29adf0b8c01a8639001e23ec3c485f10b4238b247dc5731c5a35ba171c8fb05c615cc7174d6f8ae60aac84e8e2b1ade27ea717c6411c3938ae89e909d05fe45ea171c2e31c3a190447d4b8d804e3ac2171c8fb006a07cc2d085ed0bde17a439d873f273e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182e1fc8403006a0fe42d08507145a07040198639001e134c26a9087001e001400587250e4628d451986f7151e18b414189c08a0f28b41fc81c104f200cc17c815b09ee16f44a343f984f2002c31a8411082a1fdc1fc8635001610540e080330b2617b42f785e9146a251c9558a291bb6194c3118699133e1ca44268cb10a0e141417b87871ec10fe631a800b082a10440e08279006a18e400283f91b12175495586150b2617b42f78ddb0ca6188c34c87290716113c333890f0c8e190c33187c91b6613e42d386d10c162af433e89a2921f25ec33e898c8ca700cc1558639001e1c0409b880f0ca6277c69c8b971299194e01985070a1a194c17c919487f318d400584270821070613c800b0c6a0704208841507f21fde21385d487f30aac4f981c1001618d420a83f91332003c00285ed0bde1a642bd8d7b01563d422eac0350c72003c2cf816b07050fe631a800b03821054208827904a2175434883f9094636222eac00f006a18e42f6859f02d636e21fcc2ab13ee003c00580050c6a070420a8ad31af618e4502862313a61c0409b811b0dc640820e0c2ab13e609e401a8639001e001400585d51af607042d087f7172617b44fb8a0507f2188c4e98701026e046c3718b5a87f3070401a85a10bda1fdc2b9800f00160aac00285d51af627cc31a89990d3215ec0558d230c7e19047bd82851ed90706007800b055600142ea8d7b13e609e401a89fb136a156c0e085f30706243c4cc80ab15621d5c3768ad507f24fdc4f84ad59bea3dca558c0350ab6106c1c1490f8be64a54482835d0dda2a4c5e141c184f226d42ad82ab13f627cc007800b000a17546bd85e5140a243c1a58251252a188c33a89d311be228c3e281c10299237e15589fb0c72003c3a692370e3e1b6c36f8a03276628044b684d283830434559834b055600d40e0815711bd26d6007863909aa100a2eac279155a100c2dec639001e175409384d484f30aac0078005001618d413c85bd136a283c4058699118627cc6bd857b155a4f9c4fd4aad806a17bc2d0480b801e18d41288d3f1015283e0078f67026626fe37b8130936b16f413c800f036604cc09887f70dee188c461890e8e5300cc39482f905f642ea311c63504a22acc94a86230d21243e15589f30c6a266434c857b01563cdc7b98f7d04023d7a2dec279055600d40078005001616f425785d5118605b44f98d7b121e27ec2d087f70bda27dc50281110a8e26d44cc80ab1e4926d612886210cea20f641e89d2927b3c9c813844b2051243e007800b055617540028d7b13e6243c4cc80ab127a3d8479785851eb924f615589f3001e002c2ea80051af6243c4cc80ab0ad626d44df89d3021e24f41008f28937f0aac4f9800f001617540028d7b133202ac31c84d50c6a0b0437b936d0d3215ec5d582011ee526d64f9899901563d5a487c56b001e002c15585d5000a35ec01a8ab30c42274c087890f127b00cc0078fff1a723c8c225936d1ff9243e0ac88dfa546244a461c03306ce0422407c033101e0be417e9030901f00cc7fd82fb20011fde01a8ae48faf416417d902a8f0f0bf479747298066424c17e919a8c532f144d346218afa08ca2eac639001e2fbc6e484d48b7b09e420144f789ee24f484b44f795b6203a201c57300660aac9d9810913f60d9e17c937684f300cc15580350c72003c0058635082a09e42cf8c5d0bda17bc955813306ce1c04084889313ee277c17c8d3886cf0d9c005863504f231740078415006a167c2f781330bda185430b84110c7207cc160857d0df208cc01b86430d320aec1c583751ea222b49b180f1085e06542014367801618d413c8c5d001e105401a859f0bde04cc95585ed06ce1a44128838b07463d42201c4f7054a225c46143a3806645bc084908122a2458c80e82fb15590d9e0058635082200141d18055082a00d413c859f0c2e0d9c13d80f1085e317400785ef026617b401986390c8a1be41608a652292459c810872921090e8e1b3800b0c6a09e462e800f082a00d42cf85ef0266185c00281f315424e0445687c914d90d9e002805906ce2c543274367800a0164005863504f231740078415006a167c2f7813311ba193c0058635082a00d42cf85ef000a1f243528eb304a222b457142798c6a002c20a84110b2609e46dc42e391ba39b213cc63500161ddc2088639001e07cc13c84eb09a2156436a86d1065e0a8c33182e50c9d09e63bb83c90c6a002c20a85931c3205246ed8625006618e4007800503e60aa413c84d124d6157c141829b058215f437c835905760b7c02c8d9d11ba1e7a14dc7f713b109e60f982a90c6a002c20a85931c3205243bb8625082200d400284bb0a2a18a46d98279112e10d40d54279858200cc1e789d5074627720a4c777079218d4005841500660aac007800503e627bc0b689f302920aa471389bb077a27dc25d851513ea0b0408183cf13a505263128033055618e400784eb09a22ac44fa855905821b444e987ab079e01be080891280670aac01a8639001e002c31a82e30c4200cc121814900de2f0413c84110d2a1a6425185ed1ece0e0c2cf85bd02d6386426884eb1c3d09e6019806f1782052431082e3055600d431c800f001607cc2f58d610b3e37ac268816b09d6386405782a91c3e0a6c4e288e7126e0444809406f8066090c31082e3006a) (q (ReplayFast.packedGroup 6 0x227c2aa926d13ea1c1c2a586b711ae02b44dd41dd91860aac045862113320b040e08035015e0e4c4f785f102b2001400586351a06104c1da89f10b3e12ec6b3839f13e902be46181c102b202bc234825108c609e42fc808b008e0aac0ad89991e4a32c41d140af8116056402381c1055618e40078005015e0a8454b84d11ac229641da81dd13e2056c4f783a1202907760ee8ddb011600b440742a183ba003c02380af05560a840ad802d1bb5056e00780050016056c0b642a1811607040ee803502b20fe41c182a107c2002c2cf847f0556203c4218639085e1be434287531215123e2498bac885f157c3878b2313e90f8631c87110df90a860ee800f008e02bc04582ab05820784407889313ed07864548a7b11ed07760078047015e022c0ac81c1055600d431c800500161ecc22b83cb0c0a0e0c38d8d7d09a20a843ab82c114ca29b40ee816d115240820eec2510116011c4078729196218a2045c0470382003c1f081c1006a10bc1c98969085e07042f88047001e022c09881dd06f20ddc01a8393070631ac2ac81e0885f07042f88047001e022c09881dd06f20ddc01a8393000a07cc1118055093e0e0c28d8559035732ac23f408b838200d41c98159008e0014045849f093a0fe402a85290c9e0b7c93f837918dd022e0e085f1006a0e4c0d583831c3214742ac808b04030b7c328408b82b218d400581c10be200d42cf8413070615642aa8393000a2b04155863903e60af41ba837903c2022c15186d519050786023800503e601540f041ab82b2011c0e08035001e094494a8b811a7e11a40ee8383026604c428e82bc82b3070447d80470356126c002849f00aa05640f98aa111ba0aac0848ec11d3a080475b4423a5520e0a0acc159035706ac20143e1920e04ca0d5c1c1006a18e400782790f122b9c23c415b93ee04446bd41598382011c01a8639001e185c3128159141e056c22e81ab19f60ece3c4840283b305b44f7803b117906ae9ef81c082b7056430b81c111f6003c12a840326da1d5a0acc1590382127424f88fb00660aac31c800f0c6a1a4c12a84030ee24db41608109035634e40ad89d28357070447d803305560be421789fa82b3011c0e0849f000a126c02a849d0c2e07cc0ee837706f20eca023c1c1001e18d402385f91ece4a7c0ec8607024e2bbc0ac84f704aa12743494159808e3d9c31c81c10bf2076409386070e02056401a800503e604241f081ab070615842b2892d250242ac32090708357002c31a933108b215ac840908702b642146588082808f06ac02381c1006a09445c0868908d232dc1c141ab808e05640e083e102b60aac01a8999123a32c424f9081084a11a454b89fb070641fc2ad856103550f860ac8f2c835727dc25889f4808f0564796804705560f840e0891d093e06aa1f0c15902b5011e0ac804702b700cc9bb8108808f094433a81c10d124d5c47d82ab001e0014005863503e635ec4fd8a0513fe078c1a5804707c2105c2d5848f02b622f498a88671046108c219c06b14e10f8615581c113e212640d5c50709ed011e15581c111f627ec007800b000a35ec0f9804713e2126427b82791131011e15581c126ae28141a581e304a21a244ff88fb13f616ac247815b008e22f20add357140a094433a92951566127c21980bd09ee27bc4e985f10d9627da023c2ab04a2070434489ff11f627ec2d5841726ae28141a585db0cea4a5401a8639001e056c3c484d3072627bc54480470a9e1c7c5008a031672308c4b6415b8556070447d89fb03e622620acc1c100660aac01a810905f206ac0ad88fb09ee127c1f08159122616f448e8ab3254516f6155810900660be40ad81c111f627ec0d584f7093e12744ff849913e20f84217867502b2244c45e803517ee357c4c0442f84a2266448e8ad50b0a3d5a1f0c1c10356056c27b849d001e18d47b3929f03b2181c349812715de09520adc03302120be415581c1006a06ac31c800f02b605ac1c1849b13de2a5c6b089f108b200141da8b8107c1056e0d5803302120be40e082ab006a18e42cf83f913f60e0c29f855b0ac215942b389f713ea0f2c50084b108fe19d4217815912264a940ad86d50d7e4592217c1ab0066042417c82ab1ece07643038a05021a20f20d5c03302120be40e082ab006a002c31a86150be217ac2fc827913ee27ec0ac89130b7a11a420982511332182c25889f509f210bc0d5460b909a379a2dec1c10a0f09e420144f7806a0e0c23c855b0aca0f2a212c5eb0ba90fe601a800b0c6a185c2cf933087c326641d08d6682b726ec49b815b139109e631c800f24050706019803503e607041fc842504f2437417c82fd0a0e2ab44a3815512364a944e082931fa509e621283e107f209e42de860b0ae613dc516460ba12e07cc8318033055618e4007873f0c162704547920f0dba148c988460b85263e522dec1c126ee00ca212c1c1084a376c1fc80330b7a182c17d8f39089642ca305cf2f0896423a2dec2f905fa46442258f60884b0f841fc873b08050f861fc81c104f200cc01a860b07c20be417e91911ec2112c22684250e522cac31643e18c1600d41fc85a1038209e40198639001e194c0b585bd07061c8c17d8f3907c242ca391c3f9038209e4797908f07c3112c2268ddb0e520f2496083e11a924a540a7465387f2100a316cd8d0705) (ReplayFast.packedGroup 6 0x27cc0378047014218e40078005001604e450287010df203941ab813d024a05b40a48ddd166a301445e815712c90526155804701b604e4502806f13ee27cc2ee80a1006a002c4cc80c50af60d2491b88a1104e01f44f784a90ac60e0a09cc00b0eba2e545b140db80de011c01a863901b604e438093570bee481c1af8bd107c20e0a09cc047027211ac2834139855601bc4fb80db13a60a3450286e3029204e40238035054235dc18942a18556274c056806f006600d431c800f0ace157c09a84d11a72417c829859f1c550a362fb875682930cdc1a29207140904e615580db140204e4475806f13ee274c37082cf0a8a011c0198035001e052409b80bf016a266445e81e9051a0c4c12e81831aee0a844dd431380de18e400783b2854315842d3428d83e6433a0c1c767052a0a349564149855601bc4fb80db13a61b84056902082730aac03789f713a61b84056800f027204d481040db815a0aac03789f7008e00cc0078005001607cc0a480bf016a0d5c09e8999117a481c092825d140a05b43b1834901b60af4637803705ba25940298a01177226ec01c8183051a3aaa06dc2ab00de27dc002800b001e052409e812502da151c02380bf13320d5c9038a050692177c05a88bd04ba17e405680a1006a18e436d92d50e3627bc24a803b01b61e341b7925f10761d2c28784af0ada167c4fd414980de011c01a8639001e05240ac92d5006e0aec09985671aee0eca0acc00f199a0b020a4c2ab00de27dc007800b000a35ec2f080ad008e028431c833706ea0ddc1ac8355038a26645e880c125f21f144518149058204cc2128c1109aa05640eec56502eb159c3284159808e00d46bb8402829328143b189f70bc2078c01a863903e61b6c96a92370cf227fc3228d6512ca0a943a1825b13760c6c91d413d858218e449083570df200dc15d40e5801603241aa8bc6815b0434155806f13ee011c01a8639001e002c31a80ad01ca04f426a815908222cc425283830baa05220acc06f001e18e408680ad027a134415589f7008e00d4002800b1aee05ac2af816d25aa045416089d2827b011c03782ab13ee039400286351b0a00d431c800b1126167c1fc841507064b542af870f0ac627d4940921081cb18d46c28639001611ac20a85930bde17b40ba8893178e0d5438040ad855601bc4fb8047006a18e400780050016100c3c484d50b422ab40ba8d7b178e046c1aa89d280df0aac01a8639001e0014005863500de266405686150be217a42fa861b1af62f1c1bb835513a60394086810f11d605e420140e5855602b42f489fb0c2a18d401a800b0c36100c2918ff92046161480c40ad855601bc4cc8047006a02b41c1813d095612a4072888f0c9d04f6155813d13e601bc4cc8b95140a011c050800f000a002c59880c3117a074c5ac8127180a25940b6815793fe00e433b8a06827b00d4056838309060aac0378999172a28143b180470142003c002800b1aee0e4c24f849d093230ac2d089ef117a27fc4f88d7b13f607a413585ab0bce04f4475815725fe0eac2a7878d14024be401b8949021a06b20abc63503e610ca09ec1e90aa200ec30892d10fe502b6155806f1332156c2ac855705e60aac002800b001e156c0b6806f13322e5450280ad13a60d1405786390ab21bec2aa8035275a134c0a485a0815b0aac037899906aa1f640ac8bc680df011c05082ab006a003c002800b0c6a090c05686f70fb228140648bd1018235ec0cb83930be214fc2ad85550ab205b44fa8a0105b605641ba8157058204344008517129211dc2cf87c108261e949b1806f0279055e05680470486002c3ec80c9032e05641bb837505560014007855b02da156450082db0aaa27d46bd81e30be21bdc50283490ec603045e880350c6a07cc28a8d2d0b3e104c4fd936316d216a448989810546055c080831311c105662ac80350726056410082ba82b3156401a83930a3a31bc32840ad8486011c1558035015a23ac2ad81970bea363c1c1835f02b1065e01a800b01922f442f88382815b0aac4e98341008e00d40078139015a04c42b781d3275e28140578159070502be08682ab0a7e146c28e85550ab2155c25f8a0113de1b7c0cb914907a24552056c2ab13a600cc01a800f000a002c0f980ad021e0ac46bd89210bea02bc0ac83830aaa145425f81c198aa45220acc2ab140a090c023803502b216844fd93e70af619e44f9849d13fd0566005863507d6116c25280c4815f248402386390c6a100c6c28b110a7102b6281803303e63fe48119003015a0a1c3f586410c7e20c480a901f1852022c80d40ad83e6400c01982931f01022e31c800f000a1baa023c2ab001e00140058047011602bc6e488c302da35ec05689d3021e056412889991e4a32c49e14159808e0aac002800b001e230c0b6808b015e37246bd80ad13a6043c0e08035072627bc2f8815908b20e0c2ac81dd13324a5447888b11d19077615588c3015e00d40e085f102b211641c1855513ea15641c980051582002c22a8047001e05b40458dc91af602b44e9810f13de077429c8a971ac240541cf89f083bb280433a86390db61bec34289ff04be123a056c04705560014005800f118605b40e08035015e0e4c4f78551011637246bd85f102b21bdc31082c10de228144cc86db14020d242f382db03ba19d422c92370706))) (q (ReplayFast.packedGroup 6 0x3c002800b0c6a281438086fb0ec602b41a2803713320924125830b061a02bc0598d8f017e22f40b689f30d2248e43228965197a0b34452826718a502be1558a05015a2664019863900721bec380855900de011c01a800b0c6a13bc5ce80b70706148462e8402806700e436d806f0cea011c05082ab001e0014005803306ca02bc50081390dee1f645028d7b015a179c4cc92370496227c45187c51292043415d82e11ef205b2057c03905561bbc0578a04827300cc01c806f055618e438186f902724d5c342899904be27fa09cc03900de18e438186f90ea600cc02382ab001604e409e82bb01920b7c343896504d227fa09cc2ab13e600e403786390e061be43a889f70a8a00cc36d8675008e028401a800f001604340ab89ef0272045c0998aff0aca0e0a09cc63513321a5412d864712c9045e037804705561a1c05989ff04d622f2019c0390db601bc33a82ab001e00140058117140a1bdc37789f7140200cc497816d029224840868545007201bc3a886db0cea011c05082ab006a2f841c1813913e6055c4f787771b42100a0abc5dd077a01f441f85108273079c490810d0ece00e436d806f0cea011c155846d0d0a02d447d89ff117a27ec24b848f0a8227bc2ae89f480670aac01c8117140a1bbc50086f713ee1514023806f0ea6003c0058033057604cc09c80c901821a14608864c827300e436d806f0cea011c155800b0d1e1a1c4f980c313fe3044244896516e60b62019c00f00160aac0028d7b0072045c50286ef14021d9c37b89f70db601bc33a8047014200cc16382e105ba05b40ad89bb02720d1c4cc81498d1e1a1c4f989ff09122eb209cc5e103c607143e092f90f4a1fd41478792822f00e436d806f0cea011c0508033055618e4007800500161d143b180ad1332092c0578a010df21f646bd81e30bce0d2c91b889f1146497c93687c51292043415d82c705c20b743fa816d13760a4441b40af80de011c15580ad1332092c01c86db0cea02840078005001600dc37882bb13ee04342ef80af03aa35ec1a59388815f1d140378047006a18e4007800b0c6a02bc26a84d10b42157c6bb84111902128c34840af808e01bc15580350b3e27ec18293b2815b1d1401c86db00de19d402382ab006a18d4121834917c21a64236847511f60e0c4fd85d9246e227c9368711055601bc023803508ea0e0c01c86db0c72003c002800b14021be42ad819302d900e6037804700660aac01a8639001e18d40f980390ef2281405689991c022f8434c8349070611b405a853f11f622f44fd81e904ba02bc4e987d907f627dc3c482c7006e0b748348a011772060c4dd40af855600e43bc8a0500de18d40568699008e11b447d89fb0bb2266405a88bd04ba2f847008675014200d400783b708061b7c43b8a00815b00e40378047055618e4007835b015e04340ed85f50bde02b2057c2ab0072011c05f89f3016622f424580a1001e001400580af17460fec9f9816d006e259450082670a7902be1558039008e02fc4f980b30ef228140378675014200d4007800b13a6045c59881390706317c4f780af13ee1d3c966807c815f0aac01c8779140a0d1400780050016049c057816c82730aac01c8779140a0d1402380bf13e602cc45e848b03d2178c03786350d221d8c33a80a10016129c25189ef082227c455689fb0b5614dc365855113ee049c4754117855600e403780470c72003c2fa85ef03aa02b64fb83cd01b500e615580350c72003c01c8a05015a241430a85f30bda2a444fb874101b7135444940ad855600e4502800f001600146bd806f008e00cc01a899901922f4423684750d0a0e2447d92d713fe27ec4e9825f0bb602b49d5810f172e156c47540ad855626641a3806f0cea011c05081c50f861f841234039801e002c15580051af601bc33a8047014218d43a285e7069602b406d89d3058204344a487c30f8a1f84451874d00722664064869308da23ec4fd871f140619944c08259048d00e6007800b055600146bd8047014202b406d89d3058204344a487c10f4a1f141a5876303c601bc0f983550e82092415e8c6f02520dfc01b82dd12ca05b450089bb0aa636ac1b993130072260448988bd010e090206dc00f00160aac0028d7b0696179c3a2806f0cea011c0508033006a18d415886e30dbe25244fb8a010f8a156401b88a3032e13bc5ce80b7070617a469488de815b003c00582ab000a35ec1a585e700de19d402380a1246e228c3e28949021a0b0408b89d280df011c155800f001607cc03789f7015a036c4f992ab027205243ab8a0502ae03944e981370dc6403c82b9045089219048268c792085055e155813902921d5c502806f13ee055c5dc86e3006e0fec4e94157836604e40a4875701b60aac4f98047006607cc0ab81d3054242e48f2911523321904884863f23aa1ec48f1808b02c2160c8f042a1940a15ec33b8c0513fd055e09c81490eae0aac06d89f3015a415c0ed835b0af5052609c80db015a0aac03789f7008e00cc31c800f0292274c0ab8a050dc60a842f781d509aa27ec69c905f0b06414a150c2ab00de27dc06d814913a6011c09c8157140a1b8c95589f3015a003c09b83c12089055e00585fb0eb20d74064413981b601bc0238639001604e40a487010bf61d545e380c88293011c07281d5027904e636d82ab01b6) (q (ReplayFast.packedGroup 6 0x18e436a86250be211fc0cb85131a61076e4cd88e3007622d20cbcd2517820a0c48e416d8ab218940ad81490be218e428c86fb199611fa0adc1490be200d416086f10c96127429581aa829300cc0078005001607cc0ad82c10afa1bc40c9814902da0b7c11182bb0852217c163416d82b6336c160415b8be200d400281db07aa076c0cb815b048617c401980350c72003c002800b02da00f432283830df6156c34284c50852217c58482c786ea4c8c964416d8be200d421181db02da0014312849f029a01520edc16d0be200d431a81db0ab20e0c24e84991022193a0edc16d27dd065e0b685f1006a076c1c18559032e4fba0e2c1c51d610a860d1830a832f00d42f881db0706156c2ac816d02b6090c00284290c960a840cb836105231a143ab419786ea00d41c1855b10be00c40f98353054600d41c185550ab6156429f80a10066054c31c800f000a002c36a8a690e86060444b8197095e166458982cd1aa6050414887a1037a4be459d89ea854300d42f881db0706156c002805902da087c42f8429006215542ac853f014200cc007800b0eb60c2c18682a106460ca41938181112e065c257859916262c6c16382cd91ea2fa441042c78066054c6a982910b1606f448842a1806a17c40ed83830ab600143ad842902b6090c019800f2592065c133859926e211da148c00f000a002c4ab8937128225640818852832f00d431a85391b0a166a0b6c15b048617c40198035001e0014005837706fe00dc024816d032e076c1c1855b051f10a442f8618832f17c401980350c72003c00286fb240e2f8423683830ab61454214859b259105b601b83770c7205b437d84c50c9505b601b819702da23fc474804911d60ddc2f880350c721d6c0ed890307061b7c2aa88f50ca20b9447386d505061afc8e2416d806e05b432841db8be2189422f853a838b249c746416d809200dc1bb815b048617c401a863905ca192c01e84c507061bec2aa816c837300d41bf80370c721b543a18049058e279c4e989b913d627744f4830f0d7e1c842d981b882db05b40e289d3137627d408183ce838b05b408488db05f6408c09d8fc682db404c758813b1f6d056e31c816d1336056c0cb88e3038a265c14781db06ee00dc17280491366192c4ca8999098a0a0c4db86fb0de90a3e2f8803519d1076e0f9822306f20e0413d8303116a266401d88db1d6107160f982c10afa1bc4983865082b705b44cd80a10066054c0028031038a10a402c88e3126615440de899702b60d3416f82ba837b0d0c08781bd111507162f88035000a156c1c1849f038905b605b816d03b6065c12388dd04d300b4746424783e609bc17980370445065e593824682db065c0ed8197038609a423686351b0a02dc0b682471d6a223c46e42698ad604242f88445006a166c133913122ae48948a642678a26130a0e1c0bf0066003c0e192c8832f00d44cd819702da265c12388e304ce130c22f84730a56156414689b3136e1b7c7e2902102763afa133d0171d6a043c01d8933016a22d2123c5f1006a18e42ad894b248e0e0c261853b06ee11849794197821200d40cb855b048e130c4cc8b4f2261065e08485f1000a07cc214885f11c62f440cb89331582099c898901722ae431477d810f04624b2a133c555006a001431a8d850a262c4c2cd8d511356096e6cf9140848f02842f8803302a600d4002855b0706065c24e8499093e07340be8167135e015c45a8303135624342d782eb077e0c3460341db800a02dc02a81c5835e015a024c3770091070e05f884082db0b0437893df02da064e1a6830303070dfc15d416d82b615f416086f102921bdc2f88035070614fc2aa851502da0bcc16086db133626cc47188b505b6125401d880c82db02840198153006a003c00580b7016a03d44cd89b71266268c964817f00d6022459d859b133a35443df83f7091a16c440e841e82b70b0437881490db61bdc050803302a6003c002842900b201549648881093e18244d988e3136e24cc47682db167621f438441498be200d42ad8147a74a0e0a09ed033204e0bec823413985d6223208bc6350d22192c388875a815f12a448b40ad801e4fcc09a81471821027e1978cf080fb34cc4e8406fa7e61942019c8c30065011e6088650807b002c24e8df080731c4465d4033808e0aac01a8639001e002c0378039006602b43a88753007a2f841c1807d13fe1a1406489210a3a027c046407d807218e4019803500de02b43a88047007a2f841c18abb001e18d434d869508da23ec2698402807b0aac019806f008e092401c80ad0ea61d4431c80af011a00dc34389ff00fa02cc45e80a10cea045c4b28035001e027c1c1863503e64c545038867007a15d44f783ab094210ca08bcbe324fd01f6155806f015a1a3c4f980af13ee177401c87510c7200cc3a9808d13a619d402380a1006a003c002800b1af60d0c08d81c50f86209c03e89ef0ac62bfc1c140af855601bc056868f13e61a1c4ff84890ed200e43a8803313a61b6c33a8047014200d4007800500161bb450082cf015e35ec06181e30bca0d0c69089ef09ce153c438887b24524be4427845303860fdc2b885a113f502be1558039015a1bb4500806f0d1e27cc34389ff09121d4c36d8675001e001400581171b1e2eb40b640ad855600cc4e980390db601bc33a80470c72) (ReplayFast.packedGroup 6 0x277208ec11d0282076401d816d05d62f2c0a6411d828200ec0b682eb18222ef44638a0d143600141da803302a607cc1cf81db131609d492b8241023a0ccc4e2891f10ae293a0edc0711df1076601d80b7028218e40e1c2c10d9e1be20b8c41d073e207a0b6c6510d9e00ea05bc03b016e05d40a0803b0bee02dc0b68377006a00141c1867b248d05b631c875d02da01ec046416d806a159c4a58bd3070502de2fb803b028200d431c82eb016e0e242b3816d057602320b6c5f70c720d6437e82910c9502de01d82eb0c4a053201dc1410076076424f80b702da17dc1a981da82db02dc0f9816d0076076413d8223006600d4007800b02e217ac2fc8181064e070c42f8a68838702dc0c9814102e217e40f085eb1082002c019800f030218e438081d9093e05b41e586351e4202245bb86930c8a06e20b8c0b7028205b40ec849f079600d431a838302e211fc3ed936e82e302dc0c9863902821c0401d816d03e6076413d822302e2001421481e1048e06e65329020816f00ec0b681f303b209ec111849f02e205040198035001e0014005863502920e0c0e18203058202dc18581b9085206240bf80910c020cd4338424784060b040f0800503e6157c38a92810552091a0dcc14904f6077c790824d0371080e31c8b66816f070c0ec849f029200ec0b681f304f6088c0a083cb00660b0405b88f10c960d840e686a508fd02de1608375038600d40ec849f02920e0c01d816d03e605c40a083cb000a19142af871525020a9410180b7174a0784123cd31164624c451b89dd0dc62912101c149006618d41b08693039a11fa0e1c03503b2127c0a48383007605b40f9827b044605c40a08033001e0014005935714fa06240bf8091076a076c1ac83e105221d5c32581c30abe1c54a098c8283b718e415d808d04061d6a0ecc03b02e205b40a083cb006618e4007800500160154123927f27da0de41c0857d060605240ec870104061d745f0845903be2a1c0c441d9807605b4002805524fe0de41c08303029215f413e8257045e091c0a0875b037607f414741bb800a0154007800b037607140ed81d9000a01540e28cbd061e0b1c609822502110b1e50b8a0d142219e454641bb997a265c4ea88e913a627ac45d89e5092a0b4c19d830f0cf248c201dc16d028218e40028377006e0b7c02482e50dfa05243ad8a651a0220940dd8055051e00ec0e28ec91da2274c17d8ec28077076c16389d511d200ec45d42c7997a0b1c47b88a711fe23ac12e82cc858f18e437e82c7007609745068a1313de0b3618792ae858f231c4b9811520750a3e0028055137226f447388b9007607120ddc16d0376050401b82df06ee01240a486390dfa1d6c53282e5070e07cc11080f3016a04240f08f8f2076417c807829305b1070e0a48033006a003c002800b085211b42cd8188837700dc9d2417182e24e940b88639028205b40e182df0dfa0b94163800f09aa00cc2cc84d104f20f2c01a81f308f20e0c275828f038a06ea147c04906fe00cc01a800f000a002c14741c382e2003c0a0863909aa00cc2cc827902da0f2c00293ed00aa192c24f81c282e305b40a080050c6a00dc32281710932127c02a8810858f05040b6863500620b1c01b864502e208bc69a42c7801e050431c84d50066166413c83cb0c9612740e1c6a508ed05b616381c302da05041668651006e05c415d835517a10b360e1816d059a00ca16cc2fb13750b1e0e1819302da00cc00782c725920b360e68c5105750b1e0a0816d03860b040c98149006a18e42cd8d7708da1c4496a41c3828205b40e180b5093e001402c83cb0ca2080c16681710543224c01fc96f11ee00fc5064171806a18e4007827902e1080e01a86390e021c441c441c382da001402c8141088a18e400588dd0ca2193c10180c103c2090c9ab81c30d123a447478e9b0e0215ac74a82fb10aa3a62101c49d006600d431c81f3039a073c26282a082db001402c816d11ba0504327849d0406194416382cd83c23a32163c0350c7207cc2fc873305430e0c3808715038a0aa40dd42038c9e12740a083cb006a18e4160819302920e0c23f868516cd066e31c87010e6607820cbc1930e0105b60a083cb006a18d424f8aa701e62c541bc83810afa0c0c0a4838308fe1a4c1f0875a829300cc007800b0bd617e40c44141806a17c40a0814919c9056e3208eb2829325a40a0c1af029200142f88033006a003c00581f302820e0c24e8499093e0154688864b013200dc11183790702077c1819323031105062aa85590a7e18940ad8149000a1e6c2f8803302a600d431c800f001607cc0cb93ed006201544788ce300d605b44a181df06ea0a8c36a874304062a6444b82a11636066c0a08c7c840718e436a8033001e05a4a0984d31905040e36c82031346040c4ca416d8be205b42ac819727da192c1488035000a0524312805519c601ac10f88f1006215540ad879b0c72003c0f981b9058e0dd415186d50e860b34709941309a634c49088316859b15542ac853f0066054c007800b0302225c1508b1b059a066c0a0cd5302810b1e019800f000a002c18583bf064e060404e82a1958e144c04841b98066003c005817f06c20a820cbc16d0aaa156429f862502b60524002879b0be20ddc1c3929500920b940ef875b044203cc32581b9038a076c35285550ab2)))) (q (q (ReplayFast.packedGroup 6 0xb7c9f6406f81221854312804f007600cc007800500de156c28d8055034e4fb416f8131038e1ed423f4165938626ec4ca897d044a05920d3c04f0ca101be0b680910c2a1894027803b006618e400783cb033a1f4415f813508fe1a1437c806e833b024402793f1007505b6027864a828f1f340c440918076013c01a80330122072c0a34091809e00d4048804902d902460278035012205b60a481468123013c01a80910be2051a09cc37907020c0a05bc42106f20c0a048c03b006a18e4007813716ca1be496a8bdf0711013e01d8033006a18e400783930936013c1c483830df2072c42d8148809f00d41c9803b021a00cc0a98639001e001400585650aba1ddc62f87d1057e07240b6813905be31bc02786db0df232f426280b7149a23fc52081d9012205f40b480970b6a07dc4929257033a273205bc033007600d41c985650fa204e40ed8ad9021a0afc0078c5f05be072463786db0c721be4262816d03f202dc0be83f30aba159493f822f034e07f447a8897123107e65bf855d0aca00cc005863502ce05a420987cb03ee28fc4fa89a311ea262412f833b06221ffa0fbc3f3034f1ddc2ae8565006a18e493f83ed070207f436a874302ca2fa408181a683b718546b741d996fe29345208a5d14ae233c24b8540827300ec0078c5f0aba07cc09c82dd0343027c151419f86460c0a09cc0350726003c01d8c5f006615943e882bf039205b431c813900922d9437c84c50c9905b631c9357252a1be415e41398aba18e436a803b006600d41c98565057e07240078c5f0c9a131437c83fb06fe1d0c0288141027201d40388baf12dd05065f485cb0d7a290203ac6390daa047403a81398c721be436a89f7177223ac1848ff4823b07cc7e8917f0526436a03ad13903e60bec0fc911880e347148f382fb233901464e289bb138626545d889d1139e2fa419d85b300e900ee01a8051058218e401d83930326052438d86f906b20aec96a86851155014601a803b072618e402887010dfa17dc38d4051807600d41c98051041a047403886150ac62994148864c80e30474038803b093600d41c9800b0c6a0e241c18a650bd617e413c8149006e190c4208693027214342848a7b17ba053c0268b850182182c8c44139806a00ec24d83890c6a0e4c08e8a650c860e0c0a485f90bd621043498071027227944f589970cf2407209cc1490bf217ac42082790dc626dc52d88932046406c80e846308e215fc6fa411d80e200d401d8393023a18543bb8138823b00ec24d803507260e0c2fc80db006a00ec24d8383029201240a6411b806618e40be8167126a3282028c03b093600d41c9811d12c619240a08a652042046c1c185f9029207840248051029d046e01a803b072604744b186490282299481089eb00e2279c30a8565023623a453d81df016a02fc45d899704ba191c4f28679092e2eb20a0c49b006a17dc1c4811b0eb50476038803b093600d41c9811d0bf20e0c3bb8035027336d4449411d80e200d401d83930066003c005811d0bd617dc0a48181064e0c0c1bc813920422994371864912f104e60f0813912550476038803b093600d41c9871b0706159453d902114ca1b843ad8975023707cc1bb8379023501c601d849b006a0e4c31c81f300e229442fb83890e361bf4046829106ee0de48f8896f02370fcc1114071806a00ec1c989df0c6a1d14038811b14ca1c6c32185f90292292442089a70d2619e480e82b1226d046e01a803b0726046c4b780710c721d14380849b001604740808565070605242fc80491082253453f89a7118e03040518f54823b291c019800f001607cc0c389350aee271419283291316293c0fb871f2235046e038803500760e4c3a280b70c922994080856500a24f2a080ca470c721d14380810113ee1c948ba41018c721d14380803302ce036e0f09020816f126c0198035001e002c0f981870aee060402483810bf2088c1f9838280e318e401a803b07261d14380849b0bd61c6c1c18a650aca157447b8a3700e2247c0808fc480e318e43a28701006605cc0b489f703c2253481782f7207500ee0198153028200ec05b816d05d630440ec811d033e068410180db141a231c5288a1b131612443b18071023617ac0be8173129a247c44885b90a160d8c29f80a1014634dc5df411b85d630444638a1b00e21d8c24881e9148e17641908bbc81b7068431c870105d630441e5800f03b627ac5128a1711a6264c246854300e2036c019815302fa05cc4ad89290bc2046c67e850a83b7068431c870105d630441e5803303b61b8c152817300da3c12152c639001e036a0edc5df0ec6275445d89d712fe12340f480710642076a101c16d00760bac101419f807605b4175819f040705340ec803b02da0bac60880b7028218e4007853f0ace05ac2b08a650122169c5e58a0d118e29445268a37138a291c24a81e90ec6152c2d485d90dfd067e08e803b02da0bac6088141079600cc002800b0c6a067c953816702e6218c060841315b2053208ec1d9007605b41758c11028200d431c80050016080c08e8ba910e6053490686cf0daa14fc3a18bcb149e29344e285b71135080e0a481d9007605b41758c11016e050401a8639001e001424c83830a7e159c0b5856114ca024494085a71796291c36a8a0d118e29444fb8a371aae125416541dba41a) (q (ReplayFast.packedGroup 6 0xe0c0a4804f0d921cfc321803b06f21fbc0ce80b501ba0944456838b1ea102d60518035007e158c1c18643007600cc07980f5016e0792051c03f006e04a40f982e9009e1b2404880350c92158c1c181490c8600cc00780050016352c051805303b607641bc8171016e225c05a41d98066003c0058303061607640bf41db8066003c00585ef03a20c0c185818703b303a4a0140a3806e0f9c0188649006a158c1c181490e7e00ec019804d01ba028c2fa85fb07f6072c0e8931f06060c2c12888b304ae344c1c5869f10d24b6461e87cf12e607a415a82d10421028e06e8149006e00ec01a863503e6028c221817114e20de434a8d13115a0c0c15e875911660e2c50389731171028e06e81490e7e00dc019800f001601ac36780a303570c0c15e81890bd204da051c03b03e61fbc0ce82510716386c4568177139500fe027870d007d012e1c587a2807f00d401f85670706052402786c90e7e0014940803b079202440f982e9006e00cc051804b00ae193c346827f0cca198c18581d1033a06ac895940303c906ae00281490e7e174c940803b079207cc0358c6304a2344c0d587a3037700ec68e81bb05263f020ddc1f32206350c87c911722162c7486c41ab800a4a0401d81f300fa06ac65889b7133635444ce89a311a2267c3b18dbf090a0c820d5cd2305263c620cec033001e002c0ce404b806a159c1c181490e7e00dc01d8033001e002c0f9804b0c8a087c06e830b03a21fbc12888ad1a2605c403589cb02ee0e2c0cec353081505de6aa8f1e82e300d431a81f30482388a0a4c03b0066002c31a8cae814731dc01fc03b079200d4048804f0d9207cc17480370066003c00286350146500c094871507061cfc0a48089010e02dc3bf864504fe01641858adf03a20394098853903c20574638803e82bb00ec1e481c505363a4a0a4c03b0792001431a81f300aa33cc06e864f154249fc117869506f2095c18182bd0eb215bc29c81bb051d04a6386804e81bb00ec019800b0197073c06140b78c6a0224043866e8147013c38681f305d2013c3648897001e001401a8091006e00cc00587150706028c02c821f0616074405ac1810bd200cc15f82c103c23e02051c033007600d40f982e9009e1b2444b87150706079401b800f000a4a04048800b0c6a028c93f827b0c8a08bc1bc92750cde0c0c2218597030d028e002800b0c9e2c543328663012e01b40944091809e00cc01a800f00160cd4194817f030e17bc4b8404f83e60ba401d8033006a18e40078005001618d43a1837507020cd4194833302fe061c2f783830ac615642b3855f09a24a0444b859b08224b4c331878f022e1c443ac824f071605946548ff2807700cc01a800f0076013c01b8091014602d40ce80b701ba0e0c2ac80cb07961f4415f81350e8611fc55983fb0dde4dc206ec0dd0c6a127469a412991ba399a06ec0910146001405a80b7033a00d433283330e86032c1c1849f00aa24ea065c04f0076003c2ac870f0e3102de5e680b5033a0244051804f006e00ec0198035001e0e0c2ac8039057d02d605b80910146001401a80b50be2013c2ac8383093e015424e8c0e816f02440518005006a02d42f8804f0ab20e0c24f8055093212740058a691276026205ac0910146013c01b803b006600d4007800b0c6a0afc09a81cb02d20fec05a933112ed02d602780370122028c01d8033057e003c09a83fb0dde072c3e883cb08f2095424e8c308123013c01a839301221c6a051c04f0ace00ec0198035001e00140058635029217c40938383093a126424f80a3012e05fc5e6866f065202da051c035009e159c0a485f10706126424e863501460cc433740a3809e00dc43980350ace05242f883830932127431a81f30cde028c60c8240814718d401a804f0ace05242f88383093a1264337822d016a003c019803b024e002c0ae81890ad6127c2418129000a1e6c01b844500d6054401880a3117e231446688c1117225cc2a481d9073e05c4121817722ed028e0f480a326ae032c13586a30efa0372065ca3f14be28444aa8a1f0ec6179c19040a3819607644aa80a3135d057601a804f0ace05242f88383093e126424e84830076049c002879b021a00cc005863503e60c9c0b983030c36210419b837906a61a4c5e882550a4e193c53b8031192a29a403581d9147e297c5088a5512aa26bc46685490b521d8c2ec81e3143105260278567006a05741c1809182920244193819c82bb057400281ab093e015c24c83b5093a120c01d8031009e159c086803302a600d431c800f0c6a07cc5e6866f016a0cd466082e909a21d0c4ed806b27520cdc0e48741026e0d6401781d91492297c5088955135e23342a187630bbe028c1c7879483b3282c35188670aea208c06e88bf118a1e5c460415d800a06ac24f805709321274005863503e6025c5e6866f066605720d5cc77009d067601d8033001e002c0e585eb030102d624c849d009e18d45e686c90e4d024601d8033001e072c0a4813700df0d34181404f833a013c00280b500b20884048803b016a0f9402786150c4a00cc03781c7035505b65f48141138501be037803b000a013c05a805911e2024401980350c72003c00582bf02621e6c2aa851d0a2e31bc5b2837502fe21cc36a8a69010e320a05ac06f02da013c01d800f162a02d40988651034f) (ReplayFast.packedGroup 6 0xcc15f8639001e002c05a8193058205fc37c932103070d640c140b580660afc31c81e10dfa04ac990817306ea0cc405a412b8c721bf40f982a90066003c005817f0b9e1b0453240b5816a399453240ef8bd2289a05cc03b006603bc9468ac2816f00ec31c800f0aaa34f205ac1f320be40bc81d900f1dc60bec1188980813f0b040078033001606242fa8a6503d10246019800f001647ca03fc1f3034100fe03f8091013e02e401f8033001e002c0f980b5030e0cd405b82a30eba0b942d640b7806a003c04880b90066002c05a8187066a1d0c01f807f013e0e0c3ae86390daa157465540b5816e024403f809f006a02d42cd40b7807e024403f809f006a0e0c3ae8777195502d601f809100fe027c01a83830eb61d7405a80330c7202dc1bf812b038e0aec3da808c825702dc1c0800b007618d4208809100fe027c3ae824d0cc61a5205bc09100fe027c3ae800b007618d4208803f0cc61a5405b803b012201fc04f875d006a1d0c01f8639196a0c2c09586d50dd232aa095c2e50c9902d605c803b006600d4007800b016a05fc19a87430256166c9699402825718e400787770a2a05ac2758568816f093413787e2813f17ec2f680b480ff18e401f80b70df606f403f85f5025612fc01d80350706155c01980910ab6027c0e3880b017204340f281f30381079601d86350d3206ac5e08d6703ee079408482fb22de32c47ab41f7807600d44ec88e913ce27ac4ee89d519a6121c6a987670bc609941cf891113ae0cd433486630e8625fc4f286b704b22faa04fc03b0bea12fc31c86fb0066003c9d684d302d207cc328809f112e0c7a04fc1f3013e23620dec12b0c7200fc05b86fb012202e400784d114ca06f40ec4101820229420dec0b700fe00cc01a81cb192e0e0a095c0b700fe00cc01a800f025606f40e5846f026906f605b803f00fe04ac532803b25562a3c31c86fb012202e401a81f303d20e0c0de855d22aa49ac89d90cf052a45c20f4c639001e17bc26a81d980764aac0848893227645d417d89f6837b00ec9558035001e07cc1c184050aba13ac2b0813501b645549358cd500764aac0f983cf05060a4c88789f681b700ec95581f313720a6c7f391b3052643f205bc07f012200fc01980350c72036c16f80b702561be416081cb18b504ae2fa812a81b718e415e82bb025e1be205bc0350c720dfc16e86d50e8501fe04880b9007e00cc01a8639001e002c0bf83350e8601fc1c180b702561b5406d82dd057a147415d40db806a002c0078033017205fc19a87430c721b5405b855b0aae14fc35b803b01b607640f281e9037a28c436f8a34837b00ec31a81bd014202ac0d5824d17da09420f4c9570dbe256a0dec3390066054c57c887d0379079650086df140906f6019815303ca23fc0de803119ed0796167870a83b300d4005800f006602e40bf83350e861adc01d815313b223a44f389d313d624e42f18d5303b20cf48fd87c083b324e401d89d90142029468a94151175036e00781310c721bec01d83c9204200b48aa40b78c72003c37c8159026e299405180da80ff00d4005800f0066024405c817f066a1d0c05a803f0c72001431a86150bd2165437c812902b204dc532807f0daa06a465f920d09f2311c02680dd252a0e340b840b58066003c005818103120cd41814091807e00d404880b5016e0e0c0ed81d883bb3d1c1588f24825300cc31c82bf0df20b0409441db8066003c00585ed06a606220ecc37906ee0dd40198639001e002c0ec834d031217a415f8c5883b300ec0198639001e002c0f9856f16da04a42f4818914460a8c06487bb02e206ac5e08177079e0ac4801901d052601f20bbc03b001603240f989b919a634540bb41ab936e26cc36f899682e300ec0f9916d00fa2e3c89d41298c722db42b781e1037102de05a8091006a0dd43a1837906ee00fc01d80330c72003c00581f30c2a02dc978855d0aaa2a3c27582bf02524b4c2cd818914460d341a980c91c362aec0f08a65201e41145ec8f8e8253024405a8033016e155415f803506ea0de41bb803f007618e4007800b14d205fc511834d06a6032455d81e114ca03c44568f2a816f00d41ba874306ee00fc31c81f31a9d02d601a83750e860ddc01f80330c7207cc0e88383016a0d5c01f835f0252299401d80b7006a0dd41ad803303a20e0c31c86fb03920d440e680910e860de4002800b0ad2015427580f10c9631ec96986650b360274084803b25562ed44498100825300d401981d106ea1d0c1bb803f0c7207cc0958d4e816f00d41ba803303a20e0c01f874306f20ddc0f982230c72194405ac55d1a9d024601a83750e8600fc019809103a2028c1c14091806a0dd43a1803f0066003c005809101460e0c05a80b702fe0624a01859507a613e205bc377016a483401a83750e86028c019800f00160d3409b85230bd213e40c083d3280502d601a83750e8618e45e440a38c7215845e4409186f20ddc01a81f3044602440ee838281230ddc30a8150809f00cc0e5800f001606aa01fc0a3006a00fc2b183830122013c364803b0066003c002800b016a17bc2fa81d125560c0c1fa818724fa10fca0140b58252013c3648091006a00fc32485630706052439f8643006e00ec019800f001602d4181830b081605fc98f9403178e08e405b8280816b00fc09480350ac6))) (q (ReplayFast.packedGroup 6 0x27e019800f15e9024e0e581d1039e0aec6e1406f83e60aa40198167064e01bc698407f83e601fc31f8fa080ff1adc017803f03e60aa4028807f14861b0c4e1407f805e1adc02880db007e07cc154807f0126138427184dd09be2ca401780db006e027c05b871c81b700cc01a8639001e134c2ca8d5b09a102de01f89cf0eca239c01780350c72027c1c1856f016e17a42f68700816f1b6c01d89c1006e00cc007800b016e17d444a8189126e2744420810f14f102de01d89c11392175c31a800b082a1b6c0f38639138a1c0408a935f0ea24124223904e813f00ec00285630ab20f24940926b239101fe35b802f006e00cc01a873100fe0afc1fd81cb12ed024e4dc89e90d8a2772028c037006a003c2af8051070613ec42e871c80ff07cc35b82a9005e00dc01d8033006a18e4007800b0c6a1cc40c982c105764aac377837506ae0d540bf818901921a6453480510342134403f8e1b178221fc3148b23134501fe01d86350d3207cc35b82a9052e24dc4e2807d11ce04443eb4051806600d42af83830b2a13ea017c03f006600d4049809f06ae00bc0c982bb05be0b7402881cf070601fc626816c80ff18e43698fc3189a06e203ac1f321d2446417d90da80a30b0431c8e050e661be2017c09f012600fc019863900a20adc01786d100fe02da017c093013e00cc0e5812f00a20adc36d8035070614fc01d810d007e34ec0f9855d00ea0aa447286b719ee00c401780ff0e0a23dc47988ef1202036c46a40ff9a7600ec5188925149a284c53180db8bba16ec3fd4075813e014436d80350066024c0e583830a7e00ec09792ab038e0d5c01f8639000a07cc3698cd701b65054131805511ba1e7c03a40db8076027c049812f255600fc31c86d319ae0d5c01981cb00a21be43ae8035070614fc0e3810d000a18d40f9869501b601640948b1505ae140409f879f0f4e27044ca88b90ef6212206dc03b013e024c09792ab007e18e43698cd700a21b6c01a803303960e0c29f81c7021a0d5c0a9800503e6069c2ff827d00620154078806b034601d41d682d3113a04fc07f8b99033101d601d926b138227344de82db090e2032028c0350066024c0e58383013e04bc0e3803f00761de49f983fb1016012416e8c4d0c721b4c01d86350d32003c002800b00a205b403a8c7f12d625e433e895e813f024c01f8033006a18e400781f3013e072c09a83830aaa1b4415480b782da02dc0b381b91f8502de0f986390da20aa4081409f812600fc01980350c72027c0b485ef070602dc36980db1576040e0b688971f85036e05b80350126027c2f78383006605a46db803f0ef2036c30488970279036e31c86d300764aac53285cf0aba335c09580db022a27dc5268a4f0203271435e8070816f00d4049809f0bde0e0c6db803f0c7207cc1548cf109d6182455d877914ca076204fc093007e00cc01a8639001e002c0f980b705521b4404f83830aba040449a818682034bf4472409f806618e40e885fb16da067c04f40b7812600fc01a8639001e1b4c05b86150bf617d45b684d514ca027c27d811a816f024c08e835b007e18e401a800f0706045c3bc80b70202040a08bc03b0c721bec37e93af0aae1a1c08b411d807e18e40498035023a05bc1c18103157605b40c2c8970ee5040e29f86390da600ec01a800f0ef202dc95584d514ca173c0c28cd70206354c5268a4f14a2247c4e28a470d7a212a0b7c6390c6a17ec2fa8b6d1c0229940b8411d812600cc31c8167023a17ec5b6809e823b024c0198167007e18e4369803b006a002c1c1811d0df61bf455d85150e6612fc0628c83010f07cc198808702dd047631c800f0ef202dc080c4d514ca0404081c03b18e1024e01f803b006618e4007800b0c6a024c0c081891082012419388e506061b4c1a9834d0df61a640988171007618d434c800b019206ac5e0817703ba34746a18cb1063902d60f982a902ca040c08e4093807e024c30481f30c721b44154816d000a375405a813d03730684084917305f644e20d0c30911d5060e32091a4827b18e436881091f863edc7e382fb11ad02d60f982a9006605cc44b81f3063d024e01f80330c720afc04980b5027a078437e81b90c721bf4019800f00161b042f6817f011a0dd4958413d806618e4007800b03260b040bf86f903064ac205ac03f012600cc15f8639001e002c05a8193058215f40bf86f903460d643748201061504a60f982a900764aac4b08915075902d601f809300660afc01d92ab006a18e4007800b03e6078437e80b502fe0124360812914ca0e0c8228f8f2076403c2ae829327ae49aa05ac6390dfa078401f809300660afc01d92ab03e605cc0d180b50bda1ba4046837705461b4c0a0813d1c41050601d81f3053649ac58f8c4b162e0f3a095c03b255607cc63a40b58c721bf40f08033057e00ec955803f006a04a45328383208a40bc82f903b0aba0bec36e89ef077a27da049c033057e00d431c800f03e61b4426882a9016a024c0f086fd025605040948a650b36414c498905b10fe13644e14141806605cc0f982a90076003c00586350bda102c482841110fe03240448d31115a2e2c58f409383e618e436882a9001e134401d8033006a002c31a8193058215f40bf86f9034617b41ac859b0616104443f80930112030c94a88ad02ca05045c58f42816b) (q (ReplayFast.packedGroup 6 0x3044343864e807304e402480a1005e00fc01d803302a600d42b383830ba602b40e7864515860d3c4208bc70d0e20d41818675061a0c9401c819316ca043436d80510eca01fc0448045137a24fc50b896700de260a044c03b0066054c51a8947138225ac037898680ff00cc0a9894d14a227144c5896f00df078c0df834b05a2098467f4051807628cc50a8a4f008b150c0ab4039806a00bc0078b5e805f00fc31a81f3005e00dc01c80510c8a04e41118649008a217c210866c808b07cc017803700a200e409c8223000a192402a803b263a191403f8033006a003c00586350fb61a540458559022203c41c184150bea17cc689818107160c9c044862f054621d42b781771a2e45b404f870d008a31fc037408b811600ec01780510c8a18d401c87db0d2a01fc019803506a60d441a680b707160afc0f083830e2a4152045c039005e00dc02886450c6a00fc1df866c80a300e403f802f007e00ec01a800b01160e0c2af8093016a03243888050816b024c019834f1082067c0b98184812700cc0b3817d126a0612028c00f005e00d404583830ab200e401b8b65026a157c06d800500a2016401d83c91286024a045c00500a2016401d8039005e00dc0458b650ade193c05a8b25162a23740e289d9117625144cb40b5807200bc01b808b16ca15bc002805100b200ec1e48033006a073c561884102221654049c1e105420572045c039005e00dc01d8033006a18e4049808b158602b41a78841178e1a1c08882bf032d022e0178037012600140288059007201fc01d808b164a2c5446e88ad0e1a39f2045c64f00a300e403f802f006e00ec01a8563070602d432180ad01161c34049829d04a20144193830306f20d4c079838b115a3dea028c02f006e00e44a8807f1f86014444b40ad807600cc0058635039e030c561834f10822f1c2f68cdc8117038c01a802f0ac60e0c01c803716ca15bc05a83f50e3a022c29c8643007e18d405b80ad060502de01c803b0c6a0d4c1a8834f0d320e2c05b85fc81c700bc05a8643006a158c1c18039007600cc007800b0c6a4aac180852d0bea17a42f98be5058221040c0838b01920c9c181837901e6214205ac00500a600d40178563070600e401d80330c6a4c7432183ef016a073c56180e3069e21045b8824e816b00bc32180350ac60e0c0a4803900fe00dc01d863503e602d4181835306a20d341a78691071615bc68982a302ee345c8b6870d013e014463f8d30816f15bc01780350222078480e40b5807e18d4056c3250cd900e603f802f006e00fc01d8033006a003c002800b0c6a02dc20a8189007202b405a838303a2073c2fd85f501260aec955810300b2190c08a4103805e01fc05b8039016a00dc00780330016062401a8383039e07440c380050c92087c02a830b034603c205ac00f0066002c0c48187007618e400286350ac615642af805500b2135494080870e2a1c4432287790d222d6405a8102815b00e40078033001602dc0c4802f006a00140e583830ac6156402a80590e2202b201cc00f0066002c05b8189007601fc0178037006a18e400280390c92191493f822f04de09ec062811703960e0c2ac855f0e2a263c26a80b51f85045e01d86350d2a002c20a83c91a260de40078033031218e42be873303be0e2c2fa809322da135468b89eb13c6274c4ef829b023a1c9428491da8073003c019800b016e062431a803b082a00bc01b803f006a00e41c181cb03a2073c2fd85f501260aec95581150c862c5446e81c513d6278c4e9829b0e4a3b2a08ac03b0c6a1a441288e1b071645b468b89d911d227a44f589d312c627944cb81e705ae097c18a4039801e00cc00580b70312061c03f802f007e18e42ac84d5007200dc0f993f9000a158c2af928100760f242ac863903e61b5c38887790582264408a83ad0f3e0a6c0a083d1190a469208ac03b079230f201cc00f0ab200cc0058189006e00e2081c38b1fe502de01f802f00fe00d405b803302d217bc1c1855f03e6061438a82a8816f00d40178111006e00ec019800f000a002c31a817f057e02dc15d8117022a17b434c86910c8a09cc32180590616040c0d18276822b00d4017811100660afc01b80b70576078403f83830ac6157c06d81150eb6091a08bc035005e044401982bf016e046c1c1875d022d046e00580b7006a00bc0888033057e00dc15d800f02fe00fc31c81f30c2a05242f685950e021c7408d93f90dad047601d89d9132e274c4bf82251279046e01982bf005e00dc15d86390e0200ec5e392ab0016032470d81e10d9a30f40f98b8702ed02de019800b001e05fc01d803f0c6a0dd405b80c3010e03fc99041178ac6157c06d8246816f0de40198035005e044415f807f0076001431a80b70bda0d641ae838303c2158c2af80db022a1d5c34a86451b3a016445682e2822b00142b1855f25021c3c217905d205a0bec81c40b786f200cc01a802f02220afc01d92ab0c6a02dc1aa825102061a42088c5e91ab5040e01786450c72001438081e10c86367402c88dd02b902de1bc800b001e00cc0bf803f007618d405b88ad282603c407fc0890ce102de0178033006a02dc2cc85970706158c2ac82bf048d02de01d86350d320de47a8803b005e00fc002838b0c8a190c02c8d9d11ba39fc73b8e7908921b72049c09f00760c0401986390125) (ReplayFast.packedGroup 6 0x28d4253890e809700cc0e38125024e0724126877900a200ec955806d00764aac017800b0c6a0e2c6698cb1094e128c4db899f134e2634208844d0dc6475a01fc03b024e4aac01981c9024a071c0178639007e1c04025824d00a2013c5328bd7071601b67a8802b22a1013e01d802f22da1ab41c5404b805e03b4002821f181100fe01d802f0c2e18e431a808d0eba2f5c34a824d06d609bc5e98039894219ba017c033006a003c017804b009e01b401c8137028a381a01cc06d0076012c01c802f006600d431c800f000a002c31a86cf0dfa01c401f873300de0e0c3ad816b0ac215940518353033a4a040bf84110f96320a037c615267a01ba01fc071009618e4036802f0d9e1bf401d86350d32299401f814d05ce05c201fc04b0c7201b401786cf0dfa00fc2b080a30b4e05b48b84071809618e4036802f0d9e1bf401c800f252a05340bc86150aca24140ba8a650fb60762037c033001e002c0ed85ed258901b6025802f0c7201b40e1803b00da00e4311802f05c2013c02592ab007e00cc01a8639001e002c0f98145024a0e0c2fe81490b2a386c0378375069a0ae4151817f14d201c403e83d309f21b5c4578bb302da329c7e189f3052601d2038c02f024a00cc03782e1009e07cc1ba82a3007600e4036862300964aac01a81450706052470d85fd0b2a18d434c81bb011501be01d803900da188c02592ab006a013c01781450706052470d8033024a17f42ca86350d320b8401f8639001e002c0f982bd0df201fc0bf80870112239436b8d0f00de059403d8070811700e401d863500da188c34c8f508113002c007802f024a00cc03f817f009618e403682e1057a1be401c804f0c6a00fc3e5941317aa19aa043c02f024a00cc025863900da0b8415e86f9007600d40278145070617f42ca808680ff012c31c806d005e0b8415e86f9007600d40278145070600cc09285fd0b2a04e418c8303064a01fc043c70d14cd01fe025863900da1be401d80390c464aac01a804f005e05141c181491c3600cc09285fd0b2a18d434c803f03e61b5c03780711a3a01ee0dd8bb319622632038c03b0c6a01b401c86230d32012c9558d23171649ac03e8f7080df18d401f884480db00bc170804f006600d4007800b06b20aec0a28125070617b40c48181027218ba027c04b005e18e4027806d12961be437e835900f501b6027804b005e2a740a8802f0ace159411f404f809600bc0198035001e013c2b0838300da06a2027c02f009e01bc923814f199d01be31c803f005e013c4a586d10582012c1bb804905ce01bc0b68a6522e1013e025800f005e00cc01a804f0aca0e0c036c1cb03e1013e017803500da0de41c08387009e333c1c1406d805e07cc53b8c770ca1014601d80330c6a072c0e48dba809700bc01f8033006a18e4007800b03e6156c1c185f50bd206240c0804902720c9c3178873009601c436b805114ee491c2978da50ca10146002804b00e2014401a802f0ab60e0c02b806d0a5e06ba038c04b006a00bc2ad83830bd217d40078033001606240c08327009206b45348523188e3252036c039007600d4017855b070617a42fa800f0066002c0c4884100a222b40368d2280a300d4017855b070600e42f485f5001e00cc00581890c6a060409c803f01e2021c07f404b806a00bc2ad83830bd217d40078033001606244208139007200ec0258ba71159012e01a802f0ab60e0c2f485f5001e00cc00581890092054401c8035005e156c1c180511a46148c02583a900db003c0198035005e156c1c185f5001617a40c4804903020c9c439803b0c6a17cc4208699007200fc31c86d7115e2e2c0b6807d1ef50146017800f006600d42ad83830bea002c2f48189009206b2025c00f006600d4017855b070617d400585e9031201240c0803b0c6a17cc4208699027218bc01c863903e614bc584924714fe22b41f78643009500e6017803b006600d4007800b0072156c1c185f50bd22b0c022c841031100e60178033006a003c01c85650706073c06e804d03e2052a01cc02f007e00ec0198035001e002c01c806d006e159c1c185d30122073c06e8189158630442f680450e821b3a022c03b00662b0c04380a10c721b6c38080e506aa02f433a82bb061a0cb408680510eca01fc0448045127e285c4f787210e9101b601c802f007600cc01a8639001e002c03686fd0df20b841ac82bb188a071c5ff87dd0bda05fc05e83830346051405c406d807600cc005807100da0734064406d80e20d541ae806c80e300e4017806f00da0b841fd815880db2994036406f8066003c00587790eb617b40c4406d807e00cc606806d007200bc31c806f13ee2934045920f0da228dc35d80708117293431c86d3020101be0198c0d007200ec955802f006a003c0058bcb0706073c0c48595112501b601d92ab1466293c50a89e900de298a01cc06d0072011a037c3bd0dc24552036c049005e00ec01980350016032406281cf182205d41c14047827200ec1a78cdf178d00e601c8139009200bc01f803b006600d431c8005001618d403781930dfa022c34c8a65069e20d418186d3064e0c94023817d039e02cc20a838324ea1584540816d00da3c5a023c03b00720124017800b008e030a045c03b00661de43608841158501be01c8049007600bc0198639038e2ffc3a087dd0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc0258c490a621a2c6b24101989214c496a4005800a378203cc00500f103fe002827081e3001463640ed800a2cba073c00515ed039600287b881c7001411340e1800a07fa021c005008503760028e4c81b700145a540c7800a484a062c0050cb502f600291f4817300141be40b7800a30ba05ac005150902ce00292268163001492240af800a32b2056c0051925029e00286c68147001455b409f800a49da049c00516f5004e002801280ff14a407c80448067421403a907d01263a742d283ef1a1e41ec26b809f20fe141484393b3188601fc2598445210221bc019409f80ea024c74e83ef20c20224048409380ea41f4049907f210e4ecc943808d87b62ad40464093a50e01d48308087012318fc841408d9c1248b2045cd0f1c1e21d2044c4f1018e168c1d885e92799021e1ed84f11ba2346c6b083b080ff1124621407d8d1a35ac655407b8a4e00f201dc03b079501d683080718c8241e2037c5270ee203e4564406d85164aea034c43b0761016600c8059028a368a028c005072a1abc3868ab70e7a19441bb82df16da1bec25c875c809f005c10e931d0d2e389433080b12255013694293a8809700142284049800a18ea023c4cd0b4633246b285ed00d10116002860e807f3574151938c807b1ac407c8ac9060d00ee13383c88073007c57d40378d662b3201ac00507323ab2019ccab0fca1c0c372402f800a3652007c60300a9002e29380f9099d0016005802f0066128400284a500aa003c31286028067012401d8635001600bc1f880350959002e017803d0d5200f433a802f0c2e120c01d8033000a002c31a81f30d2a1a4448286db00722a84137806d014249fc01b93f70c9612a457f8cbd007e01ac04b8169008a011c34e857910c2229c7bc88ce808f2dfc0178483007623f45178a5d19c22952022ca1f0af2230201fc02f0c6a4fdc5f94039807a00bc057803b0c6a00f4348869506ba00fc1b5802f0072193a01fc02f0c9e1284017803d01ce00ec31a86950d220d74002800b0c9a00dc1858ba91b8900f6017803b0066002c31a8049008a193c25484a1007a094406181cd053219ba01ec00b007600bc02480450c9e12a45e1806d009a00f400786250c2e257406288471d760e2c01f875719f62d4c456819b1cd90116024806d005e223c02284a900e1011601e89af001e00bc30b803b0066054c005804b116a03140ef875d126622b41c58a6f136d00fe007803b00162ff41c5403d808a00bc00582430076031401e803e808b090c007802f0c2e00ec20d8bc1009e011c75d804500de12a44568943021245bc17d805080df01b4007802f0c2e00ec0378071115a012c0ef4071805e12ac13d864b006e49fa037c02f0c9e12ac46e4045809a011c022404d805e00ec6c54047809e01b401d8243005e106c007861719623c94023838b0e661d5c3ae837706f20d6493f804d03c1011e658804f0076090c017841b000a002c31a84a7094610441da804680db003c0178625248e252c5f8404f805e1ab401f802f07e2192c01d931d0486106c00786250c2e001402a804f071632c47a587570eba33ec3868375130a3494935404f8076090c017841b1782003c30b8045115a250c028804f0fad014601d89f3014e22f2027c029008b00ec121802f0836003c792802d1ee1003e01786ad001e00fe31a802f095207cc327864b04f600dc111803581d62b7401784a50c6a0b52007c00f007600cc3ee802f007e0944022838b006a33bc1ef806c806b003c0228034809700bc002837706f22a6c93f4045805e185c3ae835f008900d601d800f00661f74128838b005e189401a8be70de601b2007c03f005e185c01d8033001e18d43488695120a0d7402281c7049a09bc0258135009b1bb45e1404b805e185c5a98bc2808b00fc019800f137e0afa01fc02f0076001431a803f008a050c02584a10946129402b804d0d221a541ae8a92809b00bc0258427005e012c252803f0076002c0618251115a01342518050809b00bc1c280448097011401780051b9600fc0228049001600ec31a8411005e012c57f804d009e094445680519a4601441c58d0c80a300fc0178617006600d4007800b0eae1d746ff82b9031204dc294859a809f00ec019800f000a002c31a86910d2a2acc1ae830306d606240bf92a72641012e01d802f176e12b2024c6ad005d011601f8045005e128c25584a70d52002c01d80c304a222b47a8800b007618d420883c904a200141da804702c6267a023c03b07922b547a58e7100a2359a022c03f005e011c31284a1009e00cc007800b009206243068044809307cc09c8a770c9d011e01f802f0c4a00ec019800f001618d42088045031201240a84045808a011c128802f009e00fc30b803b006a166c294937b0716012c4568f50809700bc254864b006e012a023c03f005e00ec0198bff0fba2f1c02380e106ea4c92022c04f007e00bc30b803b006600d4007800b0c6a1a4434a835d0eb614a403787dd094a10442cd804480df00ec31a86910d2a0d7401786170eb61bb494a8bde80a311241e88a08809f003c01f802f0c4a07c2025cc110c9d00fe0178625007e012c1c38150809700ec0938033039204940e3802f0c2e18e4126804b0e02106c3ae404b806607240e3824d0076049c955802f0ef201440258f551ea23d5c7a587470716) (q (ReplayFast.packedGroup 6 0x111464d91fd1a364aac25d937d202a0e9464840b1858202c40ba8177007606140bc403b807600f20c2c047056206140cd863d004a3af20cdc047009e0aa462b819984020a4c1014185808e06140cc80251d7506663a381e8830b011c027818522d618fc86541858e8e070a0bcd145229606b417d8aeb027105de01e80b102ea0ac403782c106ce0aac634817d02f200ec0bb417da2b61d1c8b0417986ce48d43f591fd004a05e43a386411d82013c868417987ee3aec9f3820c82ef45143a3914a829f00940278eb281630ac41609127225a1d1c0a7912902ea05dc058803d000a06e20bbd12d20ea0aac17e8c6882eb4dec14692aa829f449c89687470562011c83a82ab05fa00946348eaf26f62daa058c63d223d02063a38dfc80f70854040403b82ea0f6c675803b03ba01a2037cb9b007a119c6c291dd00f64c74318851f081d011e07d80470079012e1089008807b053c01e80b101f2149c025804f16f201bc99b8c65166e320470b800b268a1ae4104414f833e012a09cc7470d4102c62cc806718ce077a01ec03d01623d32095c20924921c4c15340b1809600f4027808780463ada025c04b0162021c025803d1e7e05f409c40d180463a92043c04b0162021c025803d00b616940118ecc810f012c04380b188ca05da043c0871ab2012a043c6db009604ac1ed8179010e319406880b119d6066c00085130a3e131c25e86a915320e0c2e683b082570664025407b88ae362a025c04b08ca01ea093c63d22b9012e0a7804b025600f479f81270d62195c1b8412b830a012e0a7804b005204ac0379002825700a4001803d03524022025c14f037a00a4037804b025501be00180010a4e01bc99b8c65258218c423181df0b3207e464041bd805200f4108414f837a053c03d41bf8cae01220a7c14f0097195c02541bd80f606f48658f3b21a206fc07c8192837f00a48018043006e42fc83090cf03fe35ca0dec1bd0c8245120dec185037a03e432081be837b0614320807b008636cc88f93c90fa648240de8286827b0a4c7de407b807a04f4877803d1e7e00a4804807b260104f601e813d04231904097d03d00f604ba09ec03d005204f2106cbf52639080e14b90cc84033e8414a8fc283ff111496041fd8a4e2daa0bec08702f9067e0278d6c810f1ac404340b1947602c41ed86830791021e04383d9033d052635880b8825704ac32081488257403431e9006824f049c095417782ee33aa068ca3b01a233ac35481dc833f369c0cf41f98aca385a0f6c585183a0bf440b9209110a2d720cec7eb0faa0bec1148287045a07b201ec03d033a013c7a381f780463ac20cec03d033a013c01c81f399b23d220cec03d03e6013c6b692c1088a1ef41fb819d03ee3d5c7968f5505f616143b7934f00ea090c4328f5083ef008c75f8da91d823a7433f85850ede3aec7b4807483e700f40278d6d00f607cc01193da83e7013c757419da58201ec5bc80f90a4e06720f4c63d22e5048e2228c1c809f048c1cb8017009e004a0f3c4e9099505de1e2817683cb0d3c18141e3885a37da0ebc42d03ad07861c0854c83bf1cdc96041dd89d22c120edc6571afd07662f487e883a316646d641c5885610f2078c39b01e106be24f8b188357185468f419f81f606aa066c2fd0b0a067c80190cb019a433a0cfcb4905fa16145818445263a00940ad40478d62060c5658513008d05de02d8176807b00f42d283db18ca35b20cdcd5900b62ccc51d80870d6236340d5403d87ee06bc29380f925564cdc0cd8cf5035e149c01e819f029f053c860419f835e149c955844516d600f41fb819f0066071417e8c1d102e008c9048e9f24163af20cfc52701f22de4955845d1bc600f42c7819e83972d2480141af835e33d20e2d14b0387190486841af835e00a45a241c18fe243020dfc029202906f61498fb88377008c75141a98a4e06a495541b9804a3aba0d7d01500523d220d6c0251d6506ae5ab858f160d06a699b819a834f008c74f41a1a7763d5a0cec19d08ba163c6f1819f9672002a0cec527266e4b0467580f9033729ac5ed847c8333021c02d81790d4a28ea0cbc44d0cfd064e0149002830703ec0c141858c823d220c1c58f23a105f66758d1b09e2147c619847c82f333ac0bbcd1b0a3e4bac910847d093a37ec51d417588be34aa0b9d27d2722025a07fcaff01fd05c62c082f9189e323467c8e5a82df08c4162416d81fe4eb20b5c0630229011e28f804682d3024c072c0e50b92039a07fc1c701fd059600e8afa82bb1114416841723de055a0acc445082e055e3fc8cb30efd053e31f8182822b0e5408a414b88924e5a0a4c63f2081050643a8ab91a1d04fe1578ad0827b19047b541398c7e3dd2097c63f239d023e056808f01c904ae9ec8f3c8253000457d41278c8218fc7b7412580322c2a08ec23105260b1208dc42d10e9045e00e8760822b006400941118c864cd43394109878248b2048c45d0de5012e358804a80eb2064200404787060f7c01d4033a0fa00cc03a804720c2024484386af021241ec2bf8395018a41d484084491a82100483b84d7102e0bec693410980a2420c1ed857f156a49bc7c9404780ea4184019907f008e0242081c52525cd01661f7805880a316941ed8050808f1acc05884f101123c2c1f683e90cbe011c6b485c101dd040638686af0202) (ReplayFast.packedGroup 6 0x3440dd810321a1064e17d81928377439470590ec832706f4340808281a301040e780d103760104862819303de4c720c9c1931e7507be5bc84c8837743040f78041218a35b40dd80a900ce0e64009802116f2195c2c341ef808207a486240d1a1ee3cfc04280d0837706ec79e41e986f633aa0e7c1cf218e077c233931d03be119c03181e921ca437c0c881ed813e4b4c01041e983be07a405490c283d3077c031809f072200820efc041218907462b58c1f245635320e7d0c700822bb4862412b82562ffa0dfc39b01f2077a0a5c12f0295067e30a85f10bf207c20b4c61d0c2a166a0a5cc7910f2075c107847e811f160c17e8b428083010404780f91ba5023e02081ed03224322020d0cb008242fa03fc39b03be023c0e840458d6213ac5b74041839e374c0b48ce703da06fc02083f700661124022863d219a01fc867404580ea4342020c16919ce07b40df814b21820e6c02090cf0d6614a464487d10ac201145d0404180c6071c05e80a108920fdc1dd86db00824dec868819f0e8e06f420c856b01ce2aa46768ca480eb1d1c2c2807483bf019400940e58736039426941bfa18e07b40b4839b0c7a06fc86641dd846a13520e8c065073616640e38aa901ca0f72047c39b0b32023c96141bf8d6206fa047c08f034a074412985171aed05a686581691ba5067e79d80bd1dd505a68648169217d04fe09f816082d343040a5816921863e8426d80d921a105a685f819f218e052c86181dd02d243420cfc1ed218e4304673819f03bb18f40f4419f805e0e641dd81cf219e0774415886b21a2067c17d82af1686077c2b5861301cd07b60a590c283d300d4866413985f604e20efc1c7240a30320eecfa1219e136c25a414b8296432a0ecc4a512121f720dcc2432351066e2948b508297052c860407585fe01d20a5d0bf1ba606e40a5819b03b200cc6738fa101f2045459690cd17f21fac8fe81eb21a107660a58ce7000a073e0158f3a837b0bec3a38074829743240a590be83530504019414b99ce06e46e9819b035200641ca8173015a00cc0a582f90b02205c3d78eeb243a3e820dcc19b218d06a62248f3b048a4ee48684173872a0064056843f00ba037c4658172833f1414373419b885a21d46734185a1ae30b20b4d061219205a4867417f8006002470a417985fe21b20b4c5050e8e3702097c42d09e22cb40e28dfb18f104ae94687dc824f195c0328d771b721042071cddf07fd00de0718ceb1a36111428180370176310405d8ceb0a06346c2228afb003a009481181291ab20f6c1fb839726a2008c61f80331eae15ac0e381691b2d040e70580ba81eb08c46c0403781c602ec1fb80371c163b02071c641223e0fdc01b8eb3035a452c80a82fb00463d245bc80bb07ee00dc7dc8293050e1fac3f68831181648b40198503042503262cd85c302fd02ee00590c9019202ec0058eff046245a47df82fb0526360205dc165017503260059124812302443bf40c585263efa05dc00b0c82450a042c5a5009e070402785a5006e4efc8a040378b4a021401b8397001602a407180bb0c82031420c8b6b009e140c24090d0818b013c77540bb8016013c9e84037806e013c0194085810a3ee488f800b22860e5c6cf914b05f602ec8a280c5228e48446e340bb85f6002c06c84d724221abc69388170fa610048d484450cfa4aac2818c16810b00dc83c911f010a45240059143072e3ee41498d9f22960bec55f8287202a1f9c05b91ef18363be2042c04f2185016e031800b0fba4aac06181cf275900de2d280368097136c023c2fd10d900de0238037009e431a023c641228200de2d28036807b01742df85c325ed00ee3ba935c806f013c01b92ef00164f4201bd2ef2286002e0238527007a477401b8103001641f201bc04b006d002e025804701f20e5c0a9803b00b6007c00580850025016e025810300b6049c8a0403b8076012c02d8103017618f432091048177040c023810d025e43ba042c047007a02ec960400b808e03e429383970266189c6f29297001500de01e804701f200dc2938397038e018c05687d1181a0b8415e837906aa0d3406480c1010a117c07a4041838e018c05687d1181a050c02082bd06aa0302081c3f70206012c02d803d008e03e401b8527079a18f48b9913922e245ac5bc92c1088a084c9a790828207011c2938ceb009600f402380f9006e149c1e6914b228a45248978b7925821114109934f20f1016e02380f90a4e00f4358830709a2076495a81c703dd012e0fe8047807a011c29286b326722b141e683cb25aa012c081812a809700f4023852523ba05e402d804b007a011c29291dd16d605e49b5412b8c9204aa0bcc03d008e14941e583cd158a4ce435992d502061c4c3249379007a011c29293390d662b14059844523ba00cc0bc902303da404a0bcc0470a4a2dac0bc80251d6105e601e80470a4a477456280b300662dac3599339088a07b49b34177870e093a0bac58505fe4872066c641219902c601290228103190477c4047808e404c01d8047225e0094758804f2741011e01e8047079a147c239806f8ff224143f24047810201bc023803b22e218f48a4406fa10a40848ba803b00de009475f406f80de457c02780cc810302c480e81750102011c01d8b4681034044037901920461d1c7fc82f9055602049a78585110e))) (q (ReplayFast.packedGroup 6 0x3b5416a8f490c7a3d4c35880b91e320aac7a8818d005a1d1c0fc8f250ad603e426a8d9126f62e4216ac12300163d2c08d82d2825b048c0338599025a210c7a4412d81f6048c31e812d1ea5058e09186570c7e03c47a9412382463d4c0ed81631e9208f418d8f471daa058c7a481231ea63d5c78c82971e8a0bec07a831882c74f6c091c16302463cb407d800b1e960b547a441639e8e002c7ab82c71ce219040d383171e89048e7a38f4d00160b5c7aa8f5702c6048c78c41639e9a3d440b1934e82473d5c00582c71ce23d1417e8317034e2a2c09187e6862f4bb4090828b045a2b8216bc00b1e960c5c07c82d68637002c930431780163d2c16983171e920bdc18b8f490092048410e865d17f64f6a18bc3170633081c0d3431780321cd43af425984b23d6a18ac2f926b505ee20684c102f508165b0859f0bda4c7a098c131026e081492843138c7a454a188d1250322447a163c027058d0c3e5ff8f6519850c3641c8f4a843310b410c4309a2c606448a240218042432a183c4fd0601043e4f088f9021e253a180c5392422224c51c404581f2011203ecd0f07de32ac2af807c85ef19040d3423587ae08d20bdc4fb02f6321c20640cf833a15fc06742f39d1a02b474e42c780463d2a0e5d01705e6072c80b82c72032013c7468023270a3c92163c1cb202a405c81182650016406c17b84191dbe006c1638d6c85ef0a947c042f38b4a35b4005901b1a36119c80c8e0b20450ba641c8e70859f00ac16742e388264b7420842dd870e09bc10142db81a203e493d42d9804e3a0a16bc02d1e490b5606882d3804e39c2168c641227d0b3e0149016846f18fc8a9423590f210141b6418b81be005402e858505fe062a034cdcd07b613d403441db8c7e069a0c5c4090316057c5a687af045a205c11a405f8ae600f402f859a8223170436886d70e2e0442093c065024e16340ed421989d20ec2105cc890a52066c6f98de5038e4ad203dc017043201ea0c2c2fd0b0620bc0c240cb86aa300a02fc05f01be11d4065407b846e082c03d429981f20a6210cc21923d1016610e92ed07de4b3c02c421b811646d2102c21b04090b3617e805085970bf412b42c9873603e406e42c78152036a15fc05d1b790ae62c0816083db039c30e8212825719640958305023e36842df8ad703d903fe03180fe84bf007c12f412385fe47bc40a8883024501ee185823700f509ee26d8b8284a7018c06081c719a104b6033825280f3031c03c812d23b9076613d8478825711b408f830503b204aa021c0f700850ade000800b08e62b3c1e680ff04ee46ba129c65704a505261cd8148856b195c21683ae8553007c39a429d8a620a7427f42a788320a9626d82a19c1a044a07fc1c7072e2b3c23980fe853314a414c429b96f20a6a14ec3e304250a6e57e84c908621bca14cc6b1032a1352037c65700ce01bc20a4295825612943ee406f8b2e01ba085c28b050e486c3f5856b0f3a042c0c5818703020c8c0e6830285031064140404987360122148c44b089a472a147c70103121c449a3428d8ea6102a140c2ff0b0a2e7a10bc70f0da903ce02782c925a61ff410b845701e500be017808484ff16040d88e5880b30164133427da6fa322c272427b8ff217dc9b8427980c6051a138c81704d70bf46934267843a0fbc19f40cfa3fa20c41ff80cf2579016610e805881cb03dc07241958d5e06520ecc62503b100de0fa803680ff03dc03f403d802a00f2132c3f70109071627681c48153002c05441c983920c2a0d3cf3b0056431401090cb08ca02140d34261874a4af2045c57f0115097e2bf8e111af10126359804883cf04bc21686a5167229840eb414b801604bc32b814b085a000493e8df7041e079a048cc3516f202420fec3ed03f909660138e7283f70bec0fd42578b0a4872129c59903b908562c182fd042907ee3ea87eb050e07ec11441dd8d620774701413f85fa160c614813f0511091e284929c8483161410041238b0a048a11fc003077108d690a83fe81c7000c143921b0fd6135c8fe80e2836f03dc0194109a3fa20c408484008247048c0db422f85f6306a113c419090108963208040820733b408142238b7e025a110c29301e908560ff8e4b243908462248074841b4424104d1fd1062402c9cb420381be0054668405381be005402942018462373a0ffc29309c907f627983b083df0624317818083db167c032861708d64a3a0e7c6130c3a14cc0f840218cea00820dec859180101e623385a500f22bca0cdc0f9033503f626e8d0a80a3161402840d180321cd2010c0410042027e00590c480a3309c93c921c804343040ef8021010a027c02890d10b4a432406880a9005e3e8426d80471dda041476940d19f4e3cf408290d480a3077c0288020813f03448304051a6ea0212010c1cf2182077c05d90d1004201440de90c6804301440ef806508ce00840f690f08043077c233805121a203440f7858325a60bf423380650042027c07e80a918923e9c77890f503f3487491f8c1e83df119c032906703db02a40f6405183be02ec06890d103be2bb48348fa100660bf48568ceb26a2140c882862b00a2441a082c583074e09143ea87d301a620c490484b7020a13920e7ce9f00463cea081c5eb0b3503460ef80d10206430405d90d1037b42fc06c81bb9f42136c861410383be) (q (ReplayFast.packedGroup 6 0x15cc1558055a76627f46d98315274100fe4fe895302aa248a014d3b312a5003e014810300220e5c00686330732003c07580e901be06bc23c8ad91a8a17ac2fb803f06ee051a01fc39b002218dc1cb800d03de04dc38083c3029a224c087400f801e00a40818675073618dc1cb800d00d600c401f80a10182330c0e680550576080c1cd83970a72224c46489e104ba03541a087df0f1901561cd83950c6e076c10b8223025a0b4c72393a6807f00a4081839b002200341cc8015007e0dd41bb8379054601541a9828c80ab0e5c1cc8ad9073600441ca8637001a18cc349849d08f2184c7008d450bd613e40f781370e020aca01fc39707322b640148103001a005401f805f0136025c0d280551bf24dc202ac05705d6015204dc6330932110433383890d25017e1cb839900220034319809909322b1c23c8e01028d00fe1cb839915b200a4081800d0c66005411c809b012a10e40d185f71b360c2a007c029020600441cb800d0c660e6400a803f017e017c0c481871c02068c0838ad908f24c0c24c805700aa003c04c82eb04ea0722083c011007e003402f8187034a068c08186330052062470080bf116e0e6c1ca801500d602842308cc3039a0e0c72389a52422041c04c812d061609d4129412d83b6085c11182be820f19d431b85791362198c3538d930615017e081839b0732017c2f5839b072e0e6454140bf80220e5c006839901d6037c0d784790bd6062201fc02902060e6c1ca83970c660e6401f80eb01be11e40238ad90c2635142f584f9135226b44d284b1025900fe0148015020602fc1cb800d0c660e640608ad9007e06940838099026a1a4c1a98df900ae015417583be826b1e049b84107872e0e6400680c10932076201fc011001a00fc0c040bf801a06bc1a88167012a0c94181403f872e003404b80c1158d00a600a8029072e00341cc835b035e02fc2fc836b0ba211e2014c103072e0e6401f80eb01d2037c0148478807f040c008800d020e00fc23a85eb156607940c4403f82061a241cd8011072a0e5c3198399002a04d456c9303156611e402b8055001e187c24c82eb04c604dc27c930f0cd600fc3a14135820e040c1cd83990496017c0088278820f040c344800d0c6600540838441012e1eac3354107820600541cc800d072e0e6c0f08029020e092c344863309de16746cc8e47026a02543d5866c826b0e6c31b83990cd208e46c993b304bd041e55984790c3e12644f640298d120044319847517ca011c119802902ed040e1cd8011072a18dc1cb800d07320054128825519da037c16b8135017e040c6cc81e10932093c23b925303ae041c30a85f1026e1c0427c82b385660afa081c3970732094412a82d7017e00440068103182a11dc2f580730311040e1cb839904a209541cd82d7017e04d4008800d04720d3c081818885af0e5c1cc825501be33b40068015018217e423b86250932126c6cc8cc3001d09460108251001a005406f91f901860d6c12781e10fba0b7216ac47b22a10a46148914d089a4542148c44f0896456a128c64104a20e5c1cc8255008e0e548a08d670522268209ec13d22650b4e1cd8395072e0c1a15fc39b072a18dc1cb86d50601097e1cd8395242213f451e4177826e0f0a09ac37702ed014e06f801100a6217c15f930d026a097c0eb82bc857f00340ea8791018502761cd83950c6e003427e938f09f217142e3809d266a1b4a12fc01102860b7c09a42478c6e1b5419786d084470e6c31b8397042e091c37e8b6d0a6a28746b8421785da0bbc029420396220aec06f8011001a0054111825f240e1184262801501be0aec11180110c6e0034319830b0606061c10182a3034a09d41c48e470cda085c3a14223801a0afc0d28222857f0e6c31b83990b3628842f487008567003c3248cd0851f0e6c0088397001a0e6414780df05650a3e0658ab303c9032e128801501960934074826f19a1032e1cd80110c6e0e5c00683550ea60d6c14780ca85670acc03982bf039a030c08192c8857f0b741274073869e01cc18142b3873600440068399002a0924125805f0616097e0d182b3057d091e17082df00a5076e17382e500a5075e006835506ae0302096c02b229d03ce014804680db119404240479eae03cc7a480471e9a01b417b40f39eae011c7a6812d1e9e091c12f81a7008e3d3401b8f46808f075c79680f31e923d5c0968f4f1bde10b476a8f1903b6069c64f8f4709ae011a0edc0f31e9237bc76a8f19025a3d3c7ab81d71e5a160c1008f4483af075c07982471e91075e03381db1ea603cc7a485a51ce229d40eb41db81e6076c7a440f385a6019c07942d39e5a3d1c32081a710123b547ab812d1e9e012c78c4247a4c20b4c7ab82471e8d0b4e2d29262848f04b47a780191a1e022c26b8f4d008630947968f19008e3b520edc2b503b5075e0128f2480db04b47a7857f00da3b546138817105e353478c406d9e8e3c640968f4f0afe353441987ed264e01b47a240f381e6195c1cc863d01463d4a079c65703ae3d2c0968f4f1e8e3d5478c84db0c82069c0798805106231cc25b40f388ca3d440968f4f10de03cc76a8f570096091c796829b1e49075e169812d1e9e06441cc8641034e005c009416383d210b463c81d7093a0b8a096c163034e048c16b8f551eae002c7a5839b1e8e04b479682fd1012) (ReplayFast.packedGroup 6 0x3abc03ed3850029017e31e863f223e42fc09482b480af054c14980571fd22d3c07a8efb015e0b4202bcb4f052603d46c08efb004a03cc1168eb5001a1db40c8843f227d014631f8004808718f4002c043219a014402f915304ca3af41cb8069000a45ac1b480570d69017e89c8043219a44a48b98317242d0146002916b009a11948a98051228e01a48b281910086433402f8ebd002e031c007405f800a45ac026846500bd01a603e90830016454c028914700864334894917300d2407c07c802b004e011c75e82c9002e048478180c7045a0a04026407d80fa01a480f407d8736010c86680871d7a005c05980b725da0874090924905ea4c6a028c04300a2433202bc397000a45ac05c93c70029010e15680431d7a015c023805f000a36bc8b54057812a010e021804d00fa015c156407d800a45ac021804d08ca454c3209147024a003a021c2ad00864594002916b00e71954024807c808719048a3808b22e5001604d9153000a01340398ebd00864334011804708ce346c15640058086433404d9153011e00148b2864126a2451a039c0730132451a04dc043219a19048a380271d7a02660029165011e050403cc07910e9025e0f591ff0f6d001600591530086433432091470056009c0238ebd000a45ca047c08f203e010c8668641228e00b401291530b4a3af2034c00b00d1023e841913922e603dc021912905f6023c0238073228e433489480931e06066407a408fa2e644a417d8043219a4f243e9920915163f0a039c04301990146028807280f310b40264051804e081c75e4043a2e6025c023804322ca002c8a98051242e00168948057009a002c8a98005210607ac17f8585102e1ebc7e1921d03163c0a028c04322ca002c8a98097008e451c028804d00f206fc900407980864594005807922a5014602191650016454c0288079802e485a028c04322ca025c02391731f8644a40059153004e3af4059908305fe062c0288f028087025c0239173095e010c0268fc300f2451c9088191054e350478184490036036c8a94079a252010c0269173019e44e2021c097008e010c80f802d270a454a021cfc300f2025c023839922e612bc8948043228e48440c880dd018e3c0c00b808f02f2420a047cebd053a017a021d129003e010c89c908305f639642c193830f62487426b887f1e0501e604b804722e645c404c809b003e01e402191532272023c841409ba28e064406380171d7a195c6c2805e813345c48b99129203e142409c9138812f008c75e802b009e454a04ac0231d79021e005805e80e700e48a94069805a454a02fc02722a5015e00591530056009c01680471d7a407c00c81be80ab079c32b842d023604bc0058053008e058c0a5800100122d5493e81e302f6083c23f819f004609a475a40538cae10b40e283eb05860e0c1f68218809b013401e90c6809b014c8a0804d1a0d014e9df803d807a014c8a0803f22b24f740c8801b1d6e37b48a680db002900fe01e800b229a4f746f6403da24600f4027812125da4534116832b051644cc6c082c505e200b483e9019264a003a01ed1231bda45347de803f007a4502026c055008e013475b80252032009c034914c80ab0134043403f803e00fa029c01d007f2bec01f804da2460f4c0268207218d013677e9133027a03d417d9160807f37b48a6403d8016456426d8191072e0e7489980850c823adc863863d22ba005406e91611dfa012c17d907d00c6042c009804d056e457c0be80252032071c5bc81f10a06305c2b58c4504f201cc1bc830e8053087492a40158046011a006c00d0179004600a800d0025003e0158046801b4f741cd80110c6e18cc081800f007a00fc05080530d321a445598273049a08cc1bb835b069e1c040d580290a5e0a8c1cd8011001a0e6402a80c90ae501561cc839b00220e54006818927664ea412f4029801e18dc029803d073600fc050863302061a64348827304661c04008824d06b606ac1a78377072e0e641e180cb268e00cc0da802880a7040c319800f1876040c01e87510ea600fc050800d002a0934137826d012e03a402b8095013215942508af0807f003c006804701be47e4061803f0fba0e64019839b072a18cc1558ad700a900fe081800f23f2092c00680df018600f41cd8637072e088c15d8b11051e248201ec00f020619d41cd8395072e01ac018803f0142037c8fc803d078614e4160889314562784464848b01ae1e3492f805314a61a1c5038a4a80a70d1491c82b1038100f6081800f007e47e41258249001a037c061839b072a18cc1cc80150fba014c0ea814502860c2c465805f0d221ea4251809d048e0e0c908803d276628f202fc03f001e003406f8779018500fe02f803f001e040c1cd8011072e0034319801501360de41c380e9043e1aac3f182bd00ae1a542b183f103c209b45a08095026e0694703409b807e003c081863301361a541ae824c81371a940814097802a0d7412680e90b11017e01f839b008e003c1cb853911261ccc515894f015602944d488c906ba03a4126403f801e040c31986990d222acc1398233049a0d3c1bb839b008e069c1cb8399054600fc29c8893145627844fc89c7050604f42259130807f0d6c1a7839b00220e5c00683991a7e04dc0a285330bd2184c0c4803325464ecc01f400f801e0e64019839b072a)))) (q (q (ReplayFast.packedGroup 6 0x2474f80cf1d5d000e013800300da2bec7dd808f000a01640368009007612bc014813b09ba03f43cc8829257a041a047c029004a014c001806d15f600a46ba8029000601b457d810d23d6099c0168eb480b3014c036803b095e00a408690d1011e3b049768267053e0162047c029021a02c2029c053225a00ec047805300da12bc0bf804d004e022c757408f800601b457d803b095e00a48ab817f009a022c9384053807612bc036817f009a000c57d800900a6455c2bf82fb013a038a036c029005a00ec0c88029227e01b404281ac80db00ec0c8806d2292023c861863f006a0012047c03b032244fc0a7802880db00ec0c8914b095e01b418480090052142409c831080db00a401d819100a644fc03681ac801300ec05e8029021a000c57d809900062bec01d800900a6086c8d5403b8052023c01d802d001644c400590c501f6002c83d912105f200a40019255004a087475a40698d6201a201dc6410075023e89a8053011e02a48a7408f81a2453a01dc03b0186002c89f8053805a00a201dd143005235640474029819a00ec02980f922864f4402980f90076033405f9143015200a2066c05301f205fc066803b00a603e4864805301f200ec6ac8029a29e4a249a9803b00a603e489a80f720fe0be40018028819b356401d805301ee03e40fa8033229e46e489a8293251200ac0239353012305bc0b98efe8077000c06a8afb0322447c0c880912186014c07c80bf1f7203dc83c80d5007603a423280cc81d300ec0668191228a06449c28047020a452a048c05301f202fc0c88fb901ee41e406a8293223e0be40b782c5050e3be411687e70fda47bc11580911816359c1c8804c81ab03a406a80eb0322014c07c911f0206041e0bf804c8207064488f814101e7009c75740e9a72a03560c8805301ee03e406a81f501d241e40bf81b700a503a606a80eb01d2013410680eb01d20134081805281d303cc029819101d60354074912f1f720a4c0138dd9058a10d464c8eb281e703540c880f3225e3ee408e8ef881e703a402940d581d6064406a80f3034e010454f90c281e703ac0c8805301ee03e4079817f20f103ce0c8805301f203cc0bf8fb881e703cc0c8805301f2041c0bf914a820f00ec44480031cb21ec417c8583270642b4396872b02be05840158949031e1efc557873881e7014c07c817f017d035607580d501d603cc026805301ee41dc081c0f9017e009c0a08eb081e703ac026805301ee06440799079019e2df2079c00301e3082472c40d5809a06445c48fa1034e430c2c090d101aa0634673818b1dd503ae0759121226206447f482f90006453489f8fbb0b02331c0718293218903ae0c8805301f205fc89f40e981f205fa06fc6af030900ee001803a80a7037c075823d00a600f4809901120463b7c0ce80cf0f6203a40ba91b881d703ac077c1cb202503ae801809b0186014c80c901b0116408a029c0df0013000c004817f00a61f2206fd01501be0644074cff901f6406a06fc0df202a06440e59037001640ca06fc0030136405480986411ba6087480880d785f2495206ac2ff02be1eb43d7882d102e08fa068cd5922850336605804c819745a426d914a819316140fc40a7803a44fc898876b003a44fc4049327009a44847dd828b09b62ba48ab401da2ae0324065914f154601342bf80a7022e135c00e8395096e033483d80ad1cc5032611e80c92189029e6f78f4b047a43140688291046e195411e90c5087e045c1ca80a722ae19c4898809d045a2b8489040d19bde013408b84d71a82455a066c8330fda3eec11e90c522ae07fc89840cb87a63ad2064c2d10187022402840c180a2431204fc09f219102fe89a80bd832244ba02dc00b072e016c13b83c9255612a40b640b5862644fa055c2d91f750286103820a812b002c89882071719022605080bf025e025435884f1001602ac04483c709a603e494140ab814202fc04a800b01f6034458680990a2e10dc53940a189e2343c05f8417025e028435884f1001602ac15480fb007a02f492540ab817e105c09780a10d6213c4055801d016a00cc02680bd8b0a02f2055c00b0156030404d9120818302ac05f812f012a1ac400580f90a46145c5868c391212168414a883904b102ae05f812f012a1ac400580ab01f2148c28b8b0d187224242d082951072048a055c0a105f6026c00590c5001602ac74382211cd502ae055829301ea009477040bf812a13c41d88db1193e1ac41f4811101dd02666b19130812b1ac427884cd1a8e026404a40bd84e24df204ac28501f613c408b80bd0066002c3588d47082e13342b580f9014201349be88170f5e09ac0608094817b13c43588d47009a02f414586d70cd2327205ec4f10d62351c20b84cd0ad60ffc8fe828501f603e4050800b017a02fc060c2db1ac502fe13e819d20e902f6898827d20f502de0138ebb1cd207e475f40ab804a3e1a050cb2d0016455c05080f9022a02960138ec08143002c8ab802d204502767dd82932261026e0168d048133101c07840959df644c48ab82cb1f75023e016914e810f001431f81de80bf021c02f804d217e00dc88e405f811e447c04a805f000902560948234811f32e4043c087011e00e488f408f809e3abc0129011002a01347da804f16f2023c28192ab0426111498c9074811f089c8964087809e) (q (ReplayFast.packedGroup 6 0x29c8a74041808244c2021cb0b058d010689083f7007a07d41868065218a20240708eb5004a44fc05a9017006a002c8aa8fbb1df6453c1cc809302560bec025915120f6071c06d81d101cd00fe63c884301d22a5201ec079227e44c400591210c82431400b821d24aa0bec00c40379d6200fc1038037009a3ac401e91312276003477b800b0a0a44bc1138018807f3ac401b804d007a070406581a8807b002c89a4037806e4e8405280171d6100de75880b1225d007606780588027002c09582688017010400580370086455489080eb22ae0bec00e913f00260e6c31e80050d62011405c91510092023c291803f008e065c33f803d088a195c6dc840c807f00dc075801300820074005913f0c7a00143588049011e148c1cd80b922a23eec022804322aa44848ab82fb0592049c77d80e5007e032483d4049806e002c020839b003a44fc31e80050d6202e48a880eb0026011402191552242455c17d856b183e020c44382d523fa011c16480611df6309c01f4043806e0074005913f01d6004c0cd852901da18f40804041806e0074005913f006e002c3b540378092007401b8041223e02740a480270209010631e80050292010a01bc037003a0e6c02090c30c7a01a405c4049803a012489791370c7a05240024049a23a00dc33a804100b2009c7588017024208b40158047014a02cc01e809720ed00de00e87f10c7e00143588641073602e406b401d8186002c00e8037040e431201bc01d040e0074044803100e6010200ec00b00aa0124075804d218a00dc8908fbb003a3ad400f819d1df61ec40ba82c7016641ea024c04d006e0124673823d01e6007c009810d00160e6c0ce82fb0f6200ac01380ab008e39a412b82f280930254860404381ae010c893822501e6005c090822d01f601341cd8017002600ac02380af015a3bd483a84192516204c3c280771f69010e1cd801301ae03dc020802700ea00ac02380af00b20294032807f05f6005c74e8e830cae012405b856b01a2010a07ec01701f702940074075804e004c07b8041073600ac02380f9004e03dc02080d7073a004c03a8299020901d6026839b01ee0104009802b008e02bc01380d7021a03f4026844901f603dc02080130056011c01380d7073a005c0828045042601d207dc39b01ee0104009802b008e02bc01380d7073a013429480f90892041c00b8e6908324a2c40d81050eea01d407d81b900b101d675f8e9d00ea0162083c0130736011c057810d01fb040c73482f3083238a494540f99d76005c09092ed015a08b414582c5210103de32080d7813a010406b802701863aca06bc00f013a010407e809d0082030c006809d00823be47dc8293014303d404fc2fb00b10276009839b013a005c09092ed045a0a2c00780ad040e41e4162911e813b03cc90f800f00b2007c009839b037e02b4050804d004e3a7475f82111d75021e0d383050081004e06b802d002501862c9812680a3005c052401380a2035c005801300c200940018eb48027002c77d800b2242014406b839b095e03dc012806500b23ad400982fb002e027c04e80f480a3035c00580f9020e013402890c5010e042c83d80f7004a200c059410b804a002c75a80171df6396402c87b102ea3eea043c0f900160144862800b073602bc07b405181f2014400581f5010e0224168405182920142083c0f900164482039c0050c7a18fc74f807321850416002863d1d66040e18b805881f300b406bc1032022072c04d80f9002e087406b8ff88207040c0e5863d0c8201040a4900c8207400c06190148203065400240fb83061ac40228bff198a03ec55240fd8c82030c88f40fb8a46165404740f98016026c07b8017016503de167804681d7002c89840e9885a07f205ec56b017a104a071d3e30e55037e897907901be4522070c395003e004a008c027015e39a2001c00300210376001813081b7000c0e7402f800600ba06ac003027d034600181dc819b000c0a340cb800605aa063c003022902fe0018c36817b000c55440b180060382057c00301b902a600180da814b000c063400d8006003204cc003015d023e00184d48117000c099406d800604da009c003002501760118eb880b3023c01bc0190112001431f805d21a10066047801921a200dc01c9156806f0064868808f040e029200cc08f0032013401b91570056011c0458f071f8e0164896823100d9016602c8037806e006604780990006024c1cc80270032004a04cc09300ca003a049d15703d2023e014914a806f00dc026406b80c60c3a01dc397100d00a632090d100523b0489e821d002e4bb4090912d27ba4954178828b045a0b14843823b009e455c0158047005a4c9481140298c8243440139157005200ec783402980620684047804d083201ac1ce802722ae002c8b480310c7a0014012902316f200a4080908700b6084c2228fc70a060ff40658d18811f00c40139157270a0682045c003012501b600183f702d621d484393b3082e1e2c03b401980323b0202ec20700b900a60148f07083209ec7e34029800600a48ab839725de068406e81c280bb3b04005802722ad01660529156806f00dc89e4029805600a4029c05d008d00ee001801b009e036c0d040298006009c0088ec080130504026400380da00ec257810700b201b401d808b00060164029806d0076) (ReplayFast.packedGroup 5 0x3afc009817901f23a745a181c7017900e60548046806b0a6c74e402f80160034861802f009a434401090c91f4206ec1528d41003a0562017c035005e430a01ad0c3006a4184005800d219216047d08021263209ec0ae8d4c806b013432b81a71b0a00640ef8087023e1a9400585bf040900be31e80050cae069c6c2803503be11b4037401d8faa47f4418826102250056916857f179d0036006801901e6000c85f8015009a00e400e93dd1dea3ed420c84db054200a200ac00d01fa0062006c00d1dea00bc7578015007e02a40068ef4807f00fc00190be807f006c00b80391d5e3bd402f80408073002c892401da23e007400c8003217e081c079401d800600e485f40038c7e00140018641223e010c02c8045003a011c0318049007e0132024c0cb1d5e382c020c027003100760018641223e01640228041009a15fc046801c808307a400ec02b0031000e020804d00060114320801d225e382c02c401d800601040268045003a01640d881fa8083000c02081e90fe1010604f8043000618fc0028641008203d41498067046a3ee2020c6410006010c0338041005e08d41c881f2808b002c02240438016010c022c1f5224a000c05d9134808707d402c8043008a012401990750cae10b400192e50f8e4e6c02340498092012c77a82151f69012e08b84d71f6a0a4c59f4049800644244188d09185101160218059223a41dc001858302ca3bdc1008fb680871fc402180032725010e038805927260bf42c183bb22121ec44188161185206cc08c8503039601b404582e116f22dac0a840418c8207a477c403d8016084c0b481ec803b01342bf8058801b002c02f912480070064001801d0c820164015804705f6009c759800d1f72088477c401d8fe2000e00c8003009a0074015804701622e3200ec0190006013400e80190056009c02380b11d05007655182930056009c02380b1014239a2001c0190006002c89a800b07ee07d4944802b005a011c80d86412286032c01980c50121000e1fb81f500320074001802b004e08340238033007a0264006815a807b39a406580808007007400c8ef70056014c01380031d61007600c801d00b215fc11781090fa90076320912f171a031c0a0907700c6003a00cc019218a0b4400580192242453c86280451df601647dd801d07ee090401980572261007600c804d1f76007486280592242011477d80410002210c63c856b040241ec2c8803d008e03a46bb403d807a20e2020c00b007a3ad4021804c803b030400cc0451df644c400c8041009a007489f401980160064020804d00920a9c7dd40498016453a00ec00b224200748a740458016))) (q (q (ReplayFast.packedGroup 4 0x11c0e390790b02063415c925d01a61eb43d887e7110e452c143878301c500460088019243e0034081912e8023195c0278d8503e5003e00682fb2295001e017800f001600440098fbf1f6e013402c857f003a3a0c014800700363b646138227102e009c01180250a061ebc904882f008e03bc01e80d51f2500a600682fb0afe328c01387eb03620062009c04d001601640099135001600a477f8419059a41fc005800d1d724a2401180250032011c80d80ff00c6071c14e805b22c6459c2228193037a15ac12180cd06f201aa014c00b1d72006c94480288027003426d8d41003a4af415382a5088a20cc20b81570fda004c77b8eb10036009c014c02300720062009c00d05f60364651801b1e010046005800d009a4f7409092ed045a0a2c008805915c244d41538ef6802300347db83170051003e01780290c7a001400880130032003c02880aa8027002c7df84651f82195c6c28047009e00ec009829b1ad9004e006824500463afc5558e9c802300440068657007620246c2804f008e004c26d802b05f607da015c6571b0a011c00981f7001a0eec03e8ebf1cd230840bc80350395004e005805c8023195c1cc80a3003200440158047004e00da008c00b0056011c0289289001a2024015804700ca014417d86570732136c01380110136) (ReplayFast.packedGroup 3 0x74c00a9079264a0d341a780bf19890056078800c80030004009c00f225d0006005800d1d6600440269143000244bc01380250046006480a8047072e02b413f9078800b002c006914323de205444182290456044c200872d0e5608b420b867d0e5e4f3c8a24001a25e00347dc8eb30022013400082291b0231843ea87d3052e009c01280231062001400c9015008e452c00588852286005406f829d229100067598025001a002c0088eb32286009c00c8001009a405400982890fce008c441804702e241e414e80ff2296096c8a48c1f2289004e006800b202a08b47dc8eb30022013477c8de922860abc06e81b30046)) (q (ReplayFast.packedGroup 2 0x69c00080b1019600cc00490c8800b339c0058b8d00024a24006801f072a0014016802705e60294663804c800b0eec01382e8800300bc003912f00022024993828b001e0a1c3f3800b009a452c12d800480030034008804d000200c4009912f010a0064082807b001600341ba8017228649546ec802d202a) (ReplayFast.packedGroup 1 0x180050032001c0d380011b5e0082003c00101c200040028129003100160008007040e0012003c0050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42846 : (runProg 6 (evenMask 217) (s42846,get4 s42846 0) p42846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h19 h50 h74 h83 h85 h89 h115 h116 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s42846 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7306 u125 125),(R u65 Z20 65)⟩,⟨Z926,Z4542,Z926,Z926⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5309,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2457 48),(R (R Z6444 u19 19) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z282,Z3868,(R (R Z7419 u19 19) u83 83),Z282⟩,⟨Z1250,Z4746,Z1250,Z1250⟩,⟨Z2029,Z5712,Z2029,Z2029⟩,⟨Z2815,(R Z6750 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z472,Z4114,Z7539,Z472⟩,⟨(R (R Z1513 u85 85) u89 89),Z4941,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2188 u74 74),Z6041,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3051 u115 115),(R (R Z6967 u19 19) u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z666,Z4326,(R (R Z7641 u85 85) u89 89),Z666⟩,⟨(R u96 Z1649 96),Z5137,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2313,(R (R Z6244 u19 19) u83 83),Z2313,Z2313⟩,⟨Z3340,(R (R (R Z7175 u19 19) u74 74) u83 83),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3675,(R (R Z7330 u19 19) u83 83),(R Z87 u74 74)⟩,⟨(R u116 Z1035 116),Z4610,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1948 u54 54),Z5508,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u112 Z2479 112),(R Z6522 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3884,(R Z7441 u89 89),Z300⟩,⟨Z1351,Z4777,Z1351,Z1351⟩,⟨(R u112 Z2067 112),Z5785,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u52 52),(R Z6795 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z541,Z4170,(R (R (R Z7569 u19 19) u83 83) u85 85),Z541⟩,⟨(R u32 Z1535 32),Z4979,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,Z6094,Z2227,Z2227⟩,⟨Z3109,(R Z7050 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z697,Z4392,(R Z7688 u89 89),Z697⟩,⟨(R u50 Z1724 50),Z5183,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R Z2345 u125 125),Z6310,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3432,(R (R (R Z7202 u19 19) u74 74) u83 83),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z178,Z3733,Z7359,Z178⟩,⟨(R Z1142 u85 85),Z4662,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1970 118),Z5564,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6598 u125 125),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R Z347 u67 67),Z4014,(R (R (R Z7490 u19 19) u83 83) u89 89),(R Z347 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z4875,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2115,Z5865,Z2115,Z2115⟩,⟨(R u50 Z2963 50),(R (R (R Z6817 u19 19) u83 83) u125 125),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z591,Z4216,(R (R Z7589 u19 19) u83 83),Z591⟩,⟨(R u32 Z1577 32),Z5046,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2243 48),(R Z6168 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3204 118),Z7091,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z747,Z4438,(R (R Z7717 u89 89) u125 125),Z747⟩,⟨(R u3 Z1783 3),Z5212,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2377 112),Z6362,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R (R (R Z7223 u19 19) u74 74) u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3828,(R (R Z7398 u19 19) u83 83),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z4720,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z5649,Z2013,Z2013⟩,⟨(R u118 Z2770 118),(R Z6706 u125 125),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z383,Z4064,(R Z7513 u89 89),Z383⟩,⟨(R u96 Z1445 96),Z4920,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2155,(R Z5986 u89 89),Z2155,Z2155⟩,⟨Z3009,Z6923,Z3009,Z3009⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4262,(R (R (R Z7611 u19 19) u83 83) u125 125),(R (R Z644 u5 5) u9 9)⟩,⟨Z1624,Z5070,Z1624,Z1624⟩,⟨(R u112 Z2281 112),(R Z6201 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R (R Z7117 u85 85) u125 125),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4492,Z7828,Z777⟩,⟨Z1851,Z5239,Z1851,Z1851⟩,⟨(R u48 Z2408 48),(R (R (R Z6405 u19 19) u83 83) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7312,(R u65 Z28 65)⟩,⟨(R Z933 u114 114),Z4558,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1906,Z5368,Z1906,Z1906⟩,⟨(R u48 Z2464 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z288,Z3872,(R (R Z7423 u85 85) u89 89),Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4757,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5724,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R Z6761 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4126,(R Z7545 u125 125),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z4957,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2205,Z6048,Z2205,Z2205⟩,⟨(R Z3077 u52 52),(R (R Z6971 u85 85) u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z670,Z4342,(R Z7653 u85 85),Z670⟩,⟨(R u96 Z1653 96),Z5143,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2318,Z6266,Z2318,Z2318⟩,⟨Z3376,(R Z7181 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3697,(R Z7335 u85 85),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4626,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z5521,Z1954,Z1954⟩,⟨(R u112 Z2483 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3976,Z7446,(R u3 Z318 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4802,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2074 112),Z5810,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z2872 116),Z6803,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z548,Z4186,(R (R (R Z7575 u19 19) u83 83) u85 85),Z548⟩,⟨(R u96 Z1549 96),Z4996,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2231,Z6110,Z2231,Z2231⟩,⟨(R Z3128 u57 57),Z7060,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4400,(R (R Z7696 u89 89) u125 125),(R Z718 u74 74)⟩,⟨Z1749,Z5189,Z1749,Z1749⟩,⟨(R u48 Z2349 48),Z6324,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,(R Z7206 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z182,Z3759,Z7370,Z182⟩,⟨Z1184,Z4678,Z1184,Z1184⟩,⟨Z1989,Z5580,Z1989,Z1989⟩,⟨(R u116 Z2674 116),Z6620,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z352 u67 67),Z4028,(R (R Z7494 u19 19) u83 83),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),Z4904,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2122,Z5872,Z2122,Z2122⟩,⟨Z2984,(R Z6837 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z612 u74 74),Z4226,(R (R Z7595 u19 19) u83 83),(R Z612 u74 74)⟩,⟨(R u32 Z1581 32),Z5057,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2253 48),(R Z6177 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3233,(R (R Z7097 u19 19) u83 83),Z3233,Z3233⟩⟩,⟨⟨Z762,Z4450,Z7734,Z762⟩,⟨(R (R Z1814 u67 67) u115 115),Z5216,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2387 112),Z6372,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3832,Z7403,(R Z244 u85 85)⟩,⟨(R u32 Z1219 32),Z4732,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z5662,Z2017,Z2017⟩,⟨(R u118 Z2780 118),(R (R Z6718 u19 19) u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z391,Z4074,(R Z7519 u89 89),Z391⟩,⟨(R u96 Z1452 96),Z4924,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨Z3026,(R Z6945 u125 125),Z3026,Z3026⟩⟩,⟨⟨Z648,Z4278,(R (R (R Z7617 u19 19) u83 83) u125 125),Z648⟩,⟨(R u32 Z1634 32),Z5078,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2292,(R Z6208 u74 74),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4506,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1856 116),Z5259,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2428 112),(R (R Z6409 u19 19) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3559,(R (R Z7264 u74 74) u125 125),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R (R (R Z7320 u19 19) u83 83) u85 85),(R u65 Z32 65)⟩,⟨(R (R Z1014 u19 19) u52 52),Z4574,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1920,Z5453,Z1920,Z1920⟩,⟨(R u48 Z2471 48),(R Z6482 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z292,Z3876,(R Z7427 u85 85),Z292⟩,⟨Z1314,Z4768,Z1314,Z1314⟩,⟨(R u48 Z2045 48),Z5737,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2834 u115 115),(R Z6768 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z519,Z4142,(R Z7551 u125 125),Z519⟩,⟨(R u32 Z1521 32),Z4961,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2214,(R Z6058 u89 89),Z2214,Z2214⟩,⟨(R u116 Z3086 116),(R Z6989 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z678,Z4362,(R (R Z7666 u85 85) u125 125),Z678⟩,⟨(R u96 Z1657 96),Z5147,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2330,Z6293,Z2330,Z2330⟩,⟨Z3394,(R Z7188 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R (R Z7342 u85 85) u125 125),Z141⟩,⟨Z1101,Z4638,Z1101,Z1101⟩,⟨(R u118 Z1958 118),Z5534,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2515 113),Z6557,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3986,Z7465,Z330⟩,⟨Z1376,Z4850,Z1376,Z1376⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨(R u113 Z2927 113),(R (R (R Z6807 u19 19) u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4196,(R (R (R Z7579 u19 19) u83 83) u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z5004,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2235,(R (R Z6120 u19 19) u83 83),Z2235,Z2235⟩,⟨(R Z3179 u54 54),(R Z7071 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4408,(R Z7702 u89 89),(R Z723 u74 74)⟩,⟨(R Z1759 u114 114),Z5197,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2359 48),(R Z6348 u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3447,(R Z7212 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z7380,Z187⟩,⟨(R (R Z1197 u83 83) u85 85),Z4690,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1999,Z5585,Z1999,Z1999⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6642,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z359,Z4042,(R (R (R Z7500 u19 19) u83 83) u125 125),Z359⟩,⟨(R u32 Z1424 32),Z4910,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2133,(R Z5964 u74 74),Z2133,Z2133⟩,⟨(R Z2993 u114 114),(R Z6883 u125 125),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z4234,(R (R Z7601 u19 19) u83 83),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z5062,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),(R (R Z6188 u74 74) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3254,(R (R Z7103 u19 19) u83 83),Z3254,Z3254⟩⟩,⟨⟨Z766,Z4466,(R Z7747 u125 125),Z766⟩,⟨Z1822,Z5222,Z1822,Z1822⟩,⟨Z2399,Z6390,Z2399,Z2399⟩,⟨Z3521,(R (R Z7235 u74 74) u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z263,Z3858,Z7409,Z263⟩,⟨(R u96 Z1235 96),Z4736,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z5687,Z2021,Z2021⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6735 u19 19) u83 83),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z403,Z4086,Z7524,Z403⟩,⟨Z1466,Z4929,Z1466,Z1466⟩,⟨Z2170,Z6022,Z2170,Z2170⟩,⟨Z3035,Z6949,Z3035,Z3035⟩⟩,⟨⟨Z653,Z4294,(R (R Z7630 u19 19) u83 83),Z653⟩,⟨(R u32 Z1639 32),Z5100,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2304,(R Z6224 u74 74),Z2304,Z2304⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7141,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4518,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1863 116),Z5265,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2432 112),(R (R Z6414 u19 19) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R Z7275 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3668,(R (R Z7324 u19 19) u83 83),(R u65 Z65 65)⟩,⟨Z1029,Z4594,Z1029,Z1029⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R u112 Z2475 112),(R Z6494 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z296,Z3880,(R Z7434 u89 89),Z296⟩,⟨Z1321,Z4773,Z1321,Z1321⟩,⟨(R u112 Z2058 112),Z5745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2839 u115 115),Z6777,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u3 Z530 3),Z4154,(R Z7565 u125 125),(R u3 Z530 3)⟩,⟨(R u32 Z1531 32),Z4969,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,Z6072,Z2223,Z2223⟩,⟨Z3094,(R (R (R Z7040 u19 19) u74 74) u83 83),Z3094,Z3094⟩⟩,⟨⟨Z692,Z4378,(R Z7683 u85 85),Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,(R Z6304 u85 85),Z2339,Z2339⟩,⟨Z3412,(R Z7192 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3715,(R Z7350 u89 89),Z158⟩,⟨(R u118 Z1137 118),Z4652,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1966 118),Z5539,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2519 113),(R Z6566 u125 125),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3998,Z7484,Z340⟩,⟨Z1405,Z4861,Z1405,Z1405⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2957 50),(R (R Z6811 u19 19) u83 83),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4206,(R (R (R Z7585 u19 19) u83 83) u89 89),Z565⟩,⟨(R u32 Z1573 32),Z5011,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2239,Z6138,Z2239,Z2239⟩,⟨(R Z3184 u54 54),(R Z7081 u125 125),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z739,Z4422,(R Z7708 u89 89),Z739⟩,⟨(R Z1763 u114 114),Z5203,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2363 48),(R Z6356 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R (R (R Z7217 u19 19) u74 74) u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3824,(R Z7394 u125 125),(R Z191 u67 67)⟩,⟨(R u32 Z1203 32),Z4702,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,Z5601,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z6652 u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z377,Z4054,(R Z7508 u85 85),Z377⟩,⟨(R u32 Z1431 32),Z4915,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2144,Z5976,Z2144,Z2144⟩,⟨(R Z2998 u114 114),(R (R (R Z6904 u19 19) u74 74) u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z628,Z4246,(R (R Z7605 u19 19) u83 83),Z628⟩,⟨(R u96 Z1605 96),Z5066,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),(R Z6194 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3259 u125 125),(R (R Z7107 u85 85) u89 89),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z772,Z4482,(R Z7775 u125 125),Z772⟩,⟨Z1846,Z5228,Z1846,Z1846⟩,⟨(R u48 Z2404 48),(R Z6400 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3528,(R (R Z7240 u74 74) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z275,Z3862,(R (R Z7413 u19 19) u83 83),Z275⟩,⟨(R u96 Z1242 96),Z4741,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z5700,Z2025,Z2025⟩,⟨Z2796,Z6740,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4100,Z7535,(R u65 Z447 65)⟩,⟨Z1483,Z4933,Z1483,Z1483⟩,⟨(R Z2184 u74 74),(R Z6036 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3046 u115 115),(R (R Z6961 u19 19) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z658,Z4310,(R (R Z7634 u85 85) u89 89),Z658⟩,⟨(R u96 Z1645 96),Z5122,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2308,Z6236,Z2308,Z2308⟩,⟨Z3333,Z7155,Z3333,Z3333⟩⟩,⟨⟨(R u50 Z898 50),Z4532,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1873,Z5303,Z1873,Z1873⟩,⟨(R u112 Z2436 112),(R (R Z6422 u19 19) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3616,(R (R Z7294 u19 19) u83 83),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7307 u19 19) u83 83),(R u65 Z21 65)⟩,⟨Z930,Z4546,Z930,Z930⟩,⟨Z1899,Z5312,Z1899,Z1899⟩,⟨(R u48 Z2458 48),(R (R (R Z6446 u19 19) u83 83) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z283,Z3869,(R (R Z7420 u19 19) u83 83),Z283⟩,⟨Z1255,Z4749,Z1255,Z1255⟩,⟨Z2030,Z5718,Z2030,Z2030⟩,⟨Z2816,(R (R (R Z6751 u19 19) u74 74) u83 83),Z2816,Z2816⟩⟩,⟨⟨Z475,Z4118,Z7542,Z475⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z4942,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z3052,(R (R Z6968 u19 19) u83 83),Z3052,Z3052⟩⟩,⟨⟨Z667,Z4330,(R Z7645 u85 85),Z667⟩,⟨(R u96 Z1650 96),Z5139,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2314,Z6253,Z2314,Z2314⟩,⟨Z3341,(R (R Z7177 u74 74) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3677,(R (R (R Z7331 u19 19) u83 83) u125 125),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1036 u83 83),Z4614,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1950 u54 54),Z5510,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u112 Z2480 112),(R Z6524 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3885,(R Z7442 u89 89),Z308⟩,⟨(R (R Z1354 u74 74) u89 89),Z4778,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),Z5788,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2866 u52 52) u54 54),Z6796,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z542,Z4172,(R (R (R Z7570 u19 19) u83 83) u85 85),Z542⟩,⟨(R u96 Z1546 96),Z4980,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2228,(R Z6098 u125 125),Z2228,Z2228⟩,⟨Z3115,Z7053,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4394,(R Z7689 u89 89),Z705⟩,⟨(R u50 Z1726 50),Z5184,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2346 u125 125),Z6314,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3433,(R (R Z7203 u74 74) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z179,Z3739,Z7360,Z179⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨Z1972,Z5565,Z1972,Z1972⟩,⟨(R u116 Z2671 116),Z6601,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z348 u67 67),Z4018,(R (R Z7491 u19 19) u83 83),(R Z348 u67 67)⟩,⟨(R Z1411 u83 83),Z4900,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2116,Z5868,Z2116,Z2116⟩,⟨(R u50 Z2964 50),(R Z6827 u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z599,Z4218,(R (R Z7590 u19 19) u83 83),Z599⟩,⟨(R u32 Z1578 32),Z5053,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2247 48),(R Z6172 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u125 125),Z7092,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z748,Z4442,(R Z7727 u89 89),Z748⟩,⟨(R (R Z1786 u33 33) u51 51),Z5213,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2378 112),Z6364,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R (R (R Z7224 u19 19) u74 74) u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3829,(R Z7399 u85 85),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z4722,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z5652,Z2014,Z2014⟩,⟨(R u118 Z2774 118),(R Z6708 u125 125),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z385,Z4066,(R Z7514 u89 89),Z385⟩,⟨(R u96 Z1446 96),Z4921,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2156,(R Z5988 u89 89),Z2156,Z2156⟩,⟨Z3018,Z6930,Z3018,Z3018⟩⟩,⟨⟨Z645,Z4266,(R (R Z7614 u19 19) u83 83),Z645⟩,⟨(R u32 Z1627 32),Z5071,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2285 112),(R Z6202 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4494,Z7849,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1852 116),Z5241,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2409 48),(R (R (R Z6406 u19 19) u83 83) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3543,(R Z7253 u74 74),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7316,(R u65 Z29 65)⟩,⟨(R Z934 u114 114),Z4562,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1911,Z5414,Z1911,Z1911⟩,⟨(R u48 Z2465 48),(R Z6454 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z289,Z3873,(R Z7424 u85 85),Z289⟩,⟨Z1307,Z4758,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z5728,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,Z6765,Z2827,Z2827⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4130,Z7548,(R (R Z484 u2 2) u9 9)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z4958,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2208,(R (R Z6050 u19 19) u83 83),Z2208,Z2208⟩,⟨(R Z3078 u52 52),(R Z6973 u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z671,Z4346,(R (R Z7659 u85 85) u125 125),Z671⟩,⟨(R u96 Z1654 96),Z5144,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2319,Z6284,Z2319,Z2319⟩,⟨Z3380,(R Z7184 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3699,(R Z7339 u85 85),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4628,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1955,Z5524,Z1955,Z1955⟩,⟨(R u112 Z2484 112),Z6533,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3978,Z7451,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z4815,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z5813,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z2873 116),Z6804,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z550,Z4190,(R (R (R Z7576 u19 19) u83 83) u85 85),Z550⟩,⟨(R u96 Z1556 96),Z5001,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2232,Z6112,Z2232,Z2232⟩,⟨(R (R Z3130 u53 53) u57 57),Z7066,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4402,(R Z7697 u89 89),(R Z719 u74 74)⟩,⟨Z1751,Z5191,Z1751,Z1751⟩,⟨(R u48 Z2350 48),Z6338,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3439,(R Z7207 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z184,Z3760,Z7374,Z184⟩,⟨Z1194,Z4680,Z1194,Z1194⟩,⟨Z1990,Z5581,Z1990,Z1990⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6626 u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z4030,(R (R Z7497 u19 19) u83 83),Z353⟩,⟨(R u32 Z1418 32),Z4906,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2125,Z5954,Z2125,Z2125⟩,⟨Z2985,(R Z6855 u125 125),Z2985,Z2985⟩⟩,⟨⟨(R Z613 u74 74),Z4228,(R (R (R Z7596 u19 19) u83 83) u125 125),(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),Z5058,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),(R Z6178 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R (R Z7098 u19 19) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z763,Z4454,Z7737,Z763⟩,⟨(R (R Z1815 u67 67) u115 115),Z5217,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2388 112),Z6373,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3512,(R (R Z7228 u74 74) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3852,Z7404,Z247⟩,⟨(R u32 Z1221 32),Z4733,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6722,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z392,Z4078,(R Z7520 u89 89),Z392⟩,⟨(R u96 Z1456 96),Z4926,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2165,Z6004,Z2165,Z2165⟩,⟨Z3028,(R (R Z6946 u19 19) u83 83),Z3028,Z3028⟩⟩,⟨⟨Z650,Z4282,(R (R Z7627 u19 19) u83 83),Z650⟩,⟨(R u32 Z1636 32),Z5083,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,(R Z6220 u74 74),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7129,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4510,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1857,Z5261,Z1857,Z1857⟩,⟨(R u112 Z2429 112),(R (R Z6410 u19 19) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3560,(R Z7265 u74 74),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3661,(R (R (R Z7321 u19 19) u83 83) u89 89),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1015 u52 52),Z4578,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1922,Z5455,Z1922,Z1922⟩,⟨(R u112 Z2472 112),(R Z6484 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3877,(R Z7430 u85 85),Z293⟩,⟨Z1315,Z4769,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z5742,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2835 u115 115),Z6770,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u3 Z520 3),Z4146,Z7561,(R u3 Z520 3)⟩,⟨(R u32 Z1522 32),Z4963,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6061,Z2217,Z2217⟩,⟨(R u116 Z3087 116),(R (R Z6991 u89 89) u125 125),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z679,Z4366,(R Z7670 u85 85),Z679⟩,⟨(R u96 Z1658 96),Z5158,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2332,Z6294,Z2332,Z2332⟩,⟨Z3395,(R (R (R Z7189 u19 19) u74 74) u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3706,(R Z7344 u89 89),(R u3 Z146 3)⟩,⟨(R Z1119 u54 54),Z4642,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1959,Z5535,Z1959,Z1959⟩,⟨(R u113 Z2516 113),Z6558,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3990,(R Z7467 u125 125),Z334⟩,⟨(R Z1381 u19 19),Z4852,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5837,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R (R Z6808 u19 19) u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4198,(R (R (R Z7580 u19 19) u83 83) u89 89),(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z5005,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2236,(R Z6122 u85 85),Z2236,Z2236⟩,⟨(R Z3180 u54 54),Z7073,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,Z4410,(R Z7703 u89 89),Z724⟩,⟨Z1760,Z5198,Z1760,Z1760⟩,⟨(R u48 Z2360 48),(R (R Z6349 u19 19) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3449,(R (R Z7214 u74 74) u125 125),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3764,Z7381,(R Z188 u67 67)⟩,⟨(R Z1198 u85 85),Z4692,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6646,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z366,Z4046,(R (R Z7501 u85 85) u89 89),Z366⟩,⟨(R u32 Z1425 32),Z4911,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2134,Z5966,Z2134,Z2134⟩,⟨(R Z2994 u114 114),Z6887,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z618,Z4236,(R (R Z7602 u19 19) u83 83),Z618⟩,⟨(R u96 Z1602 96),Z5063,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3255,(R (R Z7104 u19 19) u83 83),Z3255,Z3255⟩⟩,⟨⟨Z767,Z4470,(R Z7753 u125 125),Z767⟩,⟨(R Z1843 u52 52),Z5225,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,⟨Z3522,(R (R (R Z7237 u74 74) u85 85) u125 125),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R Z7410 u125 125),Z267⟩,⟨(R u96 Z1236 96),Z4737,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,Z5688,Z2022,Z2022⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6736 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z404,Z4090,Z7528,Z404⟩,⟨Z1475,Z4930,Z1475,Z1475⟩,⟨Z2176,(R Z6026 u125 125),Z2176,Z2176⟩,⟨Z3037,Z6956,Z3037,Z3037⟩⟩,⟨⟨Z654,Z4298,(R (R (R Z7631 u19 19) u83 83) u125 125),Z654⟩,⟨(R u32 Z1642 32),Z5104,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2305,(R Z6228 u74 74),Z2305,Z2305⟩,⟨Z3322,Z7148,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4522,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1864 116),Z5266,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2433 112),(R (R Z6416 u19 19) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3613,(R Z7287 u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3670,(R (R Z7325 u19 19) u83 83),(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z4598,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1933,Z5502,Z1933,Z1933⟩,⟨(R u112 Z2476 112),(R Z6497 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z297,Z3881,(R Z7435 u89 89),Z297⟩,⟨Z1327,Z4774,Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z5746,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R Z6778 u125 125),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4158,(R Z7566 u125 125),Z531⟩,⟨(R u32 Z1532 32),Z4970,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,Z6076,Z2224,Z2224⟩,⟨(R u116 Z3098 116),(R (R Z7042 u74 74) u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z693,Z4382,(R (R Z7684 u85 85) u125 125),Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5173,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2342 u125 125),(R Z6306 u89 89),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R Z7195 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3716,(R Z7351 u89 89),Z159⟩,⟨(R u118 Z1139 118),Z4654,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1967 118),Z5540,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6569,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z341,Z4002,(R Z7485 u125 125),Z341⟩,⟨(R (R Z1407 u83 83) u89 89),Z4862,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2110,Z5859,Z2110,Z2110⟩,⟨Z2958,(R (R Z6814 u19 19) u83 83),Z2958,Z2958⟩⟩,⟨⟨Z567,Z4210,(R (R (R Z7586 u19 19) u83 83) u89 89),Z567⟩,⟨(R u32 Z1574 32),Z5014,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R u118 Z3201 118),(R (R Z7082 u19 19) u83 83),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z740,Z4426,(R Z7709 u89 89),Z740⟩,⟨Z1765,Z5206,Z1765,Z1765⟩,⟨(R u48 Z2364 48),(R Z6357 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R (R Z7218 u19 19) u74 74) u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3825,Z7395,(R Z192 u67 67)⟩,⟨(R u32 Z1206 32),Z4706,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z5602,Z2007,Z2007⟩,⟨(R u118 Z2763 118),Z6690,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z378,Z4056,(R Z7509 u85 85),Z378⟩,⟨(R u32 Z1432 32),Z4916,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2145,(R (R Z5978 u19 19) u83 83),Z2145,Z2145⟩,⟨Z2999,(R (R Z6905 u74 74) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z634,Z4250,(R (R Z7608 u19 19) u83 83),Z634⟩,⟨(R u96 Z1606 96),Z5067,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),(R Z6197 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u125 125),(R Z7109 u85 85),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z773,Z4484,(R Z7781 u125 125),Z773⟩,⟨(R u116 Z1847 116),Z5235,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2405 48),(R (R (R Z6401 u19 19) u83 83) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3531,(R (R Z7241 u74 74) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z276,Z3863,(R (R Z7414 u19 19) u83 83),Z276⟩,⟨(R u96 Z1244 96),Z4743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z5704,Z2026,Z2026⟩,⟨Z2797,Z6741,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z4102,Z7536,(R u65 Z450 65)⟩,⟨Z1484,Z4934,Z1484,Z1484⟩,⟨(R Z2185 u74 74),Z6037,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3047 u115 115),(R (R Z6962 u19 19) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z659,Z4314,(R (R Z7635 u85 85) u89 89),Z659⟩,⟨(R u96 Z1646 96),Z5126,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2310,Z6237,Z2310,Z2310⟩,⟨Z3335,Z7167,Z3335,Z3335⟩⟩,⟨⟨(R u50 Z901 50),Z4534,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5304,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2437 112),(R (R Z6434 u19 19) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,(R Z7295 u85 85),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7309 u89 89),(R u65 Z22 65)⟩,⟨(R Z931 u114 114),Z4550,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1901,Z5342,Z1901,Z1901⟩,⟨(R u48 Z2460 48),(R (R (R Z6448 u19 19) u83 83) u125 125),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z284,Z3870,(R (R Z7421 u19 19) u83 83),Z284⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4750,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5720,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2821,(R (R Z6753 u74 74) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z478,Z4122,Z7543,Z478⟩,⟨(R (R Z1515 u89 89) u125 125),Z4953,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2203,Z6044,Z2203,Z2203⟩,⟨(R Z3073 u52 52),(R (R Z6969 u19 19) u83 83),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z668,Z4334,(R Z7649 u85 85),Z668⟩,⟨(R u96 Z1651 96),Z5141,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2315,Z6254,Z2315,Z2315⟩,⟨Z3372,(R Z7178 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3680,(R (R Z7332 u85 85) u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1044,Z4618,Z1044,Z1044⟩,⟨Z1951,Z5517,Z1951,Z1951⟩,⟨(R u112 Z2481 112),(R Z6528 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3886,(R (R Z7443 u89 89) u125 125),Z309⟩,⟨(R Z1355 u89 89),Z4779,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2071 112),Z5795,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6798,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z544,Z4178,(R (R (R Z7571 u19 19) u83 83) u85 85),Z544⟩,⟨(R u96 Z1547 96),Z4981,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,(R Z6104 u74 74),Z2229,Z2229⟩,⟨Z3121,(R (R Z7055 u19 19) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z706,Z4396,(R Z7694 u89 89),Z706⟩,⟨(R u50 Z1729 50),Z5185,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2347 u125 125),Z6317,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3434,(R (R Z7204 u74 74) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z180,Z3756,Z7368,Z180⟩,⟨Z1164,Z4670,Z1164,Z1164⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R u116 Z2672 116),Z6617,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z349 u67 67),Z4022,(R (R Z7492 u19 19) u83 83),(R Z349 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4902,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2119,Z5870,Z2119,Z2119⟩,⟨Z2965,(R Z6835 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z600,Z4220,(R (R Z7593 u19 19) u83 83),Z600⟩,⟨(R u32 Z1579 32),Z5055,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2248 48),(R Z6174 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R (R (R Z7095 u19 19) u83 83) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z749,Z4446,(R Z7730 u89 89),Z749⟩,⟨Z1796,Z5214,Z1796,Z1796⟩,⟨(R u112 Z2385 112),Z6365,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R (R (R Z7225 u19 19) u74 74) u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3830,(R Z7400 u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z4726,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z5658,Z2015,Z2015⟩,⟨(R u118 Z2775 118),(R Z6712 u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z386,Z4068,(R Z7515 u89 89),Z386⟩,⟨(R u96 Z1450 96),Z4922,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6934 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z646,Z4270,(R (R Z7615 u19 19) u83 83),Z646⟩,⟨(R u32 Z1629 32),Z5072,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2286 112),(R Z6205 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4498,(R Z7851 u125 125),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,Z5242,Z1853,Z1853⟩,⟨(R u48 Z2410 48),(R (R (R Z6407 u19 19) u83 83) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3555,(R Z7262 u74 74),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,Z7317,(R u65 Z30 65)⟩,⟨Z989,Z4566,Z989,Z989⟩,⟨Z1918,Z5417,Z1918,Z1918⟩,⟨(R u48 Z2467 48),(R Z6458 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z290,Z3874,(R Z7425 u85 85),Z290⟩,⟨Z1312,Z4763,Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z5731,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2829,(R (R Z6766 u19 19) u83 83),Z2829,Z2829⟩⟩,⟨⟨Z512,Z4134,Z7549,Z512⟩,⟨Z1519,Z4959,Z1519,Z1519⟩,⟨Z2209,(R Z6054 u85 85),Z2209,Z2209⟩,⟨(R u116 Z3080 116),(R Z6979 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z676,Z4350,(R Z7660 u85 85),Z676⟩,⟨(R u96 Z1655 96),Z5145,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2326,Z6288,Z2326,Z2326⟩,⟨Z3392,(R Z7185 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3701,(R Z7340 u85 85),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1095,Z4630,Z1095,Z1095⟩,⟨(R u118 Z1956 118),Z5526,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u112 Z2485 112),Z6541,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3982,(R Z7452 u125 125),Z328⟩,⟨(R Z1359 u74 74),Z4828,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2079,Z5815,Z2079,Z2079⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6805 u125 125),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z551,Z4192,(R (R (R (R Z7577 u19 19) u83 83) u85 85) u125 125),Z551⟩,⟨(R u96 Z1557 96),Z5002,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2233,Z6113,Z2233,Z2233⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7069 u19 19) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4404,(R Z7698 u89 89),(R Z720 u74 74)⟩,⟨Z1753,Z5192,Z1753,Z1753⟩,⟨(R u48 Z2351 48),Z6344,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,(R Z7208 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z7375,Z185⟩,⟨(R (R Z1195 u83 83) u85 85),Z4682,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1993,Z5582,Z1993,Z1993⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6628 u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z4034,(R (R Z7498 u19 19) u83 83),Z354⟩,⟨(R u32 Z1419 32),Z4907,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2130,Z5956,Z2130,Z2130⟩,⟨Z2988,Z6861,Z2988,Z2988⟩⟩,⟨⟨(R Z614 u74 74),Z4230,(R (R Z7597 u19 19) u83 83),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z5059,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),(R Z6180 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3235,(R (R Z7099 u19 19) u83 83),Z3235,Z3235⟩⟩,⟨⟨Z764,Z4458,Z7741,Z764⟩,⟨(R (R Z1817 u67 67) u115 115),Z5220,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2389 112),Z6385,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3514,(R (R Z7230 u74 74) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3854,Z7407,Z261⟩,⟨(R u96 Z1229 96),Z4734,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z5679,Z2019,Z2019⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6732,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z398,Z4080,(R (R Z7521 u89 89) u125 125),Z398⟩,⟨(R u96 Z1457 96),Z4927,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,Z6014,Z2167,Z2167⟩,⟨Z3031,(R Z6947 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z651,Z4286,(R (R Z7628 u19 19) u83 83),Z651⟩,⟨(R u32 Z1637 32),Z5091,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2301,(R Z6221 u74 74),Z2301,Z2301⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7133,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4512,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1858 116),Z5263,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2430 112),(R (R Z6412 u19 19) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3561,(R Z7269 u74 74),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R (R Z7322 u19 19) u83 83),(R u65 Z62 65)⟩,⟨Z1027,Z4582,Z1027,Z1027⟩,⟨Z1923,Z5459,Z1923,Z1923⟩,⟨(R u112 Z2473 112),(R (R Z6490 u85 85) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z294,Z3878,(R Z7431 u85 85),Z294⟩,⟨Z1316,Z4770,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z5743,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2836 u115 115),Z6775,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z522,Z4148,Z7562,Z522⟩,⟨(R u32 Z1523 32),Z4965,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,Z6062,Z2218,Z2218⟩,⟨(R u116 Z3092 116),(R Z7008 u125 125),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z680,Z4370,(R Z7671 u85 85),Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2334,(R (R Z6298 u19 19) u83 83),Z2334,Z2334⟩,⟨Z3397,(R (R Z7190 u74 74) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3708,(R Z7345 u89 89),(R u3 Z147 3)⟩,⟨(R Z1121 u54 54),Z4646,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1960 118),Z5537,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3994,Z7471,Z335⟩,⟨(R Z1385 u19 19),Z4854,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5849,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R Z6809 u19 19) u83 83),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨(R Z562 u67 67),Z4200,(R (R (R Z7581 u19 19) u83 83) u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),Z5006,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2237,(R Z6126 u89 89),Z2237,Z2237⟩,⟨Z3181,Z7074,Z3181,Z3181⟩⟩,⟨⟨Z735,Z4414,(R (R Z7704 u89 89) u125 125),Z735⟩,⟨(R Z1761 u114 114),Z5200,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2361 48),(R (R Z6350 u19 19) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3451,(R (R (R (R Z7215 u19 19) u74 74) u83 83) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3822,Z7392,(R Z189 u67 67)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4694,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2002,Z5592,Z2002,Z2002⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6649 u125 125),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z374,Z4050,(R Z7502 u85 85),Z374⟩,⟨(R u32 Z1426 32),Z4912,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2135,Z5970,Z2135,Z2135⟩,⟨(R Z2996 u114 114),(R (R Z6888 u19 19) u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z621,Z4238,(R (R Z7603 u19 19) u83 83),Z621⟩,⟨(R u96 Z1603 96),Z5064,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,(R (R Z7105 u19 19) u83 83),Z3256,Z3256⟩⟩,⟨⟨Z768,Z4474,Z7764,Z768⟩,⟨(R Z1844 u52 52),Z5226,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2402 48),(R Z6397 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3524,(R (R Z7238 u74 74) u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3860,(R (R (R Z7411 u19 19) u83 83) u85 85),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z4738,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,Z5692,Z2023,Z2023⟩,⟨Z2787,(R Z6737 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z405,Z4094,Z7529,Z405⟩,⟨Z1476,Z4931,Z1476,Z1476⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z3041,(R (R (R Z6959 u19 19) u83 83) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z656,Z4302,(R (R (R Z7632 u19 19) u83 83) u125 125),Z656⟩,⟨(R u96 Z1643 96),Z5114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2306,(R (R Z6229 u74 74) u125 125),Z2306,Z2306⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1866,Z5267,Z1866,Z1866⟩,⟨(R u112 Z2434 112),(R (R Z6417 u19 19) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3614,(R Z7290 u74 74),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3672,(R (R Z7328 u19 19) u83 83),(R u65 Z68 65)⟩,⟨(R u116 Z1031 116),Z4602,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1945 u54 54),Z5505,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u112 Z2477 112),(R Z6498 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z298,Z3882,(R Z7436 u89 89),Z298⟩,⟨Z1330,Z4775,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z5749,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R Z6780 u19 19) u83 83),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z535 u9 9),Z4162,(R (R (R (R Z7567 u19 19) u83 83) u85 85) u89 89),(R Z535 u9 9)⟩,⟨(R u32 Z1533 32),Z4971,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2225,Z6085,Z2225,Z2225⟩,⟨Z3101,(R Z7046 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4386,(R Z7685 u85 85),Z694⟩,⟨Z1712,Z5176,Z1712,Z1712⟩,⟨Z2343,(R Z6308 u89 89),Z2343,Z2343⟩,⟨Z3418,(R Z7198 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3719,Z7354,Z160⟩,⟨(R u118 Z1140 118),Z4656,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6574,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z342,Z4006,(R Z7487 u125 125),Z342⟩,⟨(R (R Z1408 u83 83) u89 89),Z4863,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2112,Z5861,Z2112,Z2112⟩,⟨Z2959,(R (R Z6815 u19 19) u83 83),Z2959,Z2959⟩⟩,⟨⟨Z588,Z4212,(R (R (R (R Z7587 u19 19) u83 83) u89 89) u125 125),Z588⟩,⟨(R u32 Z1575 32),Z5015,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2241,Z6154,Z2241,Z2241⟩,⟨(R u118 Z3202 118),Z7085,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z745,Z4430,(R (R Z7711 u89 89) u125 125),Z745⟩,⟨Z1770,Z5208,Z1770,Z1770⟩,⟨(R u112 Z2375 112),(R Z6358 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R (R Z7219 u19 19) u74 74) u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R Z7396 u125 125),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z4710,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z5603,Z2009,Z2009⟩,⟨(R u118 Z2764 118),Z6696,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z379,Z4058,(R (R Z7511 u85 85) u125 125),Z379⟩,⟨(R u96 Z1440 96),Z4917,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2146,(R (R Z5980 u19 19) u83 83),Z2146,Z2146⟩,⟨Z3005,(R (R Z6906 u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4258,(R (R Z7609 u19 19) u83 83),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5068,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R Z6198 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3261 u125 125),(R Z7110 u85 85),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z774,Z4486,(R Z7795 u125 125),Z774⟩,⟨Z1848,Z5236,Z1848,Z1848⟩,⟨(R u48 Z2406 48),(R (R (R Z6402 u19 19) u83 83) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3533,(R (R Z7244 u74 74) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z277,Z3864,(R (R Z7415 u19 19) u83 83),Z277⟩,⟨(R u96 Z1245 96),Z4744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z5706,Z2027,Z2027⟩,⟨Z2807,Z6745,Z2807,Z2807⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4106,Z7537,(R (R Z455 u74 74) u89 89)⟩,⟨Z1485,Z4935,Z1485,Z1485⟩,⟨(R Z2186 u74 74),Z6039,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3049 u115 115),(R (R Z6963 u19 19) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z660,Z4318,(R (R Z7636 u85 85) u89 89),Z660⟩,⟨(R u96 Z1647 96),Z5127,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2311,Z6238,Z2311,Z2311⟩,⟨Z3337,(R Z7169 u125 125),Z3337,Z3337⟩⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5305,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2453,(R (R Z6436 u19 19) u83 83),Z2453,Z2453⟩,⟨Z3618,Z7298,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7310,(R u65 Z23 65)⟩,⟨(R Z932 u114 114),Z4554,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1905,Z5362,Z1905,Z1905⟩,⟨(R u48 Z2462 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3871,(R (R (R Z7422 u19 19) u83 83) u125 125),Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4751,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5723,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,(R Z6755 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4124,Z7544,(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1516 u85 85) u125 125),Z4956,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨Z3075,(R (R (R Z6970 u19 19) u83 83) u125 125),Z3075,Z3075⟩⟩,⟨⟨Z669,Z4338,(R (R Z7651 u85 85) u125 125),Z669⟩,⟨(R u96 Z1652 96),Z5142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2316,Z6261,Z2316,Z2316⟩,⟨Z3373,(R Z7179 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3684,(R Z7334 u85 85),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4622,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1953 118),Z5520,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u112 Z2482 112),(R (R Z6530 u89 89) u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3974,Z7445,Z310⟩,⟨(R (R Z1356 u74 74) u89 89),Z4782,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),Z5800,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2870 118),Z6802,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z545,Z4182,(R (R (R Z7574 u19 19) u83 83) u85 85),Z545⟩,⟨(R u96 Z1548 96),Z4985,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7056 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z707,Z4398,(R Z7695 u89 89),Z707⟩,⟨(R (R Z1734 u2 2) u33 33),Z5186,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2348,Z6320,Z2348,Z2348⟩,⟨Z3436,(R Z7205 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z181,Z3758,(R Z7369 u125 125),Z181⟩,⟨(R Z1173 u19 19),Z4674,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1980,Z5576,Z1980,Z1980⟩,⟨(R u116 Z2673 116),Z6618,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z351 u67 67),Z4026,(R (R Z7493 u19 19) u83 83),(R Z351 u67 67)⟩,⟨Z1413,Z4903,Z1413,Z1413⟩,⟨Z2121,Z5871,Z2121,Z2121⟩,⟨Z2978,(R Z6836 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z601,Z4222,(R (R Z7594 u19 19) u83 83),Z601⟩,⟨(R u32 Z1580 32),Z5056,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),(R Z6176 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,(R (R (R Z7096 u19 19) u83 83) u89 89),Z3222,Z3222⟩⟩,⟨⟨Z761,Z4448,(R (R Z7731 u89 89) u125 125),Z761⟩,⟨(R Z1812 u115 115),Z5215,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2386 112),Z6370,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R (R (R (R Z7226 u19 19) u74 74) u83 83) u125 125),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3831,Z7401,(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z4730,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u118 Z2776 118),(R Z6714 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z389,Z4070,(R Z7518 u89 89),Z389⟩,⟨(R u96 Z1451 96),Z4923,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2162,Z5992,Z2162,Z2162⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6935 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z647,Z4274,(R (R Z7616 u19 19) u83 83),Z647⟩,⟨(R u32 Z1633 32),Z5077,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2287 112),(R Z6206 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4502,(R Z7852 u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1854 116),Z5258,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2411 48),(R (R (R Z6408 u19 19) u83 83) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3557,(R Z7263 u74 74),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,Z7318,(R u65 Z31 65)⟩,⟨(R Z1010 u19 19),Z4570,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1919,Z5432,Z1919,Z1919⟩,⟨(R u48 Z2469 48),(R Z6466 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z291,Z3875,(R Z7426 u85 85),Z291⟩,⟨Z1313,Z4767,Z1313,Z1313⟩,⟨(R u48 Z2044 48),Z5733,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2833,(R Z6767 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z518,Z4138,Z7550,Z518⟩,⟨(R u32 Z1520 32),Z4960,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2212,(R Z6056 u85 85),Z2212,Z2212⟩,⟨Z3081,(R (R Z6981 u85 85) u125 125),Z3081,Z3081⟩⟩,⟨⟨Z677,Z4358,(R Z7664 u85 85),Z677⟩,⟨(R u96 Z1656 96),Z5146,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2328,(R Z6290 u125 125),Z2328,Z2328⟩,⟨Z3393,(R Z7186 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u19 19),Z3703,(R Z7341 u85 85),(R (R u3 Z113 3) u19 19)⟩,⟨Z1096,Z4634,Z1096,Z1096⟩,⟨Z1957,Z5529,Z1957,Z1957⟩,⟨(R u112 Z2487 112),Z6542,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3984,(R Z7460 u125 125),Z329⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R (R Z6806 u19 19) u83 83) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4194,(R (R (R Z7578 u19 19) u83 83) u89 89),Z557⟩,⟨(R u96 Z1558 96),Z5003,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2234,(R (R Z6118 u19 19) u83 83),Z2234,Z2234⟩,⟨Z3158,(R Z7070 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z721,Z4406,(R Z7701 u89 89),Z721⟩,⟨Z1756,Z5194,Z1756,Z1756⟩,⟨(R u48 Z2352 48),(R Z6346 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3446,(R Z7211 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3762,Z7379,Z186⟩,⟨(R (R Z1196 u83 83) u85 85),Z4686,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1996,Z5583,Z1996,Z1996⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6641,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z356,Z4038,(R (R Z7499 u19 19) u83 83),Z356⟩,⟨(R u32 Z1420 32),Z4908,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2131,Z5958,Z2131,Z2131⟩,⟨Z2991,Z6878,Z2991,Z2991⟩⟩,⟨⟨Z616,Z4232,(R (R Z7598 u19 19) u83 83),Z616⟩,⟨(R u96 Z1600 96),Z5060,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),(R (R Z6186 u74 74) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,(R (R Z7100 u19 19) u83 83),Z3236,Z3236⟩⟩,⟨⟨Z765,Z4462,Z7745,Z765⟩,⟨Z1818,Z5221,Z1818,Z1818⟩,⟨(R u112 Z2390 112),Z6389,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,(R (R Z7231 u74 74) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3856,Z7408,Z262⟩,⟨(R u96 Z1232 96),Z4735,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z5680,Z2020,Z2020⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6733,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z401,Z4082,Z7523,Z401⟩,⟨(R u96 Z1458 96),Z4928,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,Z6020,Z2168,Z2168⟩,⟨Z3032,(R Z6948 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z652,Z4290,(R (R (R Z7629 u19 19) u83 83) u125 125),Z652⟩,⟨(R u32 Z1638 32),Z5097,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2303,(R Z6222 u74 74),Z2303,Z2303⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7134,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4514,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1860 116),Z5264,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2431 112),(R (R Z6413 u19 19) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3564,(R Z7274 u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3666,(R (R Z7323 u19 19) u83 83),(R u65 Z64 65)⟩,⟨(R u116 Z1028 116),Z4586,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R u112 Z2474 112),(R (R Z6492 u85 85) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z295,Z3879,(R (R Z7433 u85 85) u125 125),Z295⟩,⟨Z1317,Z4771,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z5744,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2838 u115 115),Z6776,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u3 Z529 3),Z4150,(R Z7563 u125 125),(R u3 Z529 3)⟩,⟨(R u32 Z1530 32),Z4968,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,Z6065,Z2219,Z2219⟩,⟨(R u116 Z3093 116),Z7034,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z681,Z4374,(R (R Z7672 u85 85) u125 125),Z681⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2336,(R Z6302 u85 85),Z2336,Z2336⟩,⟨Z3399,(R (R Z7191 u74 74) u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3710,(R Z7346 u89 89),(R u3 Z149 3)⟩,⟨(R u118 Z1134 118),Z4650,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1962 118),Z5538,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2518 113),(R Z6565 u125 125),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3996,(R Z7473 u125 125),Z336⟩,⟨Z1396,Z4858,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5851,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R Z6810 u19 19) u83 83),Z2946,Z2946⟩⟩,⟨⟨(R Z564 u67 67),Z4202,(R (R (R Z7584 u19 19) u83 83) u89 89),(R Z564 u67 67)⟩,⟨Z1572,Z5007,Z1572,Z1572⟩,⟨Z2238,Z6130,Z2238,Z2238⟩,⟨(R Z3182 u54 54),Z7078,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z737,Z4418,(R Z7705 u89 89),Z737⟩,⟨(R Z1762 u114 114),Z5202,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2362 48),(R (R Z6352 u19 19) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,(R (R (R (R Z7216 u19 19) u74 74) u83 83) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3823,Z7393,(R Z190 u67 67)⟩,⟨Z1201,Z4698,Z1201,Z1201⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6650 u125 125),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z375,Z4052,(R Z7503 u85 85),Z375⟩,⟨(R u32 Z1430 32),Z4913,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨(R Z2997 u114 114),(R Z6903 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z622,Z4242,(R (R (R Z7604 u19 19) u83 83) u125 125),Z622⟩,⟨(R u96 Z1604 96),Z5065,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),(R Z6193 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3258 u125 125),(R (R (R Z7106 u19 19) u83 83) u125 125),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z771,Z4478,Z7774,Z771⟩,⟨Z1845,Z5227,Z1845,Z1845⟩,⟨(R u48 Z2403 48),(R Z6398 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3525,(R (R Z7239 u74 74) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3861,(R (R (R Z7412 u19 19) u83 83) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z4740,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z5697,Z2024,Z2024⟩,⟨Z2795,Z6739,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),Z4098,Z7531,(R u65 Z443 65)⟩,⟨Z1477,Z4932,Z1477,Z1477⟩,⟨Z2183,(R Z6034 u74 74),Z2183,Z2183⟩,⟨Z3044,(R (R (R Z6960 u19 19) u83 83) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z657,Z4306,(R (R Z7633 u85 85) u89 89),Z657⟩,⟨(R u96 Z1644 96),Z5116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2307,(R (R Z6230 u74 74) u125 125),Z2307,Z2307⟩,⟨Z3331,Z7154,Z3331,Z3331⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨Z1871,Z5280,Z1871,Z1871⟩,⟨(R u112 Z2435 112),(R (R Z6418 u19 19) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3615,(R (R Z7291 u74 74) u125 125),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3674,(R (R Z7329 u19 19) u83 83),(R u65 Z71 65)⟩,⟨(R u116 Z1034 116),Z4606,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1946,Z5507,Z1946,Z1946⟩,⟨(R u112 Z2478 112),(R Z6506 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z299,Z3883,(R Z7437 u89 89),Z299⟩,⟨Z1348,Z4776,Z1348,Z1348⟩,⟨(R u112 Z2065 112),Z5752,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z6793 u19 19) u83 83),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z539,Z4166,(R (R (R Z7568 u19 19) u83 83) u85 85),Z539⟩,⟨(R u32 Z1534 32),Z4972,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,Z6090,Z2226,Z2226⟩,⟨Z3108,(R Z7049 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z695,Z4390,(R (R Z7686 u85 85) u125 125),Z695⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨(R Z2344 u125 125),Z6309,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R Z7199 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z161,Z3721,Z7355,Z161⟩,⟨(R u118 Z1141 118),Z4658,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1969 118),Z5558,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6592,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z346,Z4010,(R (R (R Z7489 u19 19) u83 83) u85 85),Z346⟩,⟨(R Z1409 u89 89),Z4867,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2113,Z5862,Z2113,Z2113⟩,⟨Z2962,(R (R Z6816 u19 19) u83 83),Z2962,Z2962⟩⟩,⟨⟨Z590,Z4214,(R (R Z7588 u19 19) u83 83),Z590⟩,⟨(R u32 Z1576 32),Z5016,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2242,(R Z6166 u125 125),Z2242,Z2242⟩,⟨Z3203,Z7087,Z3203,Z3203⟩⟩,⟨⟨Z746,Z4434,(R Z7715 u89 89),Z746⟩,⟨(R u3 Z1774 3),Z5211,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2376 112),Z6361,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R (R (R Z7220 u19 19) u74 74) u83 83),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3827,(R Z7397 u125 125),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z4718,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z5624,Z2010,Z2010⟩,⟨(R u118 Z2768 118),Z6702,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z380,Z4062,(R Z7512 u89 89),Z380⟩,⟨(R u96 Z1444 96),Z4919,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2152,(R Z5982 u85 85),Z2152,Z2152⟩,⟨Z3006,(R (R Z6919 u19 19) u83 83),Z3006,Z3006⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4260,(R (R Z7610 u19 19) u83 83),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5069,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),(R Z6200 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3262,(R Z7114 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z775,Z4490,(R Z7796 u125 125),Z775⟩,⟨(R u116 Z1850 116),Z5237,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2407 48),(R (R (R Z6404 u19 19) u83 83) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3536,(R (R Z7245 u74 74) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z281,Z3866,(R (R Z7416 u19 19) u83 83),Z281⟩,⟨(R u96 Z1247 96),Z4745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z5707,Z2028,Z2028⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6747 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4110,(R Z7538 u125 125),Z471⟩,⟨Z1486,Z4936,Z1486,Z1486⟩,⟨(R Z2187 u74 74),Z6040,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3050 u115 115),(R (R Z6964 u19 19) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z665,Z4322,(R (R Z7640 u85 85) u89 89),Z665⟩,⟨(R u96 Z1648 96),Z5132,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2312,(R (R Z6242 u19 19) u83 83),Z2312,Z2312⟩,⟨Z3339,(R Z7174 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z921,Z4538,Z921,Z921⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5306,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2456 48),(R (R Z6440 u19 19) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3619,Z7299,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42846 ok42846)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s40971 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3277083) (lf 882782497342144524) (lf 1138821)) (node (lf 160532187643941) (lf 810740302842593320) (lf 7453367402570055188518) (lf 160532187643941)) (node (lf 4228341815) (lf 8043492070646436053020) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 76970511835148) (lf 6241869909) (lf 6241869909))) (node (node (lf 42334217707533) (lf 3260741) (lf 81368558256148) (lf 42334217707533)) (node (lf 102816082665643) (lf 1144021519816441908) (lf 945863681135755332) (lf 102816082665643)) (node (lf 5302198343) (lf 7896017198347805163550) (lf 5302198343) (lf 5302198343)) (node (lf 1777825) (lf 1157552657918656538) (lf 1777825) (lf 1777825))) (node (node (lf 46731190542357) (lf 3375481) (lf 882795691481792534) (lf 46731190542357)) (node (lf 7583703081) (lf 1144046257687216240) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9371846803936382615596) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 1157552660737228868) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102814874558603) (lf 810737553325326360) (lf 801725400765317146) (lf 102814874558603)) (node (lf 3825655833) (lf 8043681215233716191248) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 9372081008709192351820) (lf 117112149942421) (lf 117112149942421)) (node (lf 15772377275) (lf 8559982879317617229832) (lf 15772377275) (lf 15772377275)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 7231862344203410636812) (lf 13221601413)) (node (lf 3691323431) (lf 1116985077504344104) (lf 1044926380263669798) (lf 3691323431)) (node (lf 17114325175) (lf 7379517370382741323804) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 882786895388745748) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093893) (lf 3490125) (lf 7231871355800711905300) (lf 112710479093893)) (node (lf 59927477723149) (lf 1080966176089964602) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668906181) (lf 9371783745845017919518) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 909817295487451172) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3359103) (lf 801734195516096534) (lf 117110136316053)) (node (lf 3959873587) (lf 5829873768000938803216) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 9150666020136072118318) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731804368) (lf 111061479817290) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85835946946058649289785356) (lf 756694358065217564) (lf 1071941381092376602) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 9371648634557661675544) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 88521021857818) (lf 14967038163) (lf 14967038163)) (node (lf 1720445434923302974) (lf 8560036922513145774088) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 765688907164893196) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 981879287706239020) (lf 945849385739665450) (lf 89462576903014139050622984)) (node (lf 1564849) (lf 8855419025868775440412) (lf 1564849) (lf 1564849)) (node (lf 105785658223678075989245982) (lf 93469293232150) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 13892837515) (lf 3539291) (lf 801722104780570644) (lf 13892837515)) (node (lf 1433647) (lf 927853684363739212) (lf 1433647) (lf 1433647)) (node (lf 181425459019851) (lf 9372026940224896368670) (lf 181425459019851) (lf 181425459019851)) (node (lf 1117024664621449384) (lf 1157536166049300518) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3691241495) (lf 878296495001272336) (lf 909834881834975254) (lf 3691241495)) (node (lf 101716973740197) (lf 9371648630159615164432) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 8043735281518988918842) (lf 16174948553) (lf 16174948553)) (node (lf 138555109834932) (lf 630578719320277000) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 8117288054694580748428) (lf 981891931620196380) (lf 7231925407792333471780) (lf 8117288054694580748428)) (node (lf 105015911276699) (lf 7379454317788934766616) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 765700456466169864) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 7453367386077380771848) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294115631236) (lf 3227961) (lf 1044912086343794700) (lf 900812294115631236)) (node (lf 128105521160357) (lf 1135002774548742190) (lf 97863783202866) (lf 128105521160357)) (node (lf 1728707) (lf 7822194193255813709854) (lf 1728707) (lf 1728707)) (node (lf 729169) (lf 17247862806) (lf 729169) (lf 729169))) (node (node (lf 11879456905) (lf 3244397) (lf 945837292856688660) (lf 11879456905)) (node (lf 131404458746027) (lf 981901280086278228) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551661581) (lf 8855419032465845207080) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 1157555957527330858) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 972878685320454280) (lf 963859940119330832) (lf 127550597431318) (lf 972878685320454280)) (node (lf 6936804533563976614036) (lf 6641584550441164013584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 981902380672499858) (lf 9150512912042392404040) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070709319761976) (lf 693629111150755848) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1318945) (lf 918823944785068062) (lf 8781695104366632828964) (lf 1318945)) (node (lf 8389107765) (lf 9371864807339775852568) (lf 8389107765) (lf 8389107765)) (node (lf 12765561280206010400794) (lf 666609719321985036) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3440913) (lf 1071931485487726600) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 76973061881868) (lf 1204363)) (node (lf 125905692598437) (lf 900812295390167080) (lf 8781532975879558823974) (lf 125905692598437)) (node (lf 4228309039) (lf 9371657643955939688476) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 945844441829752844) (lf 6241820749) (lf 6241820749))) (node (node (lf 1207006484530069517) (lf 3211591) (lf 81371108392980) (lf 1207006484530069517)) (node (lf 129205167055019) (lf 927848737836482614) (lf 1044946171204288582) (lf 129205167055019)) (node (lf 1646665) (lf 7379517371482252951582) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 747687700647411745) (lf 1925349) (lf 1925349))) (node (node (lf 1243039678521868309) (lf 3473785) (lf 1044925280483049494) (lf 1243039678521868309)) (node (lf 11879702673) (lf 1144052854756982908) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720623686) (lf 9371864818334892130348) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1144045712696787118) (lf 111055641034785) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 120409073901723) (lf 900809545872900120) (lf 7453367395972985421850) (lf 120409073901723)) (node (lf 3825541145) (lf 9371864802941729341456) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 9372026966613175435342) (lf 14832804037) (lf 14832804037)) (node (lf 138554170359994) (lf 6567779555349635563528) (lf 138554170359994) (lf 138554170359994)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 738667311950757900) (lf 7231862348606289805445)) (node (lf 95668787273890) (lf 783720904101576748) (lf 801734196858339370) (lf 95668787273890)) (node (lf 516153) (lf 7822257242551085383708) (lf 516153) (lf 516153)) (node (lf 9298154428528259072156) (lf 1157552657516003348) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7526974222789667537028) (lf 3490127) (lf 8560036929110215540756) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 918844288233209928) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 7822338308443889827870) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 90167201529889) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 945849385739436054) (lf 6641530511650192507012)) (node (lf 102816619585683) (lf 6641530507245635469328) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965261) (lf 8043618184630142189620) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 1157552661676752978) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 85837127663781805736230924) (lf 819744752848519196) (lf 747687702794911780) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 6641539518842936737816) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401673) (lf 630578723279699976) (lf 5973401673) (lf 5973401673)) (node (lf 2089151) (lf 765686708141637640) (lf 2089151) (lf 2089151)))) (node (node (node (lf 84122371432581) (lf 3359023) (lf 7231925394598193938444) (lf 84122371432581)) (node (lf 97318121824421) (lf 1144008874291871788) (lf 909820590465564714) (lf 97318121824421)) (node (lf 1548465) (lf 9372026939125384740892) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 4697890838) (lf 14967070879) (lf 14967070879))) (node (node (lf 113260302041226) (lf 3375457) (lf 7748515297854340235284) (lf 113260302041226)) (node (lf 91277957943850287122169894) (lf 981896882039767116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8634058124478226456770) (lf 7379517376979811090472) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1958123) (lf 91270270517286) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 878300893047848976) (lf 1071964470836232214) (lf 1253401)) (node (lf 103915996995733) (lf 6641539514444890226704) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 9150566947541339553850) (lf 1728595) (lf 1728595)) (node (lf 17114800311) (lf 666607513118081032) (lf 17114800311) (lf 17114800311))) (node (node (lf 1302559) (lf 1144003926019784732) (lf 882795691616272420) (lf 1302559)) (node (lf 102816351084699) (lf 8043555118842196099096) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 74775448305672) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 909801896486158344) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3522875) (lf 909804097791148044) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 900818892459933748) (lf 8560235103986494619698) (lf 6789194545579406164104)) (node (lf 178125984563269) (lf 9297933719155262193694) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 747686059164614682) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697043081) (lf 3211631) (lf 765696601867108374) (lf 114908697043081)) (node (lf 16040452263) (lf 1144030864524427348) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 9372080988917983051816) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 97865192489010) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50029859676187) (lf 1080953530431176720) (lf 738675005982015514) (lf 50029859676187)) (node (lf 11437260579666835947542) (lf 7527046280379342618640) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 46734814781461) (lf 9298239987019668127816) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016089) (lf 801715503818260488) (lf 16712016089) (lf 16712016089))) (node (node (lf 270353) (lf 954852741804097566) (lf 7748398214159633039398) (lf 270353)) (node (lf 12685107381) (lf 9372080980121890029592) (lf 12685107381) (lf 12685107381)) (node (lf 14832853147) (lf 693631310643806220) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597587) (lf 3408159) (lf 6272586616372495335436) (lf 1597587)) (node (lf 6641602578041397330052) (lf 927833893154439208) (lf 91266713436198) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 7527046286976412385308) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 88520082161676) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3539273) (lf 6125057704176870785044) (lf 112711552835723)) (node (lf 8633913990596238000266) (lf 1144014371850010678) (lf 1071972167417741382) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 7527109338470707314718) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 1157518573728776228) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3219847) (lf 801731996492808214) (lf 99516071190675)) (node (lf 16174686381) (lf 6198790635077291409424) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 9372026947921477763116) (lf 14027448523) (lf 14027448523)) (node (lf 62129722695729) (lf 127550328717345) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8043618172539944263818) (lf 963859940656201752) (lf 909811792090808346) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 6346382606463792283672) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 1711438235534327868) (lf 8560027915313891016712) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 319511) (lf 3457321) (lf 747674508655378444) (lf 319511)) (node (lf 26940786663461) (lf 900814494413422636) (lf 801734199408476202) (lf 26940786663461)) (node (lf 499769) (lf 9297996768450533867548) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 1071945231933227028) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046286980976582788) (lf 3277139) (lf 765693305211404308) (lf 7527046286980976582788)) (node (lf 97318390243469) (lf 963880282359513160) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874296242312) (lf 8855364983772758523934) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1621361843598065704) (lf 765703206922960934) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7822230220957683957892) (lf 878285499884830736) (lf 882803388063301654) (lf 7822230220957683957892)) (node (lf 837769598262853778) (lf 7526974222785304559632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965201) (lf 9372026952319524274228) (lf 7583965201) (lf 7583965201)) (node (lf 16980582581) (lf 1157555961688080488) (lf 16980582581) (lf 16980582581))) (node (node (lf 103914386186381) (lf 900827138327379996) (lf 8781397866791225835556) (lf 103914386186381)) (node (lf 11584834534455804051498) (lf 7526983234382605828120) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120901717) (lf 74769005461512) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 7231925392399170682888) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187370117) (lf 3162419) (lf 8560090967907697573900) (lf 110511187370117)) (node (lf 97318121824393) (lf 900815593925050414) (lf 7453367409167124955186) (lf 97318121824393)) (node (lf 1515681) (lf 7379454321087469649950) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 111061479538710) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187857) (lf 3490145) (lf 909808493555925012) (lf 1187857)) (node (lf 11879702699) (lf 1144026466477916236) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 7600959370658021179432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925291) (lf 141298653249578) (lf 1925291) (lf 1925291))) (node (node (lf 84628054252200188107210760) (lf 900809545336029200) (lf 7248330774) (lf 84628054252200188107210760)) (node (lf 12148170901) (lf 7600770206279531741200) (lf 12148170901) (lf 12148170901)) (node (lf 6107619411) (lf 9298239979323086733370) (lf 6107619411) (lf 6107619411)) (node (lf 17047683254) (lf 6272559592575707807752) (lf 17047683254) (lf 17047683254))) (node (node (lf 10551816850933027127318) (lf 783715955963707422) (lf 882795694166409252) (lf 10551816850933027127318)) (node (lf 7010609527555859234970) (lf 7527091320773662916632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 945844441561317384) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 1071931485487415304) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1400971) (lf 3440961) (lf 1044912086612508684) (lf 1400971)) (node (lf 8560118009301034123400) (lf 927840490224205876) (lf 1071954575231909938) (lf 8560118009301034123400)) (node (lf 125907840344261) (lf 7527055295275178770462) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105567) (lf 882794047985975322) (lf 2105567) (lf 2105567))) (node (node (lf 12013707411) (lf 3375473) (lf 909811792090447894) (lf 12013707411)) (node (lf 3288719405) (lf 1117010366271782998) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 7527109346167288709164) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740367253550) (lf 1071954576506994738) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1270064574955225115) (lf 878287699444989976) (lf 747682205236772890) (lf 1270064574955225115)) (node (lf 105015642841255) (lf 6862999522521609830416) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544200349672429731860) (lf 9372081006510169096264) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114833115) (lf 945830694041600008) (lf 17114833115) (lf 17114833115))) (node (node (lf 1319057) (lf 981891931754414110) (lf 7231925408891845099558) (lf 1319057)) (node (lf 12685058221) (lf 6641539521041959993372) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1157515273583230988) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375385) (lf 7453151215494289850380) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 11074084997) (lf 3522847) (lf 7748326142271943819276) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 963862690173468712) (lf 909818391442309158) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 8043564128240474112028) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 738671705165406228) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293082253) (lf 3260747) (lf 8560027921910960783380) (lf 95118293082253)) (node (lf 24741897609229) (lf 927843788759089210) (lf 945866979670638666) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 8043618172535514284062) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 90164651393057) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3441021) (lf 945847186716147734) (lf 117110136283283)) (node (lf 1466419) (lf 6862873421732043227152) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8855274920576303972398) (lf 16040845519) (lf 16040845519)) (node (lf 111225898279995991730552880) (lf 141303216980038) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15944730714125) (lf 1134996726496591896) (lf 1071941381092065306) (lf 15944730714125)) (node (lf 12416622761) (lf 7379400274593406222360) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 9372081028500401651824) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072765) (lf 7231871349203642138632) (lf 2072765) (lf 2072765)))) (node (node (node (lf 1677860873) (lf 3195179) (lf 747674511205515276) (lf 1677860873)) (node (lf 57727112241161) (lf 927836092177694764) (lf 7748515309948968140842) (lf 57727112241161)) (node (lf 401441) (lf 8043699236229295472668) (lf 401441) (lf 401441)) (node (lf 6376054815) (lf 90170758299670) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745353873) (lf 3359063) (lf 7231925398996240449556) (lf 11745353873)) (node (lf 792728653582860428) (lf 1117002669690388552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50033081294923) (lf 9150566932148176764958) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 91270270205990) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47830836387863) (lf 878288798419763216) (lf 1044932977064558614) (lf 47830836387863)) (node (lf 11363464596172608782372) (lf 8043483056850111528976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 8855337977568157040698) (lf 14027448465) (lf 14027448465)) (node (lf 16980287669) (lf 6051162634893771505672) (lf 16980287669) (lf 16980287669))) (node (node (lf 121506572181645) (lf 954852741669879836) (lf 7453250307880231714852) (lf 121506572181645)) (node (lf 103916399648923) (lf 8043492068447412797464) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 738678858701897736) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 8560090965708674318344) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 7453367388276404027404) (lf 110512261177481)) (node (lf 128104447402121) (lf 954858789453594670) (lf 8781532982476628590642) (lf 128104447402121)) (node (lf 2105505) (lf 6862963501421172195358) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 127554154201110) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849055752) (lf 3228009) (lf 1071938082557181972) (lf 82209907429036952849055752)) (node (lf 105015105904807) (lf 1117005968225271886) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 9371846801737359360040) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1157552658992398378) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119309428007061) (lf 927831143100301328) (lf 111057922768918) (lf 119309428007061)) (node (lf 103915996881045) (lf 8855148803294062952464) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380739748034) (lf 9150503904843137646664) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1693423836756508760) (lf 7748299118475156291592) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 12819095707) (lf 837759151492251678) (lf 90167201808420) (lf 12819095707)) (node (lf 4094124061) (lf 7822320290746845429784) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 88519813726216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 945830695786921992) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624500363) (lf 3547567) (lf 747678904554274836) (lf 13624500363)) (node (lf 1342104577880981547) (lf 981883685752750132) (lf 107759387852868) (lf 1342104577880981547)) (node (lf 8412634141899923931268) (lf 8855220868584682405918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 909815645750247450) (lf 2105565) (lf 2105565))) (node (node (lf 14161436819) (lf 3482023) (lf 1071941381091704854) (lf 14161436819)) (node (lf 3288703017) (lf 1135026963804553306) (lf 3288703017) (lf 3288703017)) (node (lf 936861435992506508) (lf 8043681230626878980140) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192090799) (lf 141300398080068) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 774708756306296856) (lf 765696603746287642) (lf 102815008792731)) (node (lf 855785096552530086) (lf 8043618164838932889616) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510330785989) (lf 9371927886321861476428) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980336827) (lf 6125012661583527231496) (lf 16980336827) (lf 16980336827))) (node (node (lf 1466531) (lf 1134996726899245086) (lf 8560090982201348735014) (lf 1466531)) (node (lf 16980091053) (lf 7526983236581629083676) (lf 16980091053) (lf 16980091053)) (node (lf 14698569883) (lf 801729253753634828) (lf 14698569883) (lf 14698569883)) (node (lf 3490073) (lf 738667307118805004) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1204357) (lf 3375389) (lf 76970511745036) (lf 1204357)) (node (lf 160532187676709) (lf 878300894658461736) (lf 7748515307749944885286) (lf 160532187676709)) (node (lf 4228341807) (lf 8855148809891132719132) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 88520081850380) (lf 6241869901) (lf 6241869901))) (node (node (lf 42334217805837) (lf 3293509) (lf 909808493555531796) (lf 42334217805837)) (node (lf 129204361732267) (lf 900819991971561526) (lf 8781596042767016542276) (lf 129204361732267)) (node (lf 5839069255) (lf 8043591150937750011934) (lf 5839069255) (lf 5839069255)) (node (lf 2105553) (lf 84669643366426) (lf 2105553) (lf 2105553))) (node (node (lf 46732801155093) (lf 3408249) (lf 90164651393046) (lf 46732801155093)) (node (lf 7583703057) (lf 1144046259834699888) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 7600977387255553949740) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374734) (lf 107759387836449) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 120407060603019) (lf 819744752580083736) (lf 8560090975604278968346) (lf 120407060603019)) (node (lf 3825639465) (lf 9150485859658302554128) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 8855419053356566134862) (lf 14295916693) (lf 14295916693)) (node (lf 139654890078426) (lf 693629116653715464) (lf 139654890078426) (lf 139654890078426)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 738667309400621068) (lf 11074183301)) (node (lf 3691372583) (lf 1134999476013858856) (lf 8781695105466144456742) (lf 3691372583)) (node (lf 12819226783) (lf 8043600157037493141532) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 88520618721300) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 3359055) (lf 747678906701889556) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 1080971125435793466) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 7822320294045380313118) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 1157536165915082788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 3383707) (lf 882798990016725014) (lf 99516339626117)) (node (lf 1378133375436881971) (lf 6198808649475800924176) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 9372026949020989390894) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804336) (lf 141300801044554) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85837127537679366701088780) (lf 774708756574732316) (lf 6272640672762163413028) (lf 85837127537679366701088780)) (node (lf 16711622809) (lf 6198817661073102192664) (lf 16711622809) (lf 16711622809)) (node (lf 122060287959250) (lf 141302814277665) (lf 122060287959250) (lf 122060287959250)) (node (lf 14093889002892771967038) (lf 747672312182259720) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 7453250294686092181516) (lf 40133852274697)) (node (lf 89464347790445215167578120) (lf 1080958479508570156) (lf 1044928579018211370) (lf 89464347790445215167578120)) (node (lf 1564833) (lf 9150566931048665137180) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 97867339808790) (lf 14967070935) (lf 14967070935))) (node (node (lf 13892968587) (lf 3162463) (lf 8781451901190661357588) (lf 13892968587)) (node (lf 34637770743847) (lf 954875282128011340) (lf 34637770743847) (lf 34637770743847)) (node (lf 120410416455883) (lf 9372080983420424912926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992018976014504) (lf 945847192018108454) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5838725143) (lf 783715955024183312) (lf 945863679390810134) (lf 5838725143)) (node (lf 101716973740181) (lf 6198817656675055681552) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 8855392020763685584954) (lf 14027399313) (lf 14027399313)) (node (lf 136354744402100) (lf 7748263089678137262088) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 8117414157133615939732) (lf 1080953531236483100) (lf 801730898323456036) (lf 8117414157133615939732)) (node (lf 12819325107) (lf 7822176175558769311768) (lf 12819325107) (lf 12819325107)) (node (lf 14564368585) (lf 882794046778015752) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 7748515291257270468616) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652502148) (lf 3359035) (lf 76973062275084) (lf 900812294652502148)) (node (lf 128104447385737) (lf 1144009973803499566) (lf 1071954575231598642) (lf 128104447385737)) (node (lf 1613893) (lf 7895981169550786134046) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 130852689133590) (lf 1056857) (lf 1056857))) (node (node (lf 14026940553) (lf 3309933) (lf 8781596016378737475604) (lf 14026940553)) (node (lf 16040452267) (lf 1080980469741125716) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947140) (lf 9150566937645734903848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639378441399271468) (lf 882803388063301665) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7969822190145161560200) (lf 963877532305375248) (lf 130849266565142) (lf 7969822190145161560200)) (node (lf 1499191) (lf 6641602564839673528336) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 2040041) (lf 738665108095549448) (lf 2040041) (lf 2040041))) (node (node (lf 270367) (lf 918841536971112478) (lf 6567806593440074252326) (lf 270367)) (node (lf 4094009373) (lf 8855419023669752184856) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1157506477490077708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457297) (lf 666609712141336588) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 1071933684510277644) (lf 1335435)) (node (lf 99517145063557) (lf 900827139132686376) (lf 909818389160575014) (lf 99517145063557)) (node (lf 4228309023) (lf 7379454319987958022172) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1157540562351046668) (lf 8389369941) (lf 8389369941))) (node (node (lf 1207006484530167821) (lf 3424585) (lf 1071938082556788756) (lf 1207006484530167821)) (node (lf 6862972516324592599178) (lf 963870386754863158) (lf 111057922768966) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 7527091324072197799966) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 747687708901818404) (lf 1876163) (lf 1876163))) (node (node (lf 1243039680132481045) (lf 3506553) (lf 90167201529878) (lf 1243039680132481045)) (node (lf 16174686383) (lf 1144052856904466556) (lf 16174686383) (lf 16174686383)) (node (lf 12322920488879407095882) (lf 8855364991469339918380) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1974385) (lf 141300800766022) (lf 1974385) (lf 1974385))) (node (node (lf 6862900449933387776138) (lf 918823944382414872) (lf 7748515301152875118618) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 9372026932528314974224) (lf 8120639529) (lf 8120639529)) (node (lf 14832803989) (lf 9372062995410194464846) (lf 14832803989) (lf 14832803989)) (node (lf 139653681987770) (lf 7231862342004387381256) (lf 139653681987770) (lf 139653681987770)))) (node (node (node (lf 188425) (lf 3309863) (lf 6272640659568023879692) (lf 188425)) (node (lf 100066833784994) (lf 810742501865848876) (lf 7453286339975785627690) (lf 100066833784994)) (node (lf 516145) (lf 8043618171436002656284) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 81371108483092) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3539279) (lf 8781397857995132813332) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 927851485340483656) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044953874766045380) (lf 8855355976573503766558) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361844068098120) (lf 90170758889508) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 1044928579017981974) (lf 7822122132367603810436)) (node (lf 837769598330101922) (lf 6715317483540607893520) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436448785) (lf 8855274923874838855732) (lf 5436448785) (lf 5436448785)) (node (lf 679987) (lf 115455969345569) (lf 679987) (lf 679987))) (node (node (lf 86322065875085) (lf 837759151358033948) (lf 7453232293481722200100) (lf 86322065875085)) (node (lf 33539064422427) (lf 6715326495137909162008) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901719) (lf 1157502079175065608) (lf 8120901719) (lf 8120901719)) (node (lf 17114718399) (lf 7748398197666958622728) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 92918464454789) (lf 3457327) (lf 801717704183922700) (lf 92918464454789)) (node (lf 101716168335525) (lf 1144021519279570988) (lf 8560235099588448108586) (lf 101716168335525)) (node (lf 1548449) (lf 9372080982320913285148) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 10805100566) (lf 14967038159) (lf 14967038159))) (node (node (lf 113261375783050) (lf 3408225) (lf 8560172037099036901396) (lf 113261375783050)) (node (lf 11142328850567662002218) (lf 1080976071694614604) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8043708269824413548682) (lf 8043618178033072422952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 141298385125414) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 819744752043212816) (lf 111055641034774) (lf 13745439023113)) (node (lf 12685058227) (lf 6862900443329807499280) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 9298140900131284402234) (lf 50033618231379) (lf 50033618231379)) (node (lf 16711868599) (lf 5682263782215928414216) (lf 16711868599) (lf 16711868599))) (node (node (lf 34636696870935) (lf 756694358199435294) (lf 7453367401470543560740) (lf 34636696870935)) (node (lf 12550824107) (lf 7379481339386699038744) (lf 12550824107) (lf 12550824107)) (node (lf 14564270233) (lf 141296371548168) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 945830694041993224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 3350935) (lf 8560235083095773691916) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 900827139937992756) (lf 945853785531105330) (lf 8560118009301034123428)) (node (lf 178126521434181) (lf 9371720695450234617886) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 765700457674129434) (lf 1827037) (lf 1827037))) (node (node (lf 114910844559497) (lf 3285391) (lf 801725399422943254) (lf 114910844559497)) (node (lf 16040583343) (lf 981902377450422358) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849541) (lf 7527055302971760164908) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856700463) (lf 1157552659529269298) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738724379) (lf 1116982327450206224) (lf 738675008532152346) (lf 50031738724379)) (node (lf 101717107957927) (lf 7822194185559232315408) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 9372026963314640552008) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712016089) (lf 882780298318888968) (lf 16712016089) (lf 16712016089))) (node (node (lf 1319071) (lf 954870333990141982) (lf 8560054953404329705510) (lf 1319071)) (node (lf 12685107373) (lf 6198817663272125448220) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 725164211797442572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 6567707499954620760076) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 873787397950750852) (lf 3440927) (lf 6567734521552385032204) (lf 873787397950750852)) (node (lf 8412526040113757855906) (lf 927848736896958504) (lf 1071947978161831974) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 8043555121041219354652) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 141296640294924) (lf 8389369885) (lf 8389369885))) (node (node (lf 86321394720901) (lf 3162443) (lf 6272631656766815633428) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 900822190994817082) (lf 127550597431366) (lf 8633913991695749628042)) (node (lf 57729259986953) (lf 7600896314765679738910) (lf 57729259986953) (lf 57729259986953)) (node (lf 128658162860194) (lf 801730896981164065) (lf 128658162860194) (lf 128658162860194))) (node (node (lf 117108257235091) (lf 3375485) (lf 882796790993436694) (lf 117108257235091)) (node (lf 11879653521) (lf 6346364587667236257808) (lf 11879653521) (lf 11879653521)) (node (lf 16040730831) (lf 9372062976718496792620) (lf 16040730831) (lf 16040730831)) (node (lf 111225898279995991999184976) (lf 141302814277702) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8043618171440365453450) (lf 981874339165716504) (lf 945840589646643226) (lf 8043618171440365453450)) (node (lf 12416639145) (lf 6420169582758764707864) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 9150666044325327929434) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498287898684) (lf 8781388844198808289288) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 581655) (lf 3506473) (lf 7453232280287582666764) (lf 581655)) (node (lf 31338833174565) (lf 900827139401121836) (lf 8781451913285289263146) (lf 31338833174565)) (node (lf 499745) (lf 9371783744745506291740) (lf 499745) (lf 499745)) (node (lf 6376087583) (lf 1157555956050935828) (lf 6376087583) (lf 6376087583))) (node (node (lf 10671497355) (lf 3391829) (lf 7453250299084138692628) (lf 10671497355)) (node (lf 103915460010125) (lf 963880284506996808) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874766045320) (lf 8043735266125826129950) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789388457) (lf 1157518573862993958) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230220957885309060) (lf 734172510832263184) (lf 97861232902166) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7600761199080276983824) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 16711852213) (lf 141303216980076) (lf 16711852213) (lf 16711852213))) (node (node (lf 121506572230797) (lf 918823944650850332) (lf 6567806592340562624548) (lf 121506572230797)) (node (lf 11584834534455804051482) (lf 7600770210677578252312) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 88519813021704) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 801715505160667144) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261111941) (lf 3277107) (lf 801717706734059532) (lf 110512261111941)) (node (lf 128104984289447) (lf 900827139535339566) (lf 7748515314347014651954) (lf 128104984289447)) (node (lf 2105529) (lf 7600815249972386922526) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 141300800765974) (lf 14966972575) (lf 14966972575))) (node (node (lf 10035244966473436856328) (lf 3514795) (lf 945837291111759892) (lf 10035244966473436856328)) (node (lf 131403519221931) (lf 1144026468625399884) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 8043681228427855724584) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 909820594022334506) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252200188107194376) (lf 900827137522073616) (lf 130849266253846) (lf 84628054252200188107194376)) (node (lf 101716973625493) (lf 7822131135164449013776) (lf 101716973625493) (lf 101716973625493)) (node (lf 1522266157846528083) (lf 9372026955618059157562) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16644751542) (lf 6567707497755597504520) (lf 16644751542) (lf 16644751542))) (node (node (lf 86441664369572614550798358) (lf 810737553727979550) (lf 909817289648947236) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 7379535382582227583000) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 1044909887320236040) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 7748542312855034740744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1663115) (lf 3473729) (lf 1071933684510982156) (lf 1663115)) (node (lf 8560118009301034107016) (lf 954862087988478004) (lf 909834881834991684) (lf 8560118009301034107016)) (node (lf 112713432342661) (lf 7600842271570151194654) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826977) (lf 84667093229594) (lf 1826977) (lf 1826977))) (node (node (lf 14161191059) (lf 3408241) (lf 945840589646282774) (lf 14161191059)) (node (lf 3288719401) (lf 1135024764781297750) (lf 3288719401) (lf 3288719401)) (node (lf 121509793800333) (lf 8043618180232095678508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648379043718479918) (lf 107756837699617) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1270064576834273307) (lf 734173610880778264) (lf 7453232287984164061210) (lf 1270064576834273307)) (node (lf 12819292339) (lf 7379508356586416799760) (lf 12819292339) (lf 12819292339)) (node (lf 12544200349672429617172) (lf 8855365009061525962828) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114833083) (lf 1044909887320145928) (lf 17114833083) (lf 17114833083))) (node (node (lf 1351843) (lf 1080953531370700830) (lf 801731997835083814) (lf 1351843)) (node (lf 12685058205) (lf 6715326497336932417564) (lf 12685058205) (lf 12685058205)) (node (lf 14967070875) (lf 747686058225090572) (lf 14967070875) (lf 14967070875)) (node (lf 3408153) (lf 7748299120674179547148) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13221568645) (lf 3178789) (lf 693631315676971020) (lf 13221568645)) (node (lf 1368103) (lf 981877088682983464) (lf 8560235097389424853030) (lf 1368103)) (node (lf 17114325179) (lf 6862999529118679597084) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 747686058761961492) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3293515) (lf 738671709997269012) (lf 112710479126669)) (node (lf 59926403964965) (lf 963872585778118714) (lf 8781695129655400267858) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 8855274911780210950174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876165) (lf 90170758578212) (lf 1876165) (lf 1876165))) (node (node (lf 99516339658901) (lf 3473789) (lf 1044926379994693654) (lf 99516339658901)) (node (lf 32439284441139) (lf 7379382255796850196496) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200842) (lf 9371864819434403758126) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111225898279994892218925104) (lf 1044946175029739594) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537051025429) (lf 1144003925751349272) (lf 909811794372542490) (lf 33537051025429)) (node (lf 12416622745) (lf 7526974227183351070744) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897094) (lf 9372081032898448162936) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2089087) (lf 747672309632122888) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2751602697) (lf 3244331) (lf 8781397853597086302220) (lf 2751602697)) (node (lf 57727649128485) (lf 954857689941966892) (lf 882798992701292586) (lf 57727649128485)) (node (lf 96718788214909369626001440) (lf 8855355975473992138780) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 91262015512598) (lf 8523604047) (lf 8523604047))) (node (node (lf 13892837521) (lf 3359067) (lf 801722102230433812) (lf 13892837521)) (node (lf 846773498580123788) (lf 1135017068199903304) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1486237360290627659) (lf 9298140884738121613342) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789159081) (lf 91268122722342) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3691192343) (lf 756694357259911184) (lf 97863783038998) (lf 3691192343)) (node (lf 11363464596172608782356) (lf 8855139796094808195088) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027432137) (lf 8855355991966666555450) (lf 14027432137) (lf 14027432137)) (node (lf 15369674933) (lf 6124949611188743929864) (lf 15369674933) (lf 15369674933))) (node (node (lf 121508719730837) (lf 963859940924637212) (lf 7748398213060121411620) (lf 121508719730837)) (node (lf 12685107379) (lf 8855148807692109463576) (lf 12685107379) (lf 12685107379)) (node (lf 14564384981) (lf 747672307484598280) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 801715507710803976) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 7748515293456293724172) (lf 110512261243017)) (node (lf 97318121808009) (lf 963865988708352046) (lf 909824986230341682) (lf 97318121808009)) (node (lf 9445588753034933305504) (lf 7379472335485979164702) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778273) (lf 141302814277654) (lf 778273) (lf 778273))) (node (node (lf 9731940489) (lf 3309929) (lf 7748542319452104507412) (lf 9731940489)) (node (lf 11745452199) (lf 1135020366734786638) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 9371864816135868874792) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 93469293772842) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 828750302635262088) (lf 927848735286345744) (lf 1044950569250865174) (lf 828750302635262088)) (node (lf 12685058213) (lf 9297870661063897497616) (lf 12685058213) (lf 12685058213)) (node (lf 8043744303020015894674) (lf 9298077857433082495048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756508728) (lf 8559955857719852957704) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 14966579355) (lf 878304192522305566) (lf 1071946878650204196) (lf 14966579355)) (node (lf 8389107771) (lf 7896107267041817853976) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625001034) (lf 141296371859464) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 8781596009781667708936) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3178821) (lf 765693303332192276) (lf 1155085)) (node (lf 163830319906859) (lf 1080962877555081268) (lf 1071964470836248644) (lf 163830319906859)) (node (lf 8412670170696942895236) (lf 6862999530218191224862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 945844442769276954) (lf 1810593) (lf 1810593))) (node (node (lf 945853788618653843) (lf 3506545) (lf 747687700647411734) (lf 945853788618653843)) (node (lf 3288702993) (lf 1144034163059310682) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769868) (lf 8855337969871575646252) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735759) (lf 909834881834975265) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194837147) (lf 878296495538143256) (lf 765696606296424474) (lf 120407194837147)) (node (lf 1515577) (lf 8855274904083629555728) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 9150666036628746534988) (lf 14832804051) (lf 14832804051)) (node (lf 17114685659) (lf 6567734519353361776648) (lf 17114685659) (lf 17114685659))) (node (node (lf 1351717) (lf 1144003926154002462) (lf 801732000385220646) (lf 1351717)) (node (lf 16980091037) (lf 7600770212876601507868) (lf 16980091037) (lf 16980091037)) (node (lf 14698504347) (lf 882782497342234636) (lf 14698504347) (lf 14698504347)) (node (lf 3522841) (lf 747674506507763724) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1335429) (lf 3391773) (lf 909804095509020684) (lf 1335429)) (node (lf 99517413531813) (lf 819747502097350696) (lf 8560172046994641551398) (lf 99517413531813)) (node (lf 4228341791) (lf 9150296715071022415900) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 909815644810723340) (lf 8389369947) (lf 8389369947))) (node (node (lf 1206988891270283277) (lf 3342661) (lf 945837291111366676) (lf 1206988891270283277)) (node (lf 102815948431499) (lf 918834390481076278) (lf 1071964470836559940) (lf 102815948431499)) (node (lf 5839118407) (lf 8855247890182446678046) (lf 5839118407) (lf 5839118407)) (node (lf 1712289) (lf 88521021685786) (lf 1712289) (lf 1712289))) (node (node (lf 46732801187861) (lf 3424633) (lf 909817289648668694) (lf 46732801187861)) (node (lf 11879702701) (lf 1135043456478969976) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330887) (lf 8043699245025388494892) (lf 61029271330887) (lf 61029271330887)) (node (lf 1144046262788374702) (lf 141300398391364) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 102815008776339) (lf 837759151089598488) (lf 801725403315453978) (lf 102815008776339)) (node (lf 3825639449) (lf 9298059812248247402512) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 9150666037728258162766) (lf 14564368581) (lf 14564368581)) (node (lf 139654890078394) (lf 6125057697579801018376) (lf 139654890078394) (lf 139654890078394)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7453223273088327909388) (lf 13221666949)) (node (lf 1324087980348211239) (lf 1144006675268616232) (lf 1071947978162143270) (lf 1324087980348211239)) (node (lf 17114325167) (lf 7379535384781250838556) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 909808493555621908) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 3408207) (lf 7453232284685629177876) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 1135009371618508858) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 8043681222930297585694) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 945846087204503585) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 3408255) (lf 93463186325526) (lf 117108525670533)) (node (lf 102816619602099) (lf 6346382602065745772560) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 9372062977818008420398) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731607728) (lf 1157555959674814538) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85837127663781805736280084) (lf 783715955829489692) (lf 6567788577942053109796) (lf 85837127663781805736280084)) (node (lf 9150418326558640242840) (lf 6346391613663047041048) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 17247862817) (lf 1777753) (lf 1777753)) (node (lf 2089199) (lf 8781397851398063046664) (lf 2089199) (lf 2089199)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 7748398199865981878284) (lf 40134926016521)) (node (lf 89464347826477860678582280) (lf 1116987276527599660) (lf 93465736691754) (lf 89464347826477860678582280)) (node (lf 2105535) (lf 9298140883638609985564) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 107756703195158) (lf 14967070927) (lf 14967070927))) (node (node (lf 13892968607) (lf 3293535) (lf 882786895523250196) (lf 13892968607)) (node (lf 61026049810471) (lf 963882481382768716) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410282221707) (lf 9371720700947792756776) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020815994978472) (lf 1044926379994693665) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 47832447049751) (lf 878297594512916496) (lf 1044942872669356054) (lf 47832447049751)) (node (lf 12416622771) (lf 6346391609265000529936) (lf 12416622771) (lf 12416622771)) (node (lf 16174948497) (lf 8855401027962940342330) (lf 16174948497) (lf 16174948497)) (node (lf 138553767657652) (lf 8559919828922833928200) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 8117414157133615939724) (lf 1116982328255512604) (lf 8560090981101837107236) (lf 8117414157133615939724)) (node (lf 12819325099) (lf 6862963498122637312024) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 1157532865501102088) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3391803) (lf 1071933684510670860) (lf 900812294652559497)) (node (lf 128104984289417) (lf 819754099167117364) (lf 7748542335944778924082) (lf 128104984289417)) (node (lf 46734412161093) (lf 8043555122140730982430) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 738675003700289562) (lf 729121) (lf 729121))) (node (node (lf 14027202705) (lf 3342701) (lf 738675003700232214) (lf 14027202705)) (node (lf 12819226791) (lf 1117009266760155220) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 9372026945722454507560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 97861232902177) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 981874338628845584) (lf 6272631660065350516762) (lf 1269787)) (node (lf 34638307680295) (lf 6862963493724590800912) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 8855419050058031251528) (lf 48933972369477) (lf 48933972369477)) (node (lf 2040025) (lf 747672307484508168) (lf 2040025) (lf 2040025))) (node (node (lf 270365) (lf 927831144039825438) (lf 7231889380094826070054) (lf 270365)) (node (lf 8389107757) (lf 9372026936926361485336) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 76968028717068) (lf 14832853203) (lf 14832853203)) (node (lf 3490065) (lf 6051198665889813790732) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 6051225687487578062860) (lf 1597579)) (node (lf 99517413499013) (lf 918826693899681832) (lf 945847186716409894) (lf 99517413499013)) (node (lf 8523341879) (lf 8043537106642709839900) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1157552656979132428) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049483) (lf 3457353) (lf 693635711173345300) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 981884785264377910) (lf 1044950569250865222) (lf 8633913991695816810658)) (node (lf 48933166964805) (lf 8043600158137004769310) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 1157516374705487908) (lf 1876131) (lf 1876131))) (node (node (lf 1243039680132513813) (lf 3539321) (lf 1071946878649925654) (lf 1243039680132513813)) (node (lf 11879686313) (lf 5756068777307456864272) (lf 11879686313) (lf 11879686313)) (node (lf 12322920488879407095878) (lf 9298086849239174463532) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856946281) (lf 115454224416801) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8043492070650799079562) (lf 927831143637172248) (lf 882790196608270362) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 5829873772398985314328) (lf 8120639513) (lf 8120639513)) (node (lf 14295802005) (lf 9372026969911710318676) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 738665110377365512) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319497) (lf 3408169) (lf 6567788564747913576460) (lf 319497)) (node (lf 100067236438178) (lf 819749701120606252) (lf 7748434245155675324458) (lf 100067236438178)) (node (lf 516129) (lf 8855274910680699322396) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 88520619032596) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980976582794) (lf 3162451) (lf 6567806583544469602324) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 954873083104755784) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211803272) (lf 9371864810638310735902) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1621361844068098088) (lf 141298250907684) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7822230220957885309074) (lf 3539327) (lf 93465736462358) (lf 7822230220957885309074)) (node (lf 819754100241744018) (lf 6862891436130552741904) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7583965257) (lf 8855337974269622157364) (lf 7583965257) (lf 7583965257)) (node (lf 16980582629) (lf 141301337915474) (lf 16980582629) (lf 16980582629))) (node (node (lf 103914386186389) (lf 878304192388087836) (lf 7748380198661611896868) (lf 103914386186389)) (node (lf 34638576050203) (lf 6862900447727854010392) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 725160912994074632) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 8560054936911655288840) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110510650499205) (lf 3506479) (lf 7453286323483111211020) (lf 110510650499205)) (node (lf 92919941079177) (lf 810743601377476654) (lf 945849387484594218) (lf 92919941079177)) (node (lf 2105533) (lf 6420223629252828135454) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 17247551510) (lf 17114587351) (lf 17114587351))) (node (node (lf 113261375897744) (lf 3440993) (lf 882786898073387028) (lf 113261375897744)) (node (lf 11142328850567662002214) (lf 1117004868713644108) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8634004080183119200394) (lf 8855274917277769089064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 93463186325537) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945329673) (lf 837759150552727568) (lf 115454224416790) (lf 48929945329673)) (node (lf 99517816152213) (lf 7379409277394614468624) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9371927876426256826426) (lf 5839167571) (lf 5839167571)) (node (lf 17114521783) (lf 6051198663690790535176) (lf 17114521783) (lf 17114521783))) (node (node (lf 52228882915351) (lf 774708756708950046) (lf 7748515306650433257508) (lf 52228882915351)) (node (lf 12550824091) (lf 7379508360984463310872) (lf 12550824091) (lf 12550824091)) (node (lf 16711884953) (lf 909815644542287880) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 1044909887320539144) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624254603) (lf 3375425) (lf 945832894810177548) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 918833290969448500) (lf 8781596032871411892274) (lf 8560081976655523119240)) (node (lf 178126521466949) (lf 6641611579735509680158) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 801729254693158938) (lf 1827033) (lf 1827033))) (node (node (lf 7674638256168252833928) (lf 3309935) (lf 882790193923571734) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 981902379597906006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 8855256905078282829868) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 141299190431794) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50031738740763) (lf 1134996725959720976) (lf 6272640667264605274138) (lf 50031738740763)) (node (lf 12416639155) (lf 8043555114444149587984) (lf 12416639155) (lf 12416639155)) (node (lf 12544200349672429731908) (lf 9298276015816687157320) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16711884985) (lf 74771488489480) (lf 16711884985) (lf 16711884985))) (node (node (lf 1319069) (lf 963859941058854942) (lf 765703203366191142) (lf 1319069)) (node (lf 12685107357) (lf 6346391615862070296604) (lf 12685107357) (lf 12685107357)) (node (lf 14967070931) (lf 738667307118895116) (lf 14967070931) (lf 14967070931)) (node (lf 3293461) (lf 7231790286609372577804) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 9463472261) (lf 3473695) (lf 693631313126834188) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 954855490918711336) (lf 7748542329347709157414) (lf 8412490009117514285188)) (node (lf 12819325111) (lf 8855211860285916020764) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 88520618328084) (lf 14832853205) (lf 14832853205))) (node (node (lf 95117487743109) (lf 3195211) (lf 6567779561946705330196) (lf 95117487743109)) (node (lf 1417261) (lf 900827140340645946) (lf 130849266565190) (lf 1417261)) (node (lf 57729259970569) (lf 7822257243650597011486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 801730904430362660) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626131) (lf 3391869) (lf 91264163037206) (lf 99516339626131)) (node (lf 16174686377) (lf 6420151563962208682000) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 9372080991117006307372) (lf 14966972619) (lf 14966972619)) (node (lf 111225898279995991999184944) (lf 10805411910) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8043618172539877081226) (lf 1080953530968047640) (lf 1044919782925189146) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 6641530511643681980440) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 9372026973210245202010) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025498287898684) (lf 6272640657369000624136) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 581671) (lf 3522857) (lf 7748380185467472363532) (lf 581671)) (node (lf 22542605918217) (lf 918828892922937388) (lf 882798990151155754) (lf 22542605918217)) (node (lf 466993) (lf 8043681221830785957916) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 88521021014038) (lf 6376054863) (lf 6376054863))) (node (node (lf 11745239179) (lf 3424597) (lf 7748398204264028389396) (lf 11745239179)) (node (lf 6936768500368374268044) (lf 1080973872671359048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 8043744273325080887326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1157532867514368038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080579607) (lf 878287698908119056) (lf 909824986230177814) (lf 2080579607)) (node (lf 33538661834789) (lf 7822122127965194256400) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 8855274924974350483510) (lf 14027448521) (lf 14027448521)) (node (lf 16980418773) (lf 5460866824533992112136) (lf 16980418773) (lf 16980418773))) (node (node (lf 121508719730843) (lf 927831143905607708) (lf 7231889378995314442276) (lf 121508719730843)) (node (lf 11584834534455803985946) (lf 7822131139562495524888) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901705) (lf 74775447912456) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 7453286321284087955464) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001391241) (lf 3309875) (lf 8781451896792614846476) (lf 92919001391241)) (node (lf 101716168335497) (lf 918829992434565166) (lf 8560172053591711318066) (lf 101716168335497)) (node (lf 1450145) (lf 7895963155152276619294) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 115459526115350) (lf 17114587295) (lf 17114587295))) (node (node (lf 10035389090458612408332) (lf 3539297) (lf 1044916484390305812) (lf 10035389090458612408332)) (node (lf 11879702695) (lf 954876381639639118) (lf 11879702695) (lf 11879702695)) (node (lf 51132458688581) (lf 8855337967672552390696) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 1157536166317735978) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715094446217) (lf 918823943845543952) (lf 945866977925742614) (lf 101715094446217)) (node (lf 12416622757) (lf 7895918111459421437968) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 9372080998813587701818) (lf 120410953392339) (lf 120410953392339)) (node (lf 17047404726) (lf 7231790284410349322248) (lf 17047404726) (lf 17047404726))) (node (node (lf 10551960982613844549658) (lf 878300893987373086) (lf 945846087204782116) (lf 10551960982613844549658)) (node (lf 4094124085) (lf 8043618169236979400728) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 1044923633363648520) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 8560199052099731406856) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476885643) (lf 3506497) (lf 693635708220522516) (lf 11476885643)) (node (lf 1400875) (lf 954870335466537012) (lf 945863679390826564) (lf 1400875)) (node (lf 8412670172896167502018) (lf 7822203200455068467230) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 88521021374490) (lf 1810649) (lf 1810649))) (node (node (lf 12013756563) (lf 3441009) (lf 1044919782924828694) (lf 12013756563)) (node (lf 3288719377) (lf 1144031964036055126) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769924) (lf 8855274919476792344620) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584177088541343790) (lf 107762944622660) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 87421711769747) (lf 878288798956634136) (lf 747682207786909722) (lf 87421711769747)) (node (lf 12282388647) (lf 7379517363785671557136) (lf 12282388647) (lf 12282388647)) (node (lf 119311307530437) (lf 9298086866831360507980) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980467931) (lf 74774038626312) (lf 16980467931) (lf 16980467931))) (node (node (lf 1368227) (lf 1080971123556745246) (lf 7453286337776762372134) (lf 1368227)) (node (lf 16980091061) (lf 6862900449926877265948) (lf 16980091061) (lf 16980091061)) (node (lf 14698569931) (lf 765700456734605324) (lf 14698569931) (lf 14698569931)) (node (lf 3424537) (lf 666609717912698892) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 10000375941) (lf 3195173) (lf 6125057699778824273932) (lf 10000375941)) (node (lf 30239724216359) (lf 981891932425502760) (lf 945847188461338662) (lf 30239724216359)) (node (lf 12819292335) (lf 8043591149838238384156) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1157516373631746068) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3342667) (lf 6272640663966070390804) (lf 112711552868493)) (node (lf 59926403964941) (lf 981886984287633466) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 9150422816960100646942) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876133) (lf 141298250596388) (lf 1876133) (lf 1876133))) (node (node (lf 117108525703317) (lf 3506557) (lf 91266713174038) (lf 117108525703317)) (node (lf 3691421747) (lf 7526956208386795044880) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9150512897748741242926) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 1157552661139882058) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 33537051025421) (lf 734173611149213724) (lf 8560235090792355086362) (lf 33537051025421)) (node (lf 16711622837) (lf 7600761203478323494936) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656798742) (lf 141296371245064) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1720445434923434078) (lf 7453232278088559411208) (lf 1720445434923434078) (lf 1720445434923434078)))) (node (node (node (lf 4899086345) (lf 3260715) (lf 6567806579146423091212) (lf 4899086345)) (node (lf 57728185999397) (lf 954870334929666092) (lf 8781532978078582079530) (lf 57728185999397)) (node (lf 1564861) (lf 9371864809538799108124) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 91270269943830) (lf 6375989279) (lf 6375989279))) (node (node (lf 13892968593) (lf 3391835) (lf 7453286327881157722132) (lf 13892968593)) (node (lf 846771849111306380) (lf 1144024267454660680) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 181424653697099) (lf 9371927861033094037534) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835670185) (lf 141298384814118) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838675991) (lf 878294295977984016) (lf 1071954575231434774) (lf 5838675991)) (node (lf 11363464594523139899412) (lf 9150287701274697891856) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16174948557) (lf 9371864826031473524794) (lf 16174948557) (lf 16174948557)) (node (lf 138555109966036) (lf 6567671468958578475016) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 8560054952304818077732) (lf 121508719730829)) (node (lf 12685107371) (lf 9297870665461944008728) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 747686057956655112) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 8781451894593591590920) (lf 2105585) (lf 2105585)))) (node (node (node (lf 756688309946753156) (lf 3359031) (lf 909804095509413900) (lf 756688309946753156)) (node (lf 128104984289445) (lf 1080959579020197934) (lf 945853783786176562) (lf 128104984289445)) (node (lf 1614019) (lf 7527046288075924013086) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 7248027670) (lf 761945) (lf 761945))) (node (node (lf 11879456909) (lf 3178861) (lf 909808495837659156) (lf 11879456909)) (node (lf 131403384971431) (lf 1144027565989544014) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 8855364989270316662824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441600868428) (lf 141298653560874) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 972865490711117960) (lf 954852740864573456) (lf 115455969345558) (lf 972865490711117960)) (node (lf 12685058197) (lf 9371657637358869921808) (lf 12685058197) (lf 12685058197)) (node (lf 963886882651390098) (lf 9371864833728054919240) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693423836756377656) (lf 666607518889443336) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 14966841503) (lf 900809546275553310) (lf 909817291930681380) (lf 14966841503)) (node (lf 4094074925) (lf 8043681219631762702360) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955625000986) (lf 1157555955245629448) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3375377) (lf 1044909887589253128) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 801722100888027156) (lf 24740957921293)) (node (lf 163831125213227) (lf 1116991674574110772) (lf 909834884116725828) (lf 163831125213227)) (node (lf 8412670172895966150788) (lf 7379508364282998194206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 1157540563290570778) (lf 1777873) (lf 1777873))) (node (node (lf 1220629) (lf 3539313) (lf 765702099425329174) (lf 1220629)) (node (lf 7583703085) (lf 1117024659922944112) (lf 7583703085) (lf 7583703085)) (node (lf 990904631520952460) (lf 9150485875051465343020) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735727) (lf 1157536168062566468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102814874558611) (lf 783715955561054232) (lf 8781415875692177211418) (lf 102814874558611)) (node (lf 3825655861) (lf 7822320286348798918672) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 9372026965513663807564) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114685627) (lf 693629114103578632) (lf 17114685627) (lf 17114685627))) (node (node (lf 29140078370853) (lf 774711505823563816) (lf 8781451911086266007590) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 7822131141761518780444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8191345281055680184474) (lf 882794047046451212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162395) (lf 765688905285681164) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 1597573) (lf 3440925) (lf 945832893064855564) (lf 1597573)) (node (lf 95119098552453) (lf 837761900606865448) (lf 882796793678037030) (lf 95119098552453)) (node (lf 8523341883) (lf 9297870667660967264284) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 1157536164304470028) (lf 6241869853) (lf 6241869853))) (node (node (lf 1207006483456327693) (lf 3162439) (lf 1044916484389912596) (lf 1207006483456327693)) (node (lf 129205167038635) (lf 927841589735833654) (lf 945866977925742662) (lf 129205167038635)) (node (lf 1468220762757857351) (lf 6863008537417445982238) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 1071945232335880218) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1243022086335823893) (lf 3449251) (lf 945846087204503574) (lf 1243022086335823893)) (node (lf 11879702697) (lf 1144050655733727352) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465414) (lf 8855355984270085161004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913600174) (lf 1157555959272161348) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407194820755) (lf 878304192119652376) (lf 882790194058133530) (lf 120407194820755)) (node (lf 8120639541) (lf 8043699229632225706000) (lf 8120639541) (lf 8120639541)) (node (lf 14564368533) (lf 9298239990318203011150) (lf 14564368533) (lf 14564368533)) (node (lf 139654889947322) (lf 6272631650169745866760) (lf 139654889947322) (lf 139654889947322)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 7748371178268217606156) (lf 13221798021)) (node (lf 100617059377319) (lf 1144021519011135528) (lf 7231925411090868355114) (lf 100617059377319)) (node (lf 17114325151) (lf 7527109337371195686940) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 909815645347594260) (lf 16980353181) (lf 16980353181))) (node (node (lf 6346382602072256233604) (lf 3457359) (lf 7748380189865518874644) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 918844286085726280) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 9298059819944828796958) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 1157552658589745188) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3441023) (lf 909820588183601174) (lf 117110136348821)) (node (lf 100617462112403) (lf 6420169578360718196752) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436448841) (lf 9372080992216517935150) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464106941382832) (lf 1044950569250865185) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736280076) (lf 810737553593761820) (lf 7231871364596804927524) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 6420178589958019465240) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 725156514947497992) (lf 5973401685) (lf 5973401685)) (node (lf 2089183) (lf 6567806576947399835656) (lf 2089183) (lf 2089183)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 765688909715030028) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 1135001675037114412) (lf 1071950177185087530) (lf 89464347826477860678565896)) (node (lf 1548473) (lf 9371927859933582409756) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 107762944606230) (lf 17114587355) (lf 17114587355))) (node (node (lf 95668115996810) (lf 3318163) (lf 7453367392674450538516) (lf 95668115996810)) (node (lf 61027123585067) (lf 981896879892283468) (lf 61027123585067) (lf 61027123585067)) (node (lf 129207314800843) (lf 9371756729744811786280) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621220008) (lf 1044926383820439590) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5838921751) (lf 810737552788455440) (lf 107759387836438) (lf 5838921751)) (node (lf 103915996995749) (lf 6420178585559972954128) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 8855419042361449857082) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114800343) (lf 630578721870413832) (lf 17114800343) (lf 17114800343))) (node (node (lf 8117414157133615890572) (lf 1134996726765027356) (lf 801730900873592868) (lf 8117414157133615890572)) (node (lf 12819325083) (lf 7527046284777389129752) (lf 12819325083) (lf 12819325083)) (node (lf 14564368537) (lf 88519813414920) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 8781532959386884407304) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 3506491) (lf 7748542315054057996300) (lf 1155211)) (node (lf 128105521160329) (lf 837768497676632116) (lf 909824988512075826) (lf 128105521160329)) (node (lf 1459212463857270853) (lf 8855211861385427648542) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 663585) (lf 738678859909857306) (lf 663585) (lf 663585))) (node (node (lf 97316510998665) (lf 3162479) (lf 747682203089190934) (lf 97316510998665)) (node (lf 131404458746023) (lf 1135023665269669972) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 9372062974519473537064) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 97867339972658) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 32437673631771) (lf 981891930814890000) (lf 6567779565245240213530) (lf 32437673631771)) (node (lf 30239992635415) (lf 7379472327789397770256) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 9150666034429723279432) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039993) (lf 765686706262425608) (lf 2039993) (lf 2039993))) (node (node (lf 270361) (lf 927848736225869854) (lf 765703200816054310) (lf 270361)) (node (lf 8389107741) (lf 9372062965723380514840) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 88520081457164) (lf 14832853195) (lf 14832853195)) (node (lf 3522833) (lf 6124985642184786214924) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 6125012663782550487052) (lf 1335443)) (node (lf 125906229502117) (lf 918841537642201128) (lf 1044926379994955814) (lf 125906229502117)) (node (lf 4228243487) (lf 6862963500321660567580) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 76973061971980) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093899) (lf 3490121) (lf 693635713723482132) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 1116992774085738550) (lf 115455969345606) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 7379535385880762466334) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 765702107411333156) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3187075) (lf 765703198936973334) (lf 86321931657363)) (node (lf 11879686289) (lf 5829855753602429288464) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967755) (lf 9371873825534146887724) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 115459526115398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8043618172539944263826) (lf 954852741401444376) (lf 8781532969282489057306) (lf 8043618172539944263826)) (node (lf 94300641405253634983526424) (lf 6198808653873847435288) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8117540287063797563540) (lf 9372081013107238862932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711438235534458940) (lf 7453223270889304653832) (lf 1711438235534458940) (lf 1711438235534458940)))) (node (node (node (lf 581641) (lf 3424553) (lf 7231871351402665394188) (lf 581641)) (node (lf 1384489) (lf 837764099630121004) (lf 8560090984400371990570) (lf 1384489)) (node (lf 1056831) (lf 9150422815860589019164) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 141297177165844) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980775231620) (lf 3227987) (lf 7231889370199221420052) (lf 7527046286980775231620)) (node (lf 103915460059277) (lf 954873085252239432) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249731208) (lf 8043708244528061857822) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621357445551554600) (lf 1157555957124677668) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7822230218758660702340) (lf 734170311808974864) (lf 1071950177184858134) (lf 7822230218758660702340)) (node (lf 837768498751226002) (lf 7379400270195359711248) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 16980582613) (lf 141302814310504) (lf 16980582613) (lf 16980582613))) (node (node (lf 121506572230805) (lf 900809546141335580) (lf 8560036937906308562980) (lf 121506572230805)) (node (lf 32439015923739) (lf 7379409281792660979736) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 666607520298729480) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 8781415865796572561416) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325701) (lf 3522863) (lf 7748434228663000907788) (lf 92919001325701)) (node (lf 128104447402149) (lf 837765199141748782) (lf 882803388197666866) (lf 128104447402149)) (node (lf 1515697) (lf 6862945487022662680606) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 111055640731670) (lf 14967038111) (lf 14967038111))) (node (node (lf 113261375897738) (lf 3473761) (lf 8781532965983954173972) (lf 113261375897738)) (node (lf 97318524510375) (lf 1135019267223158860) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634058123378647646346) (lf 7527172394363048755240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 93469293461546) (lf 1925323) (lf 1925323))) (node (node (lf 84628054252200188107210772) (lf 878304191582781456) (lf 127550328717334) (lf 84628054252200188107210772)) (node (lf 12148170917) (lf 7526983229984559317008) (lf 12148170917) (lf 12148170917)) (node (lf 6107603027) (lf 9150666026733141884986) (lf 6107603027) (lf 6107603027)) (node (lf 17047683286) (lf 6124985639985762959368) (lf 17047683286) (lf 17047683286))) (node (node (lf 52231030431771) (lf 878296495940796446) (lf 8560172045895129923620) (lf 52231030431771)) (node (lf 12550758555) (lf 7379517368183718068248) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 1157536164036034568) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 74774039019528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 3408193) (lf 8781596011980690964492) (lf 1269899)) (node (lf 8560118005452542083208) (lf 918841538447507508) (lf 1044932977333436466) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 7379481342685233922078) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 882790193923629082) (lf 1827025) (lf 1827025))) (node (node (lf 10403094675) (lf 3342703) (lf 84667093172246) (lf 10403094675)) (node (lf 1450033) (lf 1080981569252753494) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 7379535393577343860780) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740367253582) (lf 1071954575231434785) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1270046982769180699) (lf 734172511369134104) (lf 7231871359099246788634) (lf 1270046982769180699)) (node (lf 12416639143) (lf 9150359758868735950864) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 9372062992111659581512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114833131) (lf 909801896485765128) (lf 17114833131) (lf 17114833131))) (node (node (lf 1319065) (lf 981874339568369694) (lf 8781415882289246978086) (lf 1319065)) (node (lf 16980091067) (lf 6420178592157042720796) (lf 16980091067) (lf 16980091067)) (node (lf 14967070923) (lf 738678858970333196) (lf 14967070923) (lf 14967070923)) (node (lf 3326229) (lf 666609715362562060) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 10000343173) (lf 3490079) (lf 7453178237092054122508) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 954870334661230632) (lf 8560199068592405823526) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 9297933718055750565916) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 725164212334313492) (lf 14832853197) (lf 14832853197))) (node (node (lf 112709673787525) (lf 3244363) (lf 738671707447132180) (lf 112709673787525)) (node (lf 33538124898341) (lf 918836589504331834) (lf 8560235117180634153034) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 7896044219945569435678) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 882795691481792545) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 3416479) (lf 909818389160312854) (lf 117108525670547)) (node (lf 16174686353) (lf 6641512492847125954576) (lf 16174686353) (lf 16174686353)) (node (lf 16040714443) (lf 8043618181331607306286) (lf 16040714443) (lf 16040714443)) (node (lf 111225898279995991998988336) (lf 17247862854) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1286173) (lf 1116982327987077144) (lf 84669643669530) (lf 1286173)) (node (lf 16711622839) (lf 6862891440528599253016) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 9372063014101892137072) (lf 52232641470535) (lf 52232641470535)) (node (lf 2072797) (lf 6567788562548890320904) (lf 2072797) (lf 2072797)))) (node (node (node (lf 1122313) (lf 3162411) (lf 8560036924712169029644) (lf 1122313)) (node (lf 57727112241189) (lf 918841537910636588) (lf 7453367404769078444074) (lf 57727112241189)) (node (lf 466977) (lf 9150485866255372320796) (lf 466977) (lf 466977)) (node (lf 8523604055) (lf 90162369667094) (lf 8523604055) (lf 8523604055))) (node (node (lf 13892722827) (lf 3539285) (lf 765693307761541140) (lf 13892722827)) (node (lf 846773498580123812) (lf 1080973874818842696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 8855419026968287068190) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 91264163037217) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 30238650343447) (lf 734173610343907344) (lf 945853783786012694) (lf 30238650343447)) (node (lf 29140480991253) (lf 7895909104260166680592) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 8043681238323460374586) (lf 16174948559) (lf 16174948559)) (node (lf 16980418741) (lf 630578716099051528) (lf 16980418741) (lf 16980418741))) (node (node (lf 103914386137229) (lf 927848736091652124) (lf 765702101304426532) (lf 103914386137229)) (node (lf 103916399648939) (lf 7895918115857467949080) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 725164211529007112) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 7748434226463977652232) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187435657) (lf 3375413) (lf 882782497476739084) (lf 110511187435657)) (node (lf 128105521160359) (lf 927837191689322542) (lf 882803390747803698) (lf 128105521160359)) (node (lf 2105521) (lf 8043537107742221467678) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 127550328414230) (lf 778333) (lf 778333))) (node (node (lf 10035389090458612408328) (lf 3211625) (lf 81371108786196) (lf 10035389090458612408328)) (node (lf 16040468655) (lf 1080977171206242382) (lf 16040468655) (lf 16040468655)) (node (lf 59928551710789) (lf 9298059825442386935848) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 1044928582843695146) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119307280490633) (lf 918841536031588368) (lf 1044946171204288534) (lf 119307280490633)) (node (lf 12416622741) (lf 8043492064049366286352) (lf 12416622741) (lf 12416622741)) (node (lf 120410953375891) (lf 8855355999663247949896) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 666607516339306504) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549654) (lf 819744752982736926) (lf 1044925280483328036) (lf 10551960982613844549654)) (node (lf 4094124077) (lf 8855274908481676066840) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 1157552656710696968) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 8560235080896750436360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 738671705165316116) (lf 13624369291)) (node (lf 32438747504683) (lf 963869287243235380) (lf 1044942872669372484) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 8043564129339985739806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 909811792090505242) (lf 1810641) (lf 1810641))) (node (node (lf 14161240211) (lf 3457393) (lf 84669643309078) (lf 14161240211)) (node (lf 7583703087) (lf 1117012565295038554) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 7527172396562072010796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740299874350) (lf 107760797139012) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87421711769739) (lf 756694357796782104) (lf 6567806586843004485658) (lf 87421711769739)) (node (lf 12819292327) (lf 7527109330774125920272) (lf 12819292327) (lf 12819292327)) (node (lf 14564368595) (lf 9371873843126332932172) (lf 14564368595) (lf 14564368595)) (node (lf 16980467899) (lf 1071931485487022088) (lf 16980467899) (lf 16980467899))) (node (node (lf 1400995) (lf 1116982328389730334) (lf 7748434242956652068902) (lf 1400995)) (node (lf 12684992669) (lf 7379409283991684235292) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1157518572118163468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 693631310174011404) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11074117765) (lf 3227941) (lf 6567779557548658819084) (lf 11074117765)) (node (lf 3154452519) (lf 1080956280485314600) (lf 8781596026274342125606) (lf 3154452519)) (node (lf 12819292319) (lf 6863008536317934354460) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 801729254290505748) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3457357) (lf 6567788569145960087572) (lf 95118293049477)) (node (lf 59926403915789) (lf 981891933633462330) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9297996769550045495326) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 909817289648668705) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3539325) (lf 1071947978161569814) (lf 117108257235077)) (node (lf 3959857203) (lf 9297843639466133225488) (lf 3959857203) (lf 3959857203)) (node (lf 5436465229) (lf 8855419035764380090414) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 111057922768929) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51129237069837) (lf 878288799225069596) (lf 945840591391571994) (lf 51129237069837)) (node (lf 12416524441) (lf 8043483061248158040088) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 88520619204628) (lf 14564384979) (lf 14564384979)) (node (lf 1720445434923434046) (lf 7748380183268449107976) (lf 1720445434923434046) (lf 1720445434923434046)))) (node (node (node (lf 4899282953) (lf 3309867) (lf 7231889365801174908940) (lf 4899282953)) (node (lf 57727112224777) (lf 963864889196724268) (lf 909820588183830570) (lf 57727112224777)) (node (lf 1564857) (lf 8043735265026314502172) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 93461307203606) (lf 8523603999) (lf 8523603999))) (node (node (lf 11745353867) (lf 3490139) (lf 8560090972305744085012) (lf 11745353867)) (node (lf 846773498580074636) (lf 1144024269602144328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 181425459003467) (lf 9298239963929923944478) (lf 181425459003467) (lf 181425459003467)) (node (lf 1117024664621449416) (lf 909818394999078950) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 47832447000599) (lf 774708755769425936) (lf 107756837699606) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 9297861653864642740240) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027432081) (lf 8855364999165921312826) (lf 14027432081) (lf 14027432081)) (node (lf 138555109966004) (lf 7231754255613330292744) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 6936696433977169445004) (lf 981874339434151964) (lf 8781415881189735350308) (lf 6936696433977169445004)) (node (lf 12685107355) (lf 6641584554839210524696) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 1157516372826439688) (lf 16711885015) (lf 16711885015)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900803498022609028) (lf 3424567) (lf 945832893065248780) (lf 900803498022609028)) (node (lf 101716168319113) (lf 1116988376039227438) (lf 1044932977064722482) (lf 101716168319113)) (node (lf 1663171) (lf 7600833264370896437278) (lf 1663171) (lf 1663171)) (node (lf 761889) (lf 10805411862) (lf 761889) (lf 761889))) (node (node (lf 14026940557) (lf 3195245) (lf 8560235087493820203028) (lf 14026940557)) (node (lf 12819226795) (lf 963886879429279828) (lf 12819226795) (lf 12819226795)) (node (lf 59929625468997) (lf 9150512894450206359592) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639378441600868396) (lf 1071950180607967274) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 972878685320454292) (lf 954870333050617872) (lf 1071972167417741334) (lf 972878685320454292)) (node (lf 12148056213) (lf 6346436645261274316816) (lf 12148056213) (lf 12148056213)) (node (lf 981901281160872082) (lf 8855365006862502707272) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872528070709319761976) (lf 8781316786604770230280) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 999903581619609754) (lf 900827138461597726) (lf 945846088949710884) (lf 999903581619609754)) (node (lf 4094074909) (lf 7822338305145354944536) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955624935450) (lf 725160913262510092) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408145) (lf 8781695088973470040072) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 882786895388655636) (lf 42333143965709)) (node (lf 163831125229611) (lf 1135006073083625524) (lf 8560235113882099269700) (lf 163831125229611)) (node (lf 47834058006599) (lf 7600869293167915466782) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1044923634571608090) (lf 2105561) (lf 2105561))) (node (node (lf 29139004497941) (lf 3252619) (lf 801730896981164054) (lf 29139004497941)) (node (lf 3288670225) (lf 1135039058432458864) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989720716) (lf 9298059827641410191404) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507191861423) (lf 945863679390810145) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 120407060603027) (lf 878297595049787416) (lf 7231925402294775332890) (lf 120407060603027)) (node (lf 3825655849) (lf 7896107262643771342864) (lf 3825655849) (lf 3825655849)) (node (lf 14295916741) (lf 9372062994310682837068) (lf 14295916741) (lf 14295916741)) (node (lf 17114554555) (lf 7748326140072920563720) (lf 17114554555) (lf 17114554555))) (node (node (lf 160531650773029) (lf 783718705078321192) (lf 882796791127900198) (lf 160531650773029)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1157532865769537548) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 801717702841516044) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p40971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21663dd87b71afe0e1c3dc8d8107c21ef46be830303d22b4c56887ad10de10ec0be80131a7a05d42028cac841b1eec3db8d7f070e1ee46c083e10f7a35f4298830303d2081c03d81fb067e21643e387df01a9081e0fd87bb0f6e35fc3dc8d810f7a35f433f867908b2115c229844d041a1a8435186a51aba336c7068b8903d23ca415d8207040a082469783e127aa071c61e93d704e2058c5f092a301fe38cc3868e2ea7af0e1c01b805b17c216e407f8153067e4d143f953d58f761edc6bf83870f7236041f087bd1afa1a9466d86a31aba2b4c07e833f10b21f1c3f993d5006e016c5f085b902a54f5635086830cfe12d42c6847ca5471b349514f298f6e1eec6bf87bd1afa08343518d5d0d4a336c7068b8915a21ee46c0867908b2113468486d71c2601f434e8c3d038e0d7c01182189c1b1a0c22c845700b203b2106c20d0f6e383469786990f761ef433c8459089a0d7c0e38c3d1e521b029e9c16317c13ca63db8e0d1a5e08343dc8d810f7a35f4341845908ae081410582631a1203b46cd8b889c1b1eec3dc8333041a1a6439f420d8d3a113422b87b70f7a35f43dc8d811e5e1b5c68482bb1c1a2b4c56887bb0cf211649678eeb0e7e08341af81c71c5230f40cc8e8100ea1cac79493d181ee004a9e7c469279b4e7c0ff53cb900a245c3f948f78f9623da9e4c457089a0afc03582b69b37065c14a86d700fa02c47094d138f7a1eec3dc87b71b36365c68986d5013a35fa6e5cdcb1b8a123c6eb488d91f2223241ac7cf10694f1e33f845908a6057a9e2c69b08f54f0e3dd87b927831a6c39e53bf8d2a1b029dec0a300254eee34a93b98f761ee439e53b7829639829dac1c5276701dc00953b1860614c438d53af87c21e529d6c3e70c261d843ca93ab92064ea648b8914a74f15c44598902a74b11b49d1c88527432094101539f9046220e4638882a73b216c48389188ff71f3c3fd539b840a09aa9ccc7bb0f6e1d429cbc61303514e569898902a7273b7470982991d594e4633c8459089a071c07781c4a71f01d4009433183f20f34198538d9dba3ccc1628ecaa59f1a74967538b80de06529c4c3cd03154e1e341867f0042005425a52bb88c24aea9c2c0f700de004a9c1c7b70ca21a1a9c0c61b030607129bfc30d040a4d8e9ae9362981f303c1ed83d7182d303e60783e518614df621d875f269e21c20bec18102fa004a198c0f50661234633488d10ae54dee3d7860126ef19a49bb87a0a6f319a43d19377a68e23220c8c1ed03214dd623085a28323186c0c849219242248c489537383da0fb420a845a865f10741979354a6e31a6410b536f860a0aea0c8c6450d0d063e0c88009031d37fe6fe8dff08b54db6237861d09ed4dae35a86928e531ef4394536990de10ea9b3c70d0de54d9626184faa6c708b4134536188ba11ea9afc7a126934d2421d535d83e607d4134535b83f20cba9acc069014d2f9e3d787b317cd4d5e3e788d4a6ab089c1bc53538f5e1ecc67353518ebe4d3e3e489049c3b19a440289171195068670e81a0a69b07b431280a50389234646588b3922e22ca450c7cd11a219a2423c60f0db60a94272884711a622829a5c43b0f464d264369347924624829a2c91710b14d0e3e389030eb91ffe47f87fea6831a5c23d533f87860dc41954def9be237bc22d533d83de058433f845aa67706a419f88072673241c42d53378da21a4a99ac3f1061a116a0adc1ef02b53876405843b0f9a21d270dce1b1c3a116a759ceb11d66116a999c41507a14cc60f983530496085a997c4610afe157a996c1f9069e0caa995c5c702c14ca61a68128a64f12f4964827ca64b1a6c349532383f20d3c196416183de0582457c83b115d4c861f39314a63f1b34349531d88be1b4c26848898b06157a3e0c8890f82225425e531b8f4a1d5298cc1f90da24c62431c92310c54c661e58292a62f1b2434947a38f5e1e8a98ac7b10c2610ec0d4886f2627245c40253118f6a1c64987c43b11ee23e4439530d8f621ed436f530b922e23ca984c06b055a029a983c69d0d254c1607880129173248c45c48a39246228a981c1f90661243e41b88dd921e2372980d2c9097d4bfe13d88370f7e237437152fd8f7e237436e4d2786be0862420c7bd0f721edc6938d230daa346a3e2c7c510814bee26092f9a59209fa44bc023002520ee47f88968f8720ec0ff87c3103d20963e28824a5ef117c01084ed08f94bd63df881b04054bce14d92f184064bbe96e8836a5db21ec45652eb8ffa1fa648787e8a5d306640b948b191d622c2973c2c504f54b963dd87b708a611141bc8750a5c7008c09852e18332043296fc57f0e79214642892dd921e206a96dc11500254b663dd87b908a6113439f92d506c14b5e1b0873e8fa7243c3e952d58f761ee42c1873c90a723ac42952d381b64b4603380caa59f1eec3dc834f0e7d4b3626b84bf25974af423452c9907e226e463889aa58f135c25f52c580424ac2961c5031e2d4b0626b92bf897e11b495ec89310f7243c43d52bb8afe11f295cc5550e794ade23784f4a56b0a7c26d92b38332022a958c06700254abe26b846ca55b1eec3dc873ea5570c9439f52a992222222953c8ff10754a962d1874e9c9b00c401a8e4c9053244441452a38f7a1edc16e8704a5430dd43a8529f8a5a0c043538718a53b115c229822704d5) (ReplayFast.packedGroup 6 0x34bc07e8be1041e01ec02986a10f761edc6bf87b91b021eb43388459088a03bc0ef8cad03c6366c61e861307ce06a440287c712061d6a6cdc7bb0f72045c08a87409af31ef43dd86830cfe12b435f4d3d8b1a4f0a697c0530d2a1ef43dd86c10506081c3db87bd1afa1ee46c0820d0dae34249e48ad315a2004c0298695089a115c15b87bb0cfe19e42298d2f01f21cfc39e83270b1e11e4252826905b64dfa697c0530d2a081c3dc844d0f76114c96b4be1840e1edc3de8d7d0f72360410686d71a124f241418ad315a21eec6bf8453089a0e341c38be11a5e4e64009811110df0c9c1b0420d841a014c9dd82071d5a014c3dd87b90ac621bc7828d3d06661a5439f486f90de3bb41038ead0f6e336c69783370b1a38ba66dc453089a16341b0486f840e3ab414180530f6e2b4c3dd87b910de1a5439f873d0666158c66d822f1a7a3c146aec4a508f134f62368d1ba73e080266dc0530d2a1eec3de86c097131ef43dd82590d8121be6ed820f05061edc5698ad108ae114c22684451cc24cf45f080670296004c0788e2e841f0a0c10387b715a62b443dc8d810f7a35f433c845908ae113415f8d090dae4e4c4378b891b36083c61e486f840e1ef43db8d7d0f7236042268457057e342436b939300a62b44341845901da393476582590fcf0b6c114428380a6081c3db87b91b021ef46be87bb0cf2116422b844d05061f9c15f8d090dae384c6ed8017038e30f403e8b890096013436347e78506014c35087bb0f6e35fc3dc8d810f7a35f43d6867f08b2114c03d8015003a376c6ce81630dae2f8468485b9071a02543b08b89121a0c0c29880d90f1f1f3c3f3428380a61a843dd87b71afe1ee46c087bd1afa1eb433f845908a600dc3c7801d02c62f842dc838d05062e2404a80931a1230f436b93ac85071eec3db8d7f08b2114c01b867f0f1e00740b18be1071a16e40f38053041a336c35087b91b021ef46be83030a62010c6ae86b510de342404f8c3d07ce113422b8207056e014c35087b715a62b443dd8d7f0f5a1d84349890505060a1c3e48d1b1a7a21c4201843a90df1eb436b871b26a223d23c7c03708a6115c10387b7041a336c134800115a21ee46c087bd1afa1a0c33c8459089a0afc0768d0917121b5c9c98e1300fa30f40e282db051605e4063420d8f7608bc02987bd277d014e10387bb0f6e35fc3de8d7d08ae113402982bf041a336c352878f270e005404a8d5d1bae01145c4478f8f6e1e3c103805327922b4c56880128f1f1eec3db8d7f0f7a35f41068cdb0d4a368c180838b089a115c1038053057e01ec3dc8d810ce21164222800310de1e3c07e80ef1d02396c0ef8cad03964c8461e8099021e2e2402e8be10082375a3c7c7bb0f6e35fc3de8d7d041a336c3528eeb040e3a9c229844d1c520d843c7486f80061eec3db8d7f0f7a35f41068cdb0d4a081c02993c9089a115c15f867908b203c407a93c71c52070c72d8be10152052c06d8dd6841b081c02993c9089a115c15f87b715a62b443dd8d7f0f7a35f42298273002a004c1068d5d0d4621bc77580f1278e35da437c7b700a6081c22b845304e6083422682bf002a4f245698ad100260c644378361022235de06d805e90df081c226845700a60afc03d845304e61eec3db8d7f0f7a35f41068d5d0d46368c75385b5002a4f245698ad100261ee46c087ad1a5e1d041f08387066e1d847148903022e1f1c61e8805272d1e3e19b8d2e841b113422b8207057e1edc03d80370f7635fc3de8d7d0f5a016402d8b8917c207a4181853101b216e41c68d790fc1014e10387b715a62b443dd8d7f0f7236043de8d7d0cf2116422b8453089a342436b8f2f0d461a946ae8cdb04e600dc02c80531712366c61e820d2726083e9c8938f038908363de87b71afa2e2429887b91b02342436b8da507ca0bf43d6807b01b21f7c3e389150f1d081e3db8ad10f7635fc3dc8d810f7a35f4103801f041a336c352820f1a12085436b86991e5d083e437820d0f761ef410786c10f761edc6bf87bd1afa083466d86a510de083c5698ad10d0619c434986cf0d923c747988f130a36140c6bb486f8f6e0834103801f15a2216634e8216841b081c03d81fb0f6e1eec6bf87b91b021ef46be87ad041a357429686a310b2342410282092559216617e86d707ca0a9438d930b10850836103807b03f61edc3dc8d810f7a35f442c803700b22e240f483030a6203643ef87c71086083469782051a121b5c1f282a4841b1edc42c805b17c201641068b8890b3081c00f807b03f61eec3db8d7f0f72360433f845908a621645c4806710de30f4057861307ce08146978387254603f407f93d2a547079499d4f29920e201a437c459040e007c3db8ad10f7236043de8d7d0cfe114c04c8d090dae376c34e821906be058c71793b717c12166103801f0cf2116422680d110b2081405880ab00d20d7c0e148598f6e07a4103807b03f61eec6bf87b91b0219fc22c84531a5e0f841c3820d17c2058c07e833f10b61f244038859272e30f242cc7bb0f7204743a0420d8f761edc6bf83870f7236041f087bd1afa0c0c0f48207003e1eb433c8459089a16e410680fd01fe30f40e1806910b21f1c48a886f1c6710ec4388d798f9224143ae486f8f6e1ee46c087ad10de32b40bd8d790c0a1e42437c7b715a62b44202817d1a79)) (q (ReplayFast.packedGroup 6 0x1eec6cb87ad0d0619fc22c84570fe6240c1068d3102222f942dc838d02a2053c01b810101da36345c58041008633946b5887103f60814688807d108e363c25a484785f6118c23780530a56211a438c7ad08ae114c6c7827282231edc3de820d1a622c0458187bb0f7219fc22c845708a61134222815f267a044400b81210592004c9e08d3c841b1fcc3db87bd0f76365c1068be510e216c46c68cdb011e1ef43db8b01160619fc22c845302be047c1648d018b1a344c0094cdb8cfe1164229811302bd21c63db87bd0f76365c1c389030fc71eb43ae420d870e07942dc80ff029d023e3dc87b70f7a36643dd8d97041a34c44388d5517ca0e342dc807b16022c0c3d6875d12061f1c40287e31892023c03481ab002603dc714869b0e7d1f8e0f3861301fe2c2a047c7b70f7a21c45808b030cf2116422681c30fc6023c164420d9b3a0834482c7bb0f6e4a82106c7bd0f7624149df89050d06083433f8cdb096520c647c883099b724144388d55195b036c02e420d90e23554031820c920b241407e87b70f7a1eec6cb8d5517ca0e342dc81e70f7236643d6845708a60d7c1648cdb0eba336448180370f8e09cc34a8cad1892184c6804cdb8f761ee434d8cdb0e7924163db87bd08a611341b082051a2224149cc4d818f761ee496f49058f721edc3de8d9907ca36046608d9d0f76365c6aa8be5071a16e40f387ad044e348c20782f11c651fd648387f490e3115c229844d003e007400a8d9b04e61a5495683610f6e1eec3de8d971aaa2f9400f838d0b721eb422b801508a6366c13986a10ec224143e488710d2a4ab49cc8d9d0f6e1eec3de8d971aaa2f941c681e70f7236643d68325044e354c69183db080610ec17a82f1171602546884d9b802a35543de87bb1b35360603387b70f7a2c0458186830cfe375c00992c5002a12b46b58d81050538a63dd87b90cfe19e42c787409baf1edc3de8b031602019c222867108b2077c6e781650f76365c6aa8be5071a16e40f3807b0f7236643d68dc51892184c1f381a7272a1d726e7c01d01de004a6e5c8710875371633c8459089a05d40e14d9d9b3a36962298445259e36926cec7b70f7a019c5818b011b3a004c6e28dcb0f761ee433f86790e821cfc34d858f01f24b926e5c453089a0d8419393989b8b114c22280f11b4b0de49cc4d9d8f7a35543dd845708a6007c00a82691b3708349df93869087210c48b87de9b1f1a843af4d7f83ce054c06c8d718fea241c3f04d6f8d0619e416492d51ac71a6c27a485d924621726aac45708a61134222933d002a1ef43db8b011606019c009845908a619fc0af87b90f76044c08887409a7b1a0c33c8d1300da13d2689c6830cf201cc27b4d018d0619e44028b0b00f613fa66cc38d0eba054c663c90b0ff3234c3fc4cc585ee1c6a661c0730025312e3de87b705d21c125f4c4930a06373a5f0cf131e3a140c7984b0b87ce06a2569c0f30ab90a0e1418dcb1df2124c78048878cd203543e588ce90831efc464481b8cf2116422693b502551f8e6cd80128f971f2c3f1480f8f9e23023dfc923101d1416012847c859303f402987bd0f761ee43db87ad0d0619fc3388d3d17c2005c569874106660d7c5858cc50d2a0b247828da51d5a3cbc78b84ab091e358c6b78d6b1ae218242d885290d4a080440d87bf110e14146808d9d01e64a92282c2fd07ca1e5448a89190f8e1f2446588f3116a19a438b85710a0a165c24342c995a62c2c3dc87bb0e820d7c69e8be1002e00dc07e80530f6e19c422c8457089a111410382951b3a0afc15b93c901de366c088807b0152077c6898cc303c6210436a82c917d2312c6c785b3071a054c30887f51e52068a420c7bd0f721edc6cc8d8d18922f9430785b107ce0e340a993cb03510b260f1827500a6081c3dc87b70f5a1b545f48c4b1b1e16cc1c6815302ce1fc43fc8d550fa21f3472682811092242c420876105ee103c38682c899871ef43dc87b719861b546604cc595a64ee2585c7bb0f721a2c39e4ad380a61ef43dc87b70b062b4c3458b03161635fc36a8cd895a7331469e8be1002e014c22b844d198e081c5698d9d27920afc6cd8ce981b602a2673c24d10b1331e2c18cd8998b33140fa835101e20dd41964cc59a7a2f8400b80fd00a61eec3dc87b70f5a115c22992e506324b3c1a880f11afe367434a820704d63cbc7658ead046e339c6748cc7198a183c1ee83870f2a368e9ce833a95a71eec3dc8ad29b3b115c22693c9056e07dc0094d2f8f761edc33f867125493366796872b1dd92f860298d811b3a0a0c33f8683095a2f846c087bb0f72115c2298d2f19b10a0e6e58495050536766c0867f0d0612b40298dc51df23c042498be11e09360634a8d7897c31ef43dc87b71ae21b546b542078f7a1ee43db820717c236626bfc7bb0f720d4439f4d7da73e11aa66cc6830cfe12d43de87bb0f6e33647978d971ad61aa4672485983e62162697cad304e53366341867f096a1eec3db8f2f1e0a376c24a8d6f0d4a336268ac7bb0f72047408d8740995b1eec3dc873f024e1cf261ec6690ec24d3c4664be18db23452569c35f0eb71a7439f42078f7a1edc103428389223c4a106c7bd0f761b1c3db8d9717ca33946b586a9008e375a103c6d50db63442029c7bd0f721edc6be8d8115a22b4c1038283041a1b5c68493c90026) (q (ReplayFast.packedGroup 6 0x1e498e4dd788b23b42417c907105d21de21d866926ae21da436c43b0766218c4364dab90da10ea6d2c43b10f221da6bcc06701b602aa6b2c0db0191211e0fb884697132e246bc4849924621226b0c1f70fc51f36012801288b31b4469787b71ac21ee422c86830ce211146b28d850f064b941e785f503be146c03887cc971707dc0388b8a9b3b07dc16d822c9b2719fc33885a29b171a6c25544c588be13126c2c7b90f6e1e12670c7b90f6e33826b0c7b70f7a1b34171870499a31ef46688d610d521a946af4d618f7a1eec6c286a71ac1338e3dc87b70bea1e0a668c7bd0f763342670c5fb0f05334e3dd8ce119c61a8c6694d658f721edc1e58784812b025415f4ce18f7a1eec6b28d930d52338268ecd8b1a3a1ba46c24d9b853209f26cccf1d17c24bea66fc0351d6533763dd87b92571334666e8cdf0d463342474c91111d1365e9618f329b2b123c2344d91a60209f26b9c6ed0dd6023a681c0530f7a1ee46b986e71a061b5c6ba4d8f9ab633dc36b8d569b1b0794080838902a5362602182fb00fa35fa6c0c7350d25049609283f71a991c6e3da83010d4e1c6a0e3c6810cea0fcc0e34d6f8de612f4258c89b11d912be257867d096135ae00a80170381357629d86170d0d1c663da87189aab0bdc38b4d4d83da071a140c28126dd34c618782ba9a4f03e42b04d2387ce1e4a68ac7bf0fe104ce00d86971ab904b609980030259344e1ca8c469a2319ac33784fa9a0316f432585350d0d1396232852709c92106334884103ad20660f283d902d60692407c1d30bba203c40c4ce580464dc2660c1e507c601f40d44c498896112429f809b01d91e563d8860b0f29222623080f31111311e2e0815e98670b0c9884be589f611da5c5c2db05252c2e9e6846a960701ac00948fb8716091a42dc4ed00da02a240dc8fb0fcb234c3f2480b860614c406a480580d24f423f3c0f500251f8e34a86928fa30a6c75347cf8d3a349a3e6c2db019d1f263098b0b0b621e523e3c69b1b011d860f3838d0b72053c66387608f5b184c1f38795034a16c648e84dd91a6202a262c6d30d2504460888c47186605b46044111822232840b48d4c85931a6c27f420f88de13fa103c7cf10310466987871a822305ac0b38cbc811f046404787b70f7a04446249391089a19e422c81c716021ee458187bb040e083c6808740841f1edc3de811118921134047867908b2071c1038d1502324e445808b030d06049c40d84fa840f1eec3dc8123024a1d0208cc7b70f7a11640478679089a044462482c9038d044604787b70f7a1a0c22c845708a611342228111040e03b499e8b8b17ca0464029807f1b56052c1648de282331a0c04781190cf213ea103c119011e1a0c33c820709f6083a103c1e50f721edc3de8d990c260f9c01b84c51b1a16c43d681a7040e2f943dd8d970b720e3426e80ff1a62023c5808457089a020c68882bb057e08143f38da48f5b20143e389030f6e1ef401b84c51b1a081c5f287bb1b2e16e41c687e289bb079426e42078b6204643dc87b70f7a36641f3861303ca023c3dd8d970f5a1a0c33f867908b2115c229844d02be048407e8d31034a201c40587c90f9a216c48e820d0f2a07ec15f82068b6304643de87b70cfe19e4338845908a611140b281df198205a46ca85fd19ca2f946b7815e898b04643dc87b70f7a36641f386130f76365c3d6867f0cf219c422c8453088a16c43e8816503be33040b48d950bfa15243c889190f9222d42b880fd020213123e8c7b70f761ef46cb85b10f72366408c83e70c26079404786830cfe19e422c84530fa22f940af80fd034a201c3e488b50ae6118c27b82c88fa316c40f2838d020213760a993cb034904663db87bd023213742fd8d9489bb1ef43db84dd0c5a364433f86710c5e36243198cc10b4615243dc8d990c2604640b284b70cb202ec5c580c51a460bd468987d111761782689c1110f721edc3de8d9907ce184c0f2845708a6113422287dd1006035c0d2803702964cf45f244dd8232059425b87b90f6e1ef46cc83e70c261eb42ef88bb0fa2244c3c844c582be2f9208cc7b90f6e04643678782896b200c3e888bb0bbd04663dc87b70f7a36641f3861303ca19fc22c8453023233945f2815f01fa069440587cd123a12d208fc7c90e5622d42b841198f6e1ef42228671022211640ef8cc1039a04646c6811f17ca040426e411f8f7a1edc08c8d8d088a19c4088845903be33040e6867f08a6057c07e84dc82331edc3de84590cfe114c6728be502be1edc3de8ce517ca047c08c84c50591046608c87b70f7a2c04581801299cb1edc3de87b91b321eec6cb87ad0b720e3448ac3e70c26245208cc7b70f7a1114338811108b2077c66081671aa607343dc8d9907ce184c3dd8d970f5a344c2fa80fb01fa13746c68119022634c45f283870b7224563c89343122913763dc87b70f7a36641f3861303ca023c3dd8d970f5a1a0c22c84570b621e4448a8919123a1f1c3e487cd0fe6232c45a880b0cd215cc58584dd041e130c6c485250a422e2c6b580ed1c1a015c01b8ce517ca0e2c0a94d3d8aaa163a689c3292731336e07c801290e301e4009484780e2004a23dc69f08f5081e27d820700a5044608887c7122a1ee43db87bd1b3212d61f386130f5a1e42106c387067d04463dc87b70f7a36641f381e5011e) (ReplayFast.packedGroup 6 0x34843738d24a8af3c74785848f1df951562e787829a1f35cc3de87b71a161ba46875453891e4f3a6e2c45708a609cc00a80db00be02a400980c7021e3712a28c91d0f25513e0e081c507e604baa26c62128970fb40e2544981e20d349ad5447804e11e2a22c3f70575510e1858724a88300b40188f6aa87f17e407b855ea87b0c24076543b805a3f2aa1cc02d00623db2a1bc503097950d6328851a9cb7396c72c845aa867076417280cea863022ca17c7db113950b63c8942ba7524da2a14c4d708da12fc2b185cf0abd509e20c83d088cf1a8c23354258bf203dc2b05423861a0aeaa10c3e907a120162308804a70b11849c24e7d83be033a705c3f1060a116a704ce0b1c12116a73dce7d1cf6116aa07d40f04f5507e39c8788a83b00b47d9541b8a7a1ca2a0cc4db09ae4122a0bc4db09ae40baa0ac3472701504e2e3815ea8230c44392540f852a0852a06d139091e44c2a05c24f04514d0624a9340a81320ec25f54078e0e0c5c065540584c2500e1aa8858a803065c04553ff803e4ac29fec29d01114fee269847ca78b4f1444e53f98eae1cf29fbc0f926054f0625293c0a7eb11b42b1855e81630b0413f40ad8162000405653efa7de02a29f9c0f926b54fc6054830527df0fdc15b53ed8f1a1e6c3c1480f8c66203a2bec0f30afa157a95dc69b25754fae11b8f44a7d317942f68686a7cf0e7c13553e58d3611e29f1c57f0aba000c23e53e181ba029a967c3570e850f1e03480ef0356007466c818d025604c41df83c703d64b3a9efc5370e494f7618680aaa7b71b2495253d98e1a1aba129c25304514f5e0c681ed03661a1a9eac46901124f4e3ed8884a7a34b2c25e53cb81924f1e18482eca78b1f1413d53c3846a07fa9e0c01b1d014efe2818486a77712f437586e0a773134c37053b783f21a4a9dad34f124d219e40b8866a763229c46453af88ba1a5c34953ada57a12f29cfc29b04054e763c686dca7330d7c673539786c608bc1155391849a08429c7cce7049a0d6c114822b083a116a9c3c78d0dc54e061dd935aa6f70efc9bd537f86aa092c42c4d558d3e35529bdc3c708b54dc631383fb1a994db61d3827ca6af240c9aad3a90f214d461248228a69b1a7c00f934389e611f29a0c4d708d14cfe14d9324a67b0d446c6533b8a6e4cd618a8728a663135c2b4846ca64b08fc0ff492384fa080c1d38922a643173c3c4531d8fb220fa98ac2e904514c461b1930f845a08ac160822f26171f0c13d53098f2e1e22980c70b0e0d4b7e1288228a5af208c41f92c2a59f0e6c22d52c590fe233437152c383fe09ec95cc22f058208a2956c0690042117400952a588ba4c92951c78d0e161b72950c69f08f94a7e1a78d8c9b9f1a7c013847c9b1b0f346c4c0f526b5355601382189a4707cc9834cd980d203bc0d58192998b136c25e4be58666080a491c33326b5203e0f1880e834307940d04917880e4dea48ac52f1b11244622e8be4920f1ec448a47c983ca1f2247fc7b319b10cbe1c9832e91f3079498a47ad83ca1eb2475c45d278923862d98d8c91af1ed46aa47618f661d82106c3e10419139630484e491ab1ec469148d38f664eba467c7b51989231e0348dce917f0e6499a487987264d523afc7b30ebd1d663d98758834f07940d341a583ca06920d1c1e5034506a60f281a88f431ebc3d0479d8f5e1e723cfc7af0f3d034e0f480d28ebb1ecc3ae40d983d2036206ac1e901a91c563da87148e271ed4389415383ce054a0a7c1e7029d05460f381508f231ec43c847938f621e4a38bc7b50e2d21a643c8868909f21e4427480d90f22032454c8d3117d223e46988a890d7234c447481791a6205a3f7c86b0fdd1f6e43587da90e7231c43947ed918e1fb23ecc8c70fb1229e47c88a6913f23e444f484b91f2212a422c8f9108922d648388b49117241c445485f920e217a45ec9171179219648b88649177248c45d480191d620023f5c8eb0fd5233647f88e08fab23fc3ea48cb9222235a334c8d50cd123264678668918b233433448c3919619a243ac8c90cd11906461864090e72314320443b90ea10ea430c87308750e3e430838e9ad7117496241d383c6074a0eac1e303a907460f181d081af07a406b41d783c6075a670c6cf19c11c6e296871a824b07b46b5409f813e049242dc02110b5349e2308d26988f07bc623447b804e11ea672c1f319c90a061f582808f2b0f843ca47cf80461f3a405c1e91015206630388189e5b1ed49d84ce78032339a282c45d0a092b4e2308ad29e5307b49c04eed8a764db2775c1f9267d3b4600f93089d0311749a04e2f80464cc2076c1f101d9070e0f681c288f3117423c41c183da07020dfc1ed037d07160f681c4899b117c26641df83d6077a146c1f705190a2e0fb828a8e4f1ef439347258f7a1c92391c7bd0e451c863de872088ef117423b447d88ba11f22aec4610ab9156e230855a8ab311842ac4e298f6a4a7a23ac45d08e9157e230855e8ac311842b044c988be1322268c45f09a1058e0f7816282bb07bc0ae415f83de057a114c1f50451132e22f84ca899f117c267422b83ea08aa116c1f5045908560f98214842f07cc10b421183e60842109c1f3042508660f98218865b07e4196432b83f20caa148c1f705210a4e0fb8292851f07dc147413388ba04ca689c1ef1a2538361fb934c9bc7)))) (q (q (ReplayFast.packedGroup 6 0x14c4828b888d071b44a2e467f9a96059c622405399c619fc34480531896337a33fc6890f6e1ef402987030a021c14160946b0d12014c22b8453089a1114726845918963aca13cc8dd1125014e02982790d6a1a0c33f8d8a8e230a6c33cc4d7279d0a0e03580aa80a709e402982091a05014e34e8ce30d0619e46b18ce300a63c8c792827908ae114c34a8f1d04e61c3467b8cfb1c0e338c79184e10d363bf2029c69519c609e43de86830cf2115c229869b0d3a13d4139826b0f722f843888edd1e663ab47828cf70506384c98784d9253a014c67586e91a0d1c4634e869b19a23abc3888f0699a3342c3868cd09a171a7434d8ea70e223c02668c27908ae114c34e868319c619e434d84f50f7209cc226844519f6135c26d8cf71bfd1ee613c844d08ae0afc9e482b708a609ac346868b05b63712388c69d0d06338c33c869b09ea135c3dd87b919a21d04199871100a609e411786890f6e0804411881f1136233468586e728aa12ea685ccfb052a1b82668c27908ae114c34e826b045e158c6818be119a23abc770829b279a4aba668c69b0d3a340c2b184d70d06338c33c84f519a233ea681c457089a116415b4cfb84f2115c229826b04e61ef45f08d07050633de00a8d7899a31a0c67186790d3613d426b80530dce4eb49574be18d120b6c038828e88e311c427a47d1a69e2312338c8a112161d7213ccd590d3a338c67b86890f7a1ee43db86830cfe115c2268459056e1e0c3c285cf074e19c46b987d119a20a6c13c883f11362f8428184bf09ae1a6c77c4cd188b23b542818dd68fa33a8c2818e9c8ce31a74226845708b20adc67186830ce2146c6ac8cf70f7a1ee433c8cd11a1a361c38686d91aea13d434b87d099a31a74226845708b20adc67186830ce2146c6ac8cf70cf233ec36d8d0309ea11c434b8cd10fa31f4476c4cfb8f6e1ee43448785074e1e0c2e7869d089a115c22c82b719c61a0c338851b1ab233dc3de86791a1e342c38686d51a0613d434b8d991db12f8634d869509562f84a2b870d19f5356667186891e4611646cb8edd28d60b04114938c9a5f01a40d580ae99ef1a54388cf3319c63c9434186790d361a7478384f509ae3c1c79986830cfe115c22684590956361415b871119ed1f463e88f2e9a3b00740d580ef026133fe16080ce99fb23343704ce38f761edc3a78d930d12338a66bc0790521333e9de82be986f01e41494ab780da13b426647c7808635fa387c2b7014d023e0478f1700663982047c08f0d421ef43dc86830cfe19e43878d2f0f8e13d425587110db21b6c6b447118f7a1ee46ab86d71ab51c3e35086830cfe1c3c48284aa8e1f023c3de87bb0f721c3c3888d6d199e35a2388c7b70f76023c3a78be90e22333c36a8c371ab11c463de86830cf21c4427a8ef909ae355a387c08f08b22fa43de86830ce2115c226870f199e33ec15b8ab70dca140c28d8d5e956f1ef455b8ab50d2630dc6ab944709ae1b247834ccf811e11643dd87b90e7e115c22686a5199e33fca388cd6999f1eec3dc873f08b2115c22686d5186e33dca388cce986f1eec3db86830cf213d43a787118f8e364a387c7bd0f761ee422b844d1ace33f46b6870f0e220aec36a807b1ab2029404e8c371706184c1f3879112361f2c06a4be99e1600cc729408f8f7a1edc04786c90e0a1c0c160850118962fa466fce4d1d812fa65f4845908ae114c226844528d6337a5f4d46b1bad023e22c808f09121ef43dd87b70d0619fc33c867108ae111428d8ddd1a3a0bb43a787511bb6089c3868cd10b462fa428187c709ea3be426b8d7a97d319c43db87bb0e9e19fc22c8457088a023c341851b1bba347417687510b4612241138cd10d42515c78594750b022fa4689801b00c537de36d827a9bbb1a0c338851b08b2122435086791e32361478384931bba006c23c84fb0f761edc22b84450ea24b4c06d82ed044e01826f8c2ad003e08526c1c1f50d25347e20987a099bb4d544614cd38d921c125f1c0bd00bd0a0e9c982831d220a746f8428385360a7c6fb408f811e173c35084890f761ee43db867f0ce21e1c3a8874f0e7e0c942d192e50f8e4b5496c82831a2651da482c7c71a5d023e3db87bb0e9e1d443dc808f1a5e24145f192ab0f0d2f8e244855528ea3934a37848f1d79023e69787b70f761d3c3a8808f25aa344a047c6830ce21a8435186a928e634bc23086930d92146c3db87bb0e9e1d4404785b509121ef42228cdd19a62f8c6c18879071a18ec68f94798eba104448093470f4151de00c824d00c551a600c9468a8e71ef422b845303e607d41358a1e9bb71224341867f0cf219c478b848f092651cc7828ddb09f651d401080db00be344c2c085a2a66f07dc99b54758d0619e49b08475004213eaa39c489091e124c7828ddb003611e2a38c205056d51be7268eb4a8d71ee43db946aa5f34be425e546d8f962052a35c7830f0a173c1d392faa8d3093410a4f139e26115c229844d088a00cc72d546788d24f1643d88369e634f1425e4d859e62123c78c4ce1889a11146c28ce107a151969d18468944b287c51286e913fd518e53186e714b951863e1827ca8bf226c25f4f2da752230a690cf2d1036202a68ecd210f7a1eec3db8d1ca8bb01d41e78292a8b70f24149545980de077a6dfc02f1b7d349612682289a4335cc3de87bb0f6e) (q (ReplayFast.packedGroup 6 0x523c5e581ef03d62ebc0f68b99002a000c000828903162f4c0b38bc085130004001801f003a00540f781eb175e07b45cc8007000a0a240c68bdd02d22f066db802b1c690a260f781eb175e07b45cc8289020a2f646648bdb179a2f040a1803b1b652f36228845504e61a543c0869285130e9c228844b08aa07bc5e68361064a2f3c71c8db3181608bc139936304021a54160881f0d264a9c144827f1c81302e0f78bc1046a08ac71e4bcf83de2f3c0f58141175d2f2e4138015291e2f2c6e1814b1c8d2f2e0008827003e00546058bcb0082209c00a8db29797209c000801f002a2f2c61080ff020211ac442882504060f8c60582ff008207ac09a8ca318fa034c39c87df194e4ea4a48c6130f2130860008827003e0054605804103d607b46108bf699131d7c9a787e0984304d46d94c0b979611440f581ed08aa52545fb8c0b04d232241138c21026e00e46d94c8983d607c40634bcb9b72052c71c482783e207aca4d8b4d03da2fdc413949719122f2ca488c51044e0004063549b979604d46f34d3d8d2a34f2a48c1f103de08bc02080651b4d2f2e0f881ed03de2c6c5cc8827292e52445e78bcb044e01945e0803b1b4d526628080c8a92f379c0f581ef028204ec5d75495820203fc68d482783e207bc6f9882700ca00b46d35491800237e60f881eb105534f63b186c499931a0433d8d3c96eb07c40f78cc9179e01045ba48279be6001c002800308a21154a488ddf104e0d8c6f383671bf20cb4981820b04d61f8c3b194938efa1d42413c22f000207c40f5882710570b040634827a91e37f4228844b08aa110c0168da7003237bc112882b104e220c96e846b020a0802a48c45108aa008c00b8268a91f006c0108da70056379aa46c32506c1522e1cc8391045533961a68ce497d318543218be8857b186c6a642b98572112415e53d589b24f52a44c44f088e0e4415d8210a90f018c02e85bd0a861162a42c00d0626520e18380caa903117c37d85370a3535c61c685b902a235c406b547f88ba19d433b84aaa8fb001c345835b0e7e0fe410c547b88ba19bc33684aaa8ef117422f94758c4613d2a39c393060e089c138546f871a1d72159c22d04560cb49818417060e0e641a5808e85630ac4159808ea8d74ea441646cb8d96145c266545d849a006434c940b042e51a4a2cc22b083a0e4402954578d3e085aa2ac3950455511e25e82790dc150b61058228a7d30b640474d73855a35ca6f8c8e911bd35ce14782911ae637c29ebc2ad09fd4f363698425083630da9e4c5c90b8a11ea9dec6d3083a105461b53b78e061c249d6c30b0e514a86013869f2542133ca2385c30c8a185429a84589e17190c785538f8e1a1b8299dc4d908d137c600f82ad1be24cec10c83e9271d4e4e366828ea72313649d6846ca71f0c1c047538d8c4a35329bdc219073208529bbc7db11c94dce00c825f042d4cee156801f1be20e6410c53298a821c9a98ec019049a4aaa972c2e904594b6692f849124a94b5630e8458a55708541f88216a53b093c11544fd80f2133227cc4fd0cee13e2799c3f304313cbe00c93909e4b12442344f238d7a09ca78ec48f08d53c6603882db0d9a3c1a78bc29307d60a3a789c25904513c2e2de8ce0877b0ef41484f0784520a4c14784151e0b0e4c7704f0185263b841474efd8ca619543844cd78da6335a77cc0d101953b8618683eb011d3b7671c8db31db307c40f78019049a017276ac1f103d63b02765c02303da07bc07893289d830b6c0634ebd8a821c8275ac5bb1d5f192c22c4ead8f4a1d3a382c7050e124cec1144ea78bea133a751c4d709793a7620c86490312077a04ac30f01293a4603380db002a33dc0548e8d87ee070a730c703017a1c12729c0731c9b1b3c2674e138cba198c33284072859382e200837d26d1381e9d487929bff184c04186db034e16c43c94ddd870e1d726edc2fd0e2d068e03f81a29baf0334065864f083e516244bc1f3112d371601c80869b7f0c5c0764d9986960caa6cbc5cd02bd1be637c87249b271ca43928d8b8d921f8a6c3c017002a35326c2c01d025135ee14e93fd263a09ea6bcc68d0d8135d62fa84cf0012157a6b9c06b051e105c1484d6d8c3618842af4d698c2e18742af4d67826204ac1cd816084af095c6b1c36f0455014e0298e0a878f014c1e34d5f80a64e3a6aec05327ad356e02993e89a03014c9bd4ce180a6357245fc0531a01064602981908d0f014c45f445b80a64dca22cc0530d0d023e22d805388b2014c04786cf19c1014e04786cf08be014c9db4d5989a614042664d4b82d230c268dcd1b08d52c0e0fb8b029a1f288c50f86d713f9343603382ba9a1718fc20993769a07104c3d14cfb8dce1ba47984ceb86524cca671c63f082621da66fc0f70bf20632668ccf11822059c62e4c59853a4c9a625cbed18ca05ac62c4be98aaa17f25f0c6910f052e26348878303121e12482c6d1079e0a42404c6d5182919e633c81a48f7b0f9c30987bb8cf206a23dcc1a710161ede3e588088d6b0f9c30981a70cf3137448e879088af0e342dc84538ebe1c6447b8908889b009c10a4445802a2012047ce4d00a6023c78986b517d23af43dd87bd00a61b042228453089a115c22c8eb30cf2098c6df46799d96014c3de87bb0d7e1224360822f08ae114c74682690536129433c8eb48d6b) (ReplayFast.packedGroup 6 0x16dc2dc8cb3194a32e43fb890713e2369417f830318ae30fc65b49f183d60e143998c82920f07ac48f872f18811fde0f581ed0802101c6468749022119660f5885d02ce07c45ab83d9299207840f6890718ae010417f83890cb204444f88cb70f6a14c46068401191a1d2465c86a50fee322406c47f787120bfc02081eb03da112c22a807b00fa06646258153057e1fdc0fd883111f530361c482ff008210ec5e687e5183927c60f881eb0d0a115439286fb125b310c0664659a9920e240f881eb02ce2d5c17f804107b2078434284550f5e101c5e68da50876066449687e501b2196429887a3196e1b94392490783d621740b381f116ae53240f081ed1826241c2148381071a0e146468cb91906531c65b85310e9204443a58cb50c6e1e8449588a10e62532a483c85d02ce07ac4f789f103da30342018401080e31dc64681111b9632ec0f58749120e32e26e5c22708a211543b7890126bd367e368878898871a1422a86fd0e49303642e816703e207ac5ab868508aa303417a830318ee32dc37c87250dfa1e2a606c85d02ce07ac6068c83299207c45ab81e118260f646e587f51b4a247c6218739188a32ca606c1e110ba059c60983d91b961fd4a6480ff181a054a622c1010072054a621c85d07b2059c0f594cb18831e4465d4c3f8d0a115435d8728983b066406c4c1383d61ed43d98cb7298e32e2606c85d03d6059ca6481f100722d5a4e0c6cf0d252176a64845103e207ac0f081ed08aa07bc6008b39080a217462289c10e621cbc60e812d187e0f541c281030b66367c5e68c0d298e31041818dcb0fea4ce40a9833f006e010c0fd8f2318692f3602082ff179a054a4e0c1ed10ba31140f58c01080a27044df94c90d0a1154621838d0b72304c3948c411dbe1dbca3883d5183a1cdc349547183da07c459c83030b720e343d981e11b4a2434a37535f9a4609aa76fc1ed03e22ce422a868510ba3114a648c43071a16e4609872918820c0c3d981eb180210140f0878b02221b44364863f1dae0eac9af4ed79dbe3b5c3868eda982707b462187b3089607ac600840503e22ce44e089bf03c21a1422a86a11b161a543af8725121a31041818da507ae0f546098c1d12021e2c36894710d8124063b787e290bb07ac0f68c01080a53241ed885d18860e342dc89009c6736944868c198b7251ba480c7b103da07c459c81eb03c21a1471986a10ebe240448693471b4a0bec17a83031826306462094110dfa1b943cf81109c671ec40f681f11672078434284550e5238cc62054d581f24c0c3a68d2690bb1e3442e878698471b243c4485d87b61ec43c681eb03da300420281f1167253240f0868508aa1d24611813707021e943c487250da231047208303075e36ac42e8368a9a707843384c9d83e207ac5a58303193530be0f581ed193a05a46174d4b83d607b46a554d183d607b40f78b9702d22eb2a66c3e7071a16e418194cd0f1e1fec6d281cb299f202c0cc814e9c670c0c71954cd921a1d72a65c1670c2632eaa64c1eb03da07bc5dc8167173d30f63d9838d0b7230f2a63c68508aa1ae439454c58f9621826a5cd4b193d530e0f881ed0896115415b82bf00d6530601080a8a77f39e46f584db1d09044e089815e8f83140c9b0847d0912134c3e093bea97f0414236470f88aa112c0f681f10e1d52f618282bea977185c9844e8d8c363a32a5cc3b726b6002414854b7853207faa5ac031006a52ce0168f6c97ef07940f481e31642015c5fb4ec58c86168a71dc035006638ea6e9c1e503d202126ddcec51ba608dc6dd4ec5846a08fc76254b185b608a2a57c6cd0e0d52b630d81c4a957193c0ef44fd8da613f2a54c0a52719529e2c2858908b1529636682e305254bc6978827ca947133c29984d0a943006c23b53258c2e13ea357c495047e4c94357949f91962072a4ec5630261526e0fb82b9146937166e28108a92f0064423549585be0b44047534380424d0aa47c73d073a1d129e6c0f526b60e449815389852a0e9c1484f05882a086478288589d6b14cc6b485611d6a157a740c5751d0111ee22e847a8fd71fac41052b1802a4ac2433c07926320f2c66b830510ce023c9b5c36d068a0caa433c6d3078a4f343c543b5880a0ed443381d4a6c703d49c44ec783e207b422586850cf6115427a80ad19920ada6fec0030151370e14f81fe999307c40f6801f0151329e1ba822c99471cac7734c218f4a1c0a605c34f10b12f760f881eb01912f6e34081f10d0a07bc02e8065003612aa5ecc7e31d8d2f4e7878491179f08d49e74b8583e207ac0f68003170a02a25e0ce75092236da5c2c4c301912e0e2488288970336cc11a8e3896ff11440f8845503de005402e805f16e74dac1354b1b8ec61cfa25dc83b0975209e1a78744900f11442258455088638242b48dfc851307c40f581ed03de0004001948f104e007c00e801505122cbc58d8b4d1782040407f8b7d16e61ccc39c873b17062e141c685b907ce184c5bf8cc9031a2e040b481a71ce236dc7338807292a4d3c11f875e96ff07c40f58b4d03de2c6c0f68b2f08a2112c22a844316fe04e471c8db31c8e5254117823f0d8a396a5e0c827003a2f0470a4bcd8fea372a5e0c28917812f2e31f841303a92f060f881eb169a07bc09a8b1a8513209c00e8289002a36b40158e1497330f9c3c84289904e))) (q (ReplayFast.packedGroup 6 0x7ac0f6818f0d0a19ec22a8501075613243fb878b0e4a1b3c1078cb6899314040f881eb125a14040f881eb197e1dbc06681eb197e07c45ac89f513e632dc0f78bbb0f363a140f682c109923a1c2ebc6591b02321409680ff1c2d132628081f103da1bc447388dd0dba1b7c269807f09720a5426480ad202d0eae280811103d607b40c786850cf611543c6816d0e4a32dc3c486cf041f39e425c8cab09f6019c5ee419b83d607b43428455133a267c0cd8d931805066e0f581ed031e044474286850cf6066c60386d50dae2fe45f687890d9e1b4473c84fb1cd60244107850117b9083e0f881eb039b20ac798419b83d607b40c781111d0a066c743870d1cfe07c459085310606267c0f78b8d18022fd44ce8da103c2240460484070c6207345f887310e7230145fe85b9122d07361ea8385063e21b20cdc1ed03d604440c7816d180e1b240f681eb133e07bc5c6899d0cb236045f88bfd025a040c70b416d8f1a308a088c1110fee1e94088c5d703da066c0e6816d03e207ac0b58b21041e300c29883030f6a07bc5c681e10756301c30283db0f22247445085b30b5a16e45fe8bff180a1ccc3a38bf102220e1470943ab8bae07b40cd81cd02da07c40f5816b1642083c601853106061ed44cf81ef171a26740f0865d0e621ce439b8c0517fa1a4c99b838d0b7218043b788c5114204449a784070ebe10ec35083ab1dad197633d844b0bae07b40cd81cd02da07c40f5816b1642083c60183030f6a07bc5c681e10d0a11545f883d5070a1974088878b080e1b3c368843b0fca202c03d84fb05762fe40408c4a8cbb07b40f58bf103e22c84298899f03de2e344ce81e10ede1a4c6c0872d17fa04b46028601020638b461e870d1c61175e0cd81cd02da07b40f5816b133e07bc5c6899d0c5a18c43178bff02222fec2eb874d0cfe2fcc36786930f121cd439b8bfd17e204b419581030636387a32cc737262d175e0cd81eb03da18c43d28110841f07340f5819b02da05ac0f6899f133a19720e6c1f103d61a1422a81cd13b62d2c4ec820f0a62364c64d420f83d607340cd94d103da2fd41078c2f0b72196430381e10bae044431886719142242ca3745d7833653441078c2f0b720e3432c81eb03da07345fa860703c219c40cd820f185e07ac0f681cd17ea181ca6885d70c5e324c3d285b903d627640f68bf513b619fc36787890d261cdc39a8c7b28de325407f93a68cff19cc342851a8cc71b3c3f145d38d0a115437d8724841f19640f581cd033607b433f820f0ba618b43188c970e8e044232cc1eb039a27644ed81ed0d0a11543da87af0f62326c0888663193d083e0f581cd03da2fd40cd94d10b6616b42db8c95192e323c3a381110cb2327410787330e961cbc63d8c871a960f8407f8385081a23e2107c1eb03e22d2c0f68bf50d0a19ec03d807f041e324232cc68508aa196233fc1eb03e22d2c34284550a6214bc64d8c8f0cb31adc39445d3833607ac0f681cd17ea181c0f088a10cd224743fd819b03d607b40e68bf50c0e53440f581f1169607b45fa8b99193e1cbc3988c9518f60e1462241cd833653440f881eb03c207b40f781690c662cb40e681110f5e19fc616853110ba1e2c36785d3185e1cbc3988c29183604b430085b30206230c71388b30bb215c22e9c67b039a1e2c367868903e207b40cd8169165a19fc616853103d604443d7863329a21a141c685b9120e174c3518c2511c207b40cd81690cfe196461645d383c23c6c3af85d30fa1241e3ab81f103da2cb4616853103c21a1433d86a10d7e1d7c48588a111c3180c3008c27256e30a242ec1cd0f0d1fde364878a8cff07b40cd8169135a26ac32ec68508aa364a0e7c38d0b721d7a0e6c1ed033605a44d689ab0d0a11540e68d93185907363d2819b02d207b40e78c2f0cb21814618876f039919660cd94d10b720e340f881ed02d22cb429887b50c66534a0e7c44303da05a4a688451089611543a48c1f026e397c731870d0ec6396a0e6c1ed135a26ac302860118623604614419b8cb22a7c54e868508aa066c6c98d46839718fc681419da6ae1d7a0cdc1ef0cb22f5432e8d490b720e343fb8a9f03da30ac0f88b7903d632640f0844b08aa0c0c29894cd0cfe072c0e683df07c6066c0ce8d2919e635fc39b80411996081499b82b683972a7454f81ef17aa07c45bc81eb193207b420981cb081e102c0888d711a2e34cc4808037008251cc66541cd839a14c418188770876067c3f2880a839b0c0c0e781cd08761f943fc94ce8cbb1fdc32c81ef17aa07b40f88b7903d6326442e865d07120e041c28ccb1a6634a4a6387491a8e0444298863f03de2f540f68c2b03d632640f087330e62350433f860d0b6633723fbc659153a2a7c0f58c9903da1a1422a87b50f5e1ec46a381110cfe198e3b787e30e51197632c890710ba19740f78bd503da30ac0f88b7903d632640f0843b26d21fe49d487f71996010447086631a811fde32c890710ba19740f88b79298e1fdc2988d46920f07ac64c81ed0826102c08887491a6521760f68659185607ac64c83df07ce34a4398867e8fef07bc5ea81ed185607ac64c81e108764da43fc93a90cc6350430685b3020221dc0e6814e8cc71cbca48867e8cbb07c45bc82ff0606332ca638d468cb307c40f581e1299221740b383d916ae1964331865d0b66) (q (ReplayFast.packedGroup 6 0x1cbc4808883167a119c73f43a98336112c22a865d056e00e408881eb03da063c735845103e21a1433d8443096e13d433f83a90d6e18042e88b350afe39ea1d4c1f103da0ea41ea8e6d069e2ca235bc0c3080a18cc08886b70bba230410381d48d6f030c20281110d6e2044432872b07651ade08881d5018519fe06184050c66053403d811108e519760a6807b007204440f680c303e22d945b68b25080a18cc239c60707b2069c40183b58f7e07520e6c7a50fed053601c811103d607b40c7819b1cd63a140f8844b0d0a19ec22a8deb05760a740a684fb277e2da20a6c1eb03da063c08880390336115422582bb1d0a39ac6f5829d03e22d945b68b2507b2181c061863303de2c4c25b86cf0bbe230440681a501fe04045b1941f16d500e608881eb03da063c01c814d1cf201cc2698e4c829b134c74281f103da12dc26b93bf1ce2008403380a8807307ac0f6818f02223a140cd8e6b03e200e414a829b053a399c6f580a3803e019c0534039822207ac0f6818f033639ac0f886850cf6053401c8e79039a13ea01cc1eb03da063c0888e850336030c0f8844b08aa00e415d807b10b639c40518db7076a18cc25b8e751e4a21fc46686e30dc20eac405878f11810ed608881eb03da063c0518db71d0a07c40cd8455089600e415d885b1ce201ec34086851cea2f042568f25186a21fc46686e30dc2184c3dc83d91a6d028e0cd8455089600e415d82b7029a028c0f681f110b61a0434281ef1aee017413184aa85131edc06c4039829a07ac0f6818f02223a140cd8e6b0d0a19ec14484ff076a1974239827d106e23740f78039178911ce0f78bc5003611cc6db804319dd0ed673581ef17920ed413d883711ba19fc00d84731b6e010c67c467f83de2f2401cc67f007236da33fc07303e207bc5ee805f0a2e1b842528e870e1a39fa144c1f103da01ec42d806d014e005473886810d0a2f0425682888cbb030c3198405096e07ac0f6818f02223a140cd8e6b03aa204445e83ab25fe0ed60398df8875718142ef416d84c608520a6c11103d607b40c7819b1cd6030c742844b08aa07bc1d582bb18222f1c6828cf10c0e18cc20283d9029a394c73c414d9b4207840ea8811102a1efc98987cb034a0ed4292816d10ea09ec0a6883701ae237418186e0876b12f4798889305ea237437080390a62035a1d5c1f103da112c22a80ad056e0a860338cc883371adc06183ab03d607b40c78111033619740f88295015a37ac33f807d187218cc6138e85054209d41da467f83d607b40c78111033619741d581f112ae3a1414a80ad1bd60a7c33f8e668d6f07ac0f6818f02223a140cd8e790cba367c3c686e311c6226c25e850103e207ac03880c88cff1b44691438987122f322ebc6950ec61afa264c6950ec61b021d5c19b0d0a19ec27a820f88ba1a6c99b419b83d607b40c781111bc601e436984cf03363a1474384d319ae0a543698c370582140422f81f70d261a5473f870d26ce37c4370419b8da601e426784d319ae0a5461b845f03ee07ac0f6818f02220b7473a8e690d261a7434d86951cce39c473f823728a5030e08881eb03da063c061820f03360eac22f87a50ede112c74281eb08aa3a1c3868e7f0d2a240469193371cce0adc735829b13990eae0cd820f018607ac0f6818f02223a1434283ab1cd607dc32e85d71d0e1c3473f84c91201197673c8e8503e207b426993bf09ae02b476894c31ce10eae3d283aa899351dc4f143ab84ea1dbc74281f103da1a14743870d1cfe13241d5829505360a747338deb1a4651dc05644c99cf23a140f881ed0896115426993bf09ae02b473882b703e64eba1d5c2750d0a19fc033943517b9066e0cd84c907b2030c0f581ed031e044474281f10f121b3c3688e791cd619741d586d50cfe07360338bdd0a02073233fc1eb08961a1433d845509f60aec62e43ab83e207ac225845519762d6c634860707560aea32ec3d903e207ac36b829d19762d6c30387b88cb30e342dc937c8baf1e9410744c9841e1e940cd81eb1932181c4ec81f11696276c10780c303da063c0888e850d0a19ec743870d1cfe1f8c367876f193e0f9c36a8c9109f60eae03d87b8841f030c0cd811103d607b40c787f70f161b3c368820f07563282107c1eb03da063c08880c30fee112c3c586d10d9e066c0f8845507b2083c30383ab16ba1ee403d807d057631aa1d5ce870dce39ac73c81f103d619fc5a88bdd00ce37ac9df807d19f5083e743867303d61a1465e86e70a3632ba0b6c2c103e207ac28080cc8187066c0f581ed031e0444742820f01861e6c0b682c1188632c43808e8709921e3437a878911da23bc36786d111361f1473c8e6b1bee12f20b6c0c3041e07ac0b68c730ba631e20b6c0c3041e066c08881eb03da063c0f783ab0d9205b432c8bbb13e627d42eb8cbe8cb307ac34284550e521bec4f389e51b150eae061820f033604440f581ed031e07c4225868508aa1c9464d84c90f1a1e2436883ab1cd513267428e8703d607c434284550e4a2d643cd81ed0dde239c46e86dd0dbe134c03f8295015a37aa061c20f022207ac0f6818f03e2112c34284550fee1e2c3c387250d9e1b443c68c9b196239ac0618c790757031c13b80670576319a061ce791d0a07c40f680c30756134c26b93bf298239c21d5c4bd25fa224a107c19b0222) (ReplayFast.packedGroup 6 0x9b466ac493047e3352652c009194933be37086a703fd32f634d8695197932e600486891957133465584d08b2f002434484cd09d2134c2688b510b9e03c46778cb9006633cc2cb90890ad217bc65d80351732164488e876506ea1d4a2cbc4d31b2a00cc43f88cd0b9e03c42cb908b20f633e6386829b0dc1165e0198569197612142cb4cb98d2a00cc65c916099e71a5434487a5276d33be0048cae99c70f2c1484cbb88da4bb42a94cb58d3632d465d8033228e332e891829b1993325c65fc03522251e6e38686ef0f361a24267878309a64e7265ec033228932ee34d80090066391c6574cb581e2002465a85690066422470a8caf20f60a6c65bc035192e41e265ac5170a0203d40788003001200cc2cb8e5f195e44b401a802f223a3dd41ba8c9701b60a5464183bb1b31165e34a8009196a32dc2cb8cb9a2560a6c64b8035223532de897829b006a325c88f4cb5996a32dc2cbc48f0e1a11ac43e92a9119623a424393d90d564d9c37785930b2e08f4a3c4cb79cb232ba65ace63195d32ae2f780f5001232aa378c0f90de24754659c033220d32ae1e5931905be0a440ef809d01911bc607a80f100121a2434a869b0de2425c88191d7239247642b4802b1f1a036c65984d119564b4a659c5010a2e476c3868ca71963130c2f38e90994f1a2426784d308da21f443f88e9119a329a378c69b0de23282657cbc107964c649b59494994f1bbc9f686dc8de31a5407a80f100121a2401991091c7241dc885848f0ad211ac43e888111d222c465384d1099a173c2f78b990aa61d942c887530e9e3ab41b9879b221a077c3868cff0de1329e247846b10fa23a42808517221a00d49b390fb0582329a652c0db194a4b4a655c5ef194b327c0644ca18066440264fc42303bd32762ec93311933135ca04887e85b34c641ba868907960b64195829126d6014a64bc375261d324e28084d10b9e154a646c1c3014a186c0a64c8982b6057c2e58060990f16ec2c74c858cd619d42d14c83814e02ac31281c298f30aa41484c778a6613d2639c3f1056d31ae1cd85c102c131a60f681f1014d315e1ba8c4b85364c3a5bcc1e316f1311610186e31887233440f4c41883a014a61fc0e9015530f60dc80ae987323743704c37884a1d4261ac4f5015d30c620a808e973313a45cc4c2d84b208aa2abc06d0aae167c26784ef185930be1f681c2985b01b4615c4d129463aba614c4170459309e34482e7045a10843844c258f4a1e0a611c2550455308605483f70155307e442846c983b01ac5e04c0181f2300260dcf17011d304e3d28750981b176425f4c078ea61d442e0864d0b4530061ba832c97eb09640314bf381f20cb25eac6150c3a133a5e6c01d025d143e036850f09d213325e4c5f5135a3ad42684bc5879236225e0c2af07792e662778458970f04a49958130970b233443f4b798f5e338a5bbc3db26a904660f481188cb3079c32c438983d20e225b8c1e31a152db60348d5c8ba710042e94b6b8d3a3c125b4c3d51c152d96783822c922b4a8426648ff8b6e24523e4c3e70f911ede0f388fe8deb14cc3db44b586061bd217bc2f709692d8e1c9948896bb07cca4d4b5180122e120d1c61103452cfe16c822896770f946ff42cf859e4d42596c0151aed2cae34d93e28f5b1ec43d644c583ee1312051c53101452ca63098b988227171c08948278d3a209a137c69b004a16349b0426d84de113c1364b258d92308254fc4a11d0127d600e8d2e93e30e540af49e79e324b9237cc3050df126b63678ea6935701c476a492d853a09ea48bc0711d81241e3678d74920b01d4a2d48d58c26235243cc41d10f11fde36987f69203107ca5548f987ee52a2477c07129491946328948091c33b64a2e48c188ba4f2243ac5451b7d21b603a890490d303e42ae48618746365a42ec6d3186d027e310809e8f9f07cc3e7481b892a11aa405c22b045a092c12493e88ff70e7c0af47f780f2133a3e8c69d06b6084a1dec6d107791ede29a93e48e6f15fc2ae800326c11c5e220844f06f10ede1db94948deb14c406a881b01451ade2da86a30ebd19fe0f3838526d1197617b87188ba70f541be8860896b1bac38c4473889e1124a464467881221da1d4c38d0ebd0a860a9857311661fca0cdc8a128a1046618185310231053603684ce822312ac02f40c390d2247a051c3030e2d00e60f6814d03e200e414a81eb031e0444742819b1cd60a6c0518e66807305340cd844b08aa197415b803909a60a8201cc03903da07c40618b77170e19fc59842078d0a19ec22f845d09e9030e32e819b0896115415b80c3040e1b3c01c81f112ce348a103c0c30cba0534048819b03d607b40c781111cd639e425f889d0f8a37e413d40c38cba05340cd844b08aa0adc03d803903d607b40c781111cd6030c10381f103da2cb4742827d106e23741d483e70dc50ea60f881ed165a181c0f78b190c66069c40188bb0bba1cac7368ecb1c2e03fc1a78b70840f030c319814d00f600e408881ed03e207bc202820708e62c32103c0c30c6619740a680910336112c22a82b700f600e408881eb03da063c0f883a91cf21b3c42d878b09a239c42e982070c0e0f6425a81a6840f39e422f84050c6607cc0f881ed1676119c2ef88c1040e074c09c8137166e1d3459544679d0a07c40f686050c022cfc3718b3511c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a743ae8011001e326467c925324724a04941829b0e1a3b5c86488c72316450c1d7802b04fa3f0c41b88dd0dc2134c08b4ed7853639c440f8d99119a4ee267cc69d0eba32342698d9510fe23346948033225233e48ae4e7f866e080264cce531931375601a802f1f3d32663ae8df08d5f1a7476b86af1cfe32646cc4d03866e3a1a64cc0090d3a000c3878dd509df13bc34480091932134428a8d029cff1abc76b869d1ca636645bf8dd58bea1a746cc86890012134428a802f0d2a1a246ea8b990aae39fa5bfcc990d120024268851509de1a74008800f16fe340e5cc85770ab2170468146af8d2a1d743574ed78d2a1d7407b86ae9b3f21b41e782951b3e3b563c68c449d9700243448ec18bf61342757c03322113a9e898802b1f6133ce01991208a1f1a242878cf29d3b0cdc85b4e87875e3a1614d92f09d030a6c96b4e7f8aee156265cc6890bf6134434485fb19711d7634d869d09761cac3ae8e7b806644c2729c0091ca539e63448df98a2e37e2738c337273d39b683b80f121fd39ae1c887529bf337e4268475d8d3a1d72734c0db014d399e12693149c9b1a548844e27875e09f2709c36f045932e634183cf0e021e2a5a8c14902151d766cc85971c26389c726872b0d2a1a2400484d116a2134c65c8033227611a4019887f119a44f401a8e66847b11a443f88cd10fa232c2b391390e1a4f6435586dd0dc208f43ae83e526ad399e0048e670e1a1b8414d91111c624482733c695227132e60048491091e3ee406d92d3019232e42118e598c92077a726c6951c4e134c726846910fa21fc47488cd00661cac89d84c30a021a54004913d0f3644e2729c9ab1c613936276872b00665032718c6891c5b0b6c5b24e2789d233ce28b8cf29c3f123c70bc72b1f71384e2cb8dfe9c17123c7c84dff80661cac87f4df991de0b8c74e80ce9b333664646c69500121a2426681171a2e03cc64680bd01ba05346fbc02f006a2e2e0198f64829b08a4116839304e5045e0048689099a14440a6800301b633dc0548c8d022a043c0db8117032203cc596805d0b920c343a082b70ef22e2c6f8c0351b9700cc88c4dbfa38a08e48d24db7805e3ec26ccc5971b321cac6ce4da1805e3eea6cec02f00663da26ccc0090d121334288814d16a2000c06d80a9191a045408781b9022e064459688bf0b921d043b8874e9b2f125411f93ce9887310c3704cab800600240748d97021e02a2646c003001232ac05580a907ee32326cbc00301d214d402f4d5d8e56470a3f5c7eb021532e600484c3030e0322655c003001205340bf80a89933130c65c4b0b81b6000c004814d19563a422cbc0f90b2e12ec58586950d36326465dc8672299326607a80f11976357464c802b2101326607a8c991b1300ac8774c998bb200ac89f914f193245426aecfbf1eae3df464e8fce99773f24015914a993315a464c881a9617165c07a80f10d1211c434a869b196112ee2cb80f501e203e46ae84711a2e03c407a85971aba11c400486950d3636245858033005e3d247b08f6b1eea12ec2ec856909ae121465d4b0b8d1200cc7b7908322ae45048ac823f092615a458582950536338c8934d899aea00cc8728f632212440488585d91aef32649a04d75806644126b8c56908d511c6652866b0cde19b474884711a6f036c0018d369abb165c07a80f101f21a246ae86950d3632c468b4d5d8a02165c07a80f10d121a5434d8cb1005e12ee0198f751ed63d247b78f612662135c2ec84bb10fd350601780331ec532c6001800901b632c46a080c70ca6077c6a5c43d0882352615b8c829a83036c0018d330a6613d433a86f109560ba416b8b2d27ce0182658c0091962194c0ef8419018a0a4a69bcb2d0ff71fec0304d3381b6000c00493f119ed32c600480db018e0b8c3788c771d211bc633586770a35165e07a80f900121a242cb8cb1229a1bc42688cb910cf00ac7e546f18de203c407c8597196203d48a68003001214544339241251e0a6c01580311f96483406d930f06d60dc40ef80c7044e34be644805c9973002465c4cb19962165c37880f9006a00cc8ae912918ae446267eccfd10fd34a6019915e9a2f00bc0198f70997b00cc8a14cb18b2e03e401a8033180e4462655c61b01511abe019915a8b2f1bc434d85970d5e49e46558cb1246932e606d8ca50c920322658c29b227e00c464b91fe99571a244338caa8d5f1abc65c80090d12133427484d116a203d42f78b9919e61d9465887510f521dfc0ef8d9926d6033c0648cb58612023a658c0f500120dd41b981df2796033a655c0091955301e1ba8d9c8d5f165c37880030012219c38786950a2e219c65a850101ea03c40048c07210245448a991250ad21c3414d8ca70d5e32c47b64c078d2a32d465e851501ea03c407c80090d1200ac7e78cb1099e13bc5cc8765006248441ba8753180e340e45f8b2c997b145c28080f501e200ac65e8cb11a0615a4685d0b10536325c682c0312145340e0048ca7248e0a6c0188c972425329e3868ca699ff1c3414d86ae997b3ea414d8031192e3e6a65ad14f2526490c14d8031192e483a433c68901ea03c4001800917820f2c98c8291017a323405484c30072219a2cbc69b0d2a1bc407a80090d1232d426884cd09d2165c65c8cbd0066451c8918cf30bde0a6c3909149194a325c3868f6b095e) (q (ReplayFast.packedGroup 6 0x423c14d84d72619215642a80f321854c3613e9327107e220c970c48108d1458684180f322a9423e84480f322b93c1678280f701e6423a782d0e101de467a243c69d221508ee11d8033006a121a753d15d01ee43da696c69522c1215683a816501ee430a2a8c8b50ae108ee34e872b10aa154497084d702ca045c69680fd0476365443f802f00661f5441d90fd1ece12f495a850108e23ff26f8c695237934b66f880f3006641ea42ac69d1a5a03f42a892e109ae059408b8035005e00cc11d8d9510fe220c3ea883b097a14047538855256a3d942388ffa9a5b1cac6968e53006a00cc78290a6a5ff2274a1b52fd80664552976c7d910454b8695b811725af00cc89352b79ca600d408b92a98066445a42ac337104621549cb8e7e9a5b03cc6f848558d120024411885504064e2419145519a5a00d40198550a543220c6ca51739ca645ca696c0f70e5637c211dc03500661a546964117822e08ec91ec0331e31421634d91d0847b00cc87f41178d3a08f407980f70476045c01a80331d4e3fe483b90e521fa066434a9109210a442a8e2c29d0115433e14e827c9be300cc6f8423d847a08ec01987fea10b0a7486747ff8d3a441a2b2d13701e2421211dc0330aca08f408b87ff1fc20a6411d80f701f203cc875907d0d2a1a6c0cc9139226244ec867c4e116fe0eb69e9808a8477159408b823d00661ffc7f082992286463c80b915d16fe4e8c0cfc48f053213845bf93cf10fe0e0c11d87d5254e23346e9808b04fa4c3437183df033e0eb45bb93688fff00cc2b28117219e471407b80f30ffe48f49428299075e0cdc97851c5a19e00cc11e9142a19f00cc2b2823d25420a6495480f701e6433c101882311064bc41d790f716fe4712867c299066e1a5484390cf21114aa614c92a90406208c441901716fe4572954c299202e4574867cb7f1106433a950c0330aca08f408b8f23066e4a8407b8ff7075e3a1480452a1822e08f40199006a19f20fc66ac31f04f9159601990cf01f20ec48678cd5006600d434a869b090e0a7c6968f05066e080c411888316fe1592782c0f31e094a1634d907ea47b1a6c87651c58d2a43d26f8cdf12251463e87980f5226d450e34d9142a19f00cc11e90cf2251451614f93a0a19f08f46f850c3a10a03bc8794df19ca637c280bc69522b53f8680380f91ffd3c8e80380f31fc5332632981de996f138414f808a847b08f40198f19196e00cc11e81171e461ffc34d829919913c8e019823d0e561a6c8984f198d361a748804d719ff21a7c8004cb7806608f434d85658aca448a3ffc69b2001159601a8d70876300d4791423d8d2a1cac08b823d01e200cc7ff84632272503434e90ff22760a7c27093cf1b2a08bc11b887f1e4644449538229058224b211ec6950ffe0ec4019869d047a03d42b28569196e123c235887f110a1f549538825006a3c1c8728f1922153c1e14c94b704f608bc1608229223a3f848734cb7a21200d414c8c972235159611e869d0ffe0ec4019872b1cda0a6465b423d8ffe0ec4019872b047a1594247846b10fe22149538825006a3c1a78cc199053a3c627f0c1991e3313840454f078d3a43fc89d9111296e4ae4496456580661cac89c423d8d3a1ffc01983b10e5615a42b2908721fe44ec247829909c200d49e79111045e4c5411e90c28fff045c395803307621a747ff8ff920120a6c01a8c971ff50ec634a83b0890f44b4729911c87631cac3448cd500663c1c2b48f19091e11ac43e887f110a220495487ff0fde22c401a802f090e0ec46494faf83fa0902649cf2301ea15468748e5321cd0ec62a8819925c24ba408483d5070a0ec2243c0091926121a1d8c1990b2615440a8817125d21fc4202886307613c8e8908e5322213c6e0bf81c09e3300d4696cd2d22553c1e01a8f05a0f6394c83c4cd5822e00cc01a8cd51ff93b5e0df83ed07ee0a42757c2e90e093a9e72990fa915322a448e4d9986221ca25e0d147178245826b8ce53222534b6729911a99ab394c7fd4c8d9c52091447ec83511f92f062478d7096ff13846ca4851a3da0a7c81541178d36045a387c5c30b8e2cb2357c03321f5143e19b82030977214419141178d3a12ec34e81171942143c34e86af1b32134c08b870f1b2a21f443f88e9119a1cec5bf803322152dfe004875d8d1217d426885010f351cee019910c8d5f1a7408b86ae8e1f1a7434a8eae8d5f1d7465941178a1e1a5434e800300121abc08b80f701e636645bf870f09de12bc39d8bc1191a3c14753870d1dae00cc8914c8da0fe00ac7aa4bc1a19e463c94292591a0648f239dc6950d3a3664274872109a603cc2478d9510fa21fc44288cb119a20946ce8bc1191a39fc11f873b00663dd239dc33700121a74001870f0d121c34696873b0bea155c2ac4c8d991a00bc7ae4c8d8e1a4f64370823f05363d425e0c82517820cdc73f8203047e3ebc14d8fe0978300cc8454b7f9782045c07b86af0a1e1a5434e84e90e42394c5bf826d095e323466a8f058066451a66ac70d19aa00cc7b54c8d806645225e0c69d0eba2f046464edf806644425e0c0090d5e134c6ca803510fe233443e88cb0a1e1a542748721091e045c07980f70d3a1a247298b7f095e326467c870d27b21b84355823f03fa1d5c6de8d2d0aae2f04735836099f300cc88e4c998066447a08bc6af0a1e) (ReplayFast.packedGroup 6 0x4a34729924105364bc46778c45074e224c3c68d9fa64212fa473c8e705b2045c3448009232e46048c991910d2a03cc8ca908d135a17d426984d11ca6145c8bc9199053639c4476c70d18851e6e47188ed0f35239e07780f705b2045c344800924ba4a1c86983370d2a4a3494785fb09a2133c28084d31b3e490414d8e7119de207c28b88e7119a1e6c9484d33800600246998cf71d22036c33580a9018e0fdc0ef930d88820ada8b9c11724c1325e0cb810c85b31a7416c4b778bf6133a16cd30d16ee165c16c811723b249148318299192e45ca986c2d9022e394c8b9c031242132be34a929296ef0b6408b872b24c10b6634e8caf09ae2ddc998887f1076303408b82d922e603d49c3517385b21cac08b935e85b332bc26b8b77266221fc41d8c0d110a2094953811722e603d416c8ecb22d10b6665784d716ee4cc443f883b181a0b6439581171ce945ce65784d716ee4cc443f883b181a221441292a705b21cac08b8e7523863b2e14d92c299731a5492f4caf8d3a2ddc2b48cb9273a32e4395811724b50b6665784d716ee4cc443f883b181a03f43958549022e002476582d901f53b2e07a930c995f1cac5bb8569197203f42a4935701f600c4729868900123afc8b98caf19c63b2c819535781ea4d5a9cfc1171ca6482a9cec0f5022e46442cb91d320ba4e5e14f8e4c9d970a547264e75a45203d48bc4cb98d3a32e2726c4e103320eb42364cb99cea03d465c8b770ad2045c2cb8ecb1c9a45a48aa91b72046476c0cc870d09c20a749634e4d81ea045c7268ff7248e45e482093778e1a0664270829f258f1b849bb808a9c9b045c62b8031272e3932765c0f508c61a24004851709a2133430b84ff0cde14f429f870301921eac0ef4e758a922ddc07e80fb0ad21cac08b80090d2a497c76585010a2e498c2fd8ca699731a74963872b16ee32e42b48597022e1a547298e7500624e5e90991a920621c34270829f271333f42364e758062483a16cce7505b24e1e0189170a58f1a246fc4cb98ad203f42a480fb022e002434a925f1972498c2fd8ca70a02378a65cc00919712dde34e872b022e2ddc682d09701e2470a5bbcd05258e1cac5bb84d7022e4adc606889319de0a6c9bed0b101e248a2677c87b08d2237496e8cee995714cc6555369978234da5bbc72b022e002498680f116ed4ade95b918101e242329abce531ab300c48fa4d059a0a03c4963872b022e470c92d9357245235649afc03123e5356639580f1022e03bc0158fb305361a843448009261e309c931870d26be08a4160827b107220dc47488dd26ce3564370535f822e03c407786a1184e498c3868ee700060024117825504a207fc40f88cd0dc20ddc26984e1011e412c0db8ce8a6af03c4395930c9a17325c07d4d058e56045c85d90971a16045c39590bb00122dde71182d91a0920b65bb882d04894b1e39592c6a61b045c01893019ca647ca963c1170d2a48f4078925ea56f03bc07a90baa50b0a549c3523d8d2a4352613c68900120ba428b8705184e033c8c7c65503bd455634a91d6a0fb0a6c7135017822e394c7264ff78d2a490a6fcc0091bf1393634a920e9ae334cc1144d2d9a6e14d42554bc18cea19f427a8e908477176496341178d3a045a0cfd10701f243fa08bc19f0066045c11d80f922b9045e019819f1c9a067c0198ff708c608ec07a811722b243dc4408bc10d4234b2440c87f110220ec4588d709fef08ec783c0f1211135c62b485d90aa61214260423b847644ea649cc9320f9067e08b819f1e0e03e407880f50066441c83b910521ca17647fb84bf09ae136c2cb8d709fef224c43d93311e313c1e0cf823b04793af63918ebd062e0c540304ccba85e12fa649c0ef21d5067e34d819e8acb036c00492d3018e0a4c32983b18832077a0cfc033033e0ec46658e47001200d416c9112876308ec0199131033f08ec0cf84d7076203e46498f07202e15946ca887f0b2e1f5495a90069e0f0ec407884d70bb212fc449887b2662365434a90869927067c1d880f501e203e411d918f20ea4cc4649887f110a43a43ea92a7104a165c7fb80351e0d0ec626b83b104761a2434a9121053644e46ca887f254e20ec466827b1d4650dc37082c10a024c0489e43b1847609d41d84c9384ea08ec01a8c92833f045c91e80f901e203d48aa908321e215a434a9157091e11ac44292b7104a449c2cb829b200a067c101523d8476045c89a514383c622823ffd10701ee439211dc23b0ffe48f2861c3c505251ffe11d80330ffe393634d9146997f446407990788fff1a6c3ff8033047632fa3ffc69b0ffe0cdc019823b1ca61cac72690ed1d0e448a726c0f722851ffe019823b0e564a140799142890f1fd40a9423b806608ec861848684773934247823b0ffe0ebc01990c3022e4d5c26b8469261a00bc43f829d254e20ec13f8ea30582140434e8ff925a63d8a9abc69d2209393601990c30d3a39323ffc03321861cac3ff869d21c91ffe07b87fea5c34af46ca50c38476430c19b81170e5600cc9709357075e34b497882990d42059407e81fb08c61a24804802f1eea32c66588470a6af08ec08b872b218600cc9708ea6a2b7456c07b90f4a5c30a6c7388823103e220c44d92a71c4e4cac26b92e11d454cae8aa80f721e145860e78cc702a1430e395823b022e00cc8b08855075e))) (q (ReplayFast.packedGroup 6 0x226424188b10aa551ce1a78c0b0432097c15883c306e64cb2a38c7750e89517633b8e909087176426042a590860a92783cf07227545563a2873f17aa4552a2dc06300be0c4c135545989b240e2a29c5fd007150be1278214a83f20bc12247b78b721edaa07c4d9053236422cec8b90b395036310858ea813088c13f53f989b240228aac5c50b1d35661878c7299df44d410d8d589887310c0ff421f83fe087c13d47eb8fd60802416c4d705363644101827b19de07fc37182f3070620b236ed1550db94fc6162850ea7db0dd407d53e98ec64c2c9d14cad800632b29f3d13901e2421a83dd12101e241ea9f1c7630e9e1dbc39f4ed586663b529e9c7630bae1b1418a93dea79344440789078a77f1cac8884d5f9db2357a9dcc72b23e94e9e1a7932d04320a047638ee085bb0b743668b64a7471d8c3a153a1a26a03c4841539f855a1f3a942c34f104e4a1410c539d8b161d129c3c6d105254d7e008800f262d4d063a1930b8e7e1e5c2c753018ec61d3a976d40b049e085ca2c8214a58f502c12782c1281d4b06a458052a57b10841bc52b99ae60ab4634523d86b608628b9c217042a4aac115822929160c1415d841d1d8e0ac28aac78d27f141d616c90178022003c3494f17806244a278ac2d90022003c4e04d5fa6fe51a469283051abd394e0b280fa9a070b642cbc011266d0b6608b82d90b2e35c484080f11a0535c68a680f32101165e16c81170b2e35c4726c0f521dd37e639591809ae3045c16c85970eba340e39591328ebb43bc07b914c8b2f0b6408b9151022e0b643ae80f9229a15a434e91031a06449414d85969a07045c3ae82d90d3a03e48a685690d12002467182950b2f165c72690028ebb045c3ae82d9226533c62ec92c08ebb0b6408b875d18771a548a7475d85b2045c8a88c3b02ca03f407d82d9022e1a7488183371d0e44946788117066e3a1c8928689001208dc73f881d103e37e447488cd0eba454a61dc2d9022e454408b82d92296135c34e9103273a449461d8cf19ca6445261dc11705b2452c34e91030d42059407e8463046e39fc41187d911064ad49a0900318763db2649cc9301e203d483a4cb9858a4c2a658d0f701ea44ea657d13d01ea43e2653d0f101ea44d2613d0e501ea43fa2abd13d01f2457a238d0f901ee457a16cc69d08e2045c16c91b70062394c8d442d9806211c408b82d901e6155c34e90968aaf11c408b869d23b211c408b869d05b203e48e1855701ee45a41d784b701e609d423184d722aa1a840158f8d187613e481182b903320a746088cf116170fb40df455785b211c408b869d235203e42388117195e470c8ec80f708e2045c34480091d3645a48aa86a1184e476c38689ad0bea329c26985631616156414e8557204532be238811723a5329e34485f509a214046534b0b9c4e22de48786e085b311c416c81170d3a4752238c2d908e203e407a935f01e207ec08b859721a6417c0cc847101f20b6408b81fb0b2e417c94784e1053e00c4045920d0faa1f64729881f107e3b2c920450f853609ea277cea3257a4aba238c47122e622dc2388d7101e6143c0b281fb08c6045c91490bb19721a5414d802b00623ecc8f984ef24b630ec26b904b19de4ad441b87d5103e3b2a277c695022e3b9c07990bb02ca13bc613904b24c613840cc870d258d22de01888b689df03cc34484ef161522de2388117260111c60188470901b527c9ec479b8c364c222b2c80d116d11c66b880f30a1e05940fd8463022e1e6c25b8471195e435c350833700564ae492283af25e20a6408b8fcf1876418a238c4b702ca07ec231811709ae11c42b286a1273a4e8c19b802b1f5230ec820829f256a4bb41014c3b8d1232c22b2d23d1a063fda238c4d7096e05940fd8463022e1a240048275202e4e8c350802b1ca63e6c2b282d105c61c8c909870d2742140423884f920623b5c0cc8c3a8acb000c004828f1e2e159415f844f061a0c3c697479b822e1e6c95c924500560ebc08b80f321ae0cdc0b280091e2a4a2c7e792f10532418c27789aca573045c72992108f3703cc9c3816503f6045c3cd8275075e0a6c0158e8504fa0cdc41b8f5719de134c2708d331fdd1e6e23180f3270e1a840b281170d1200249d1879b247e3b3c8f38c27248e1c344d685f509a6528c26887210a024ae49cf849509de3ea29cfc1fb20820ae427f829f0332189460a479b81e64e1c08b868900124e7c7298eb9135a17d473c84d309a2484c280879b0fb2329c2b185590aae40c414f92b2a747045c8518e5321614e1e08b923d066e405c7fb83af1d0a32ba6b8cd7105b2045c92e4d718062143c6b89386a7431c3426b86891ade12f41608893051e0a546774d7185b2045c6b8920ca73b41f414d8cef106d35c616c8117251e07ec729924120fa0a6c015883719de3f2c96e84d309c207fc82f822f1ae14e1e16c811726231a54946450f8062045c287931122e14c8626b93d0a6230b6408b80f72419239e19092f08a1f045c99091972642239c08b9387230203cc26b8117211a394c8bc829b2622143a9c3d32105b24d7e08b9192a6430b6408b80f7251e4c844734d9f904a1f14765450f85361a2419b8e710a1e311441183a70f1a226c6cf52b988d221f446588e927b24ae49b353579886080a990c4d701de03dc16c81170d1249748698695066e) (q (ReplayFast.packedGroup 6 0x37ec26d8f02820f23e4a7981e1064e041c14182851a9a0ab63138744850b07dc0f281e903c62c844cf8bf717fa2fe45f8805508ca004c42c8beb1c423a5c19b81fd1dc62fb4142935a8507078419381f703ca078c0358283133e004a141c39503c223e4141808f083a116c15682e085070aa4073828285c301ac08381e1064e07dc0f481e30e8a189c0e1801310da0afc49c410783c20c9c47c94f31a260e5419982e1064a21a40838c79167d041e0f381e503c6267c5fb8bfd17f2119443887e71c423bec7378eff0bb2041c975817085c3078417042ad80d60ab41454b3f837e0af403a819490df0a9c12d821485c30e541b083271a26057c33a866d167e1c5c1bc8c31277a1074210855d0d0617f41704327872a00244308743064e21bc59f871706f230c420e938691f353cc1ca8665087210dc0f281e3006e53d40af88610cea19f447c805529e22fdc5f58c050d521d7c4848831048a091c10d81fb29ee21bc3a154f7887a0de41a58742a9e3026c27f48f9872a53cca7894f502be19d44308011001207dc0f281e903c62c8403088f90e860c9c1f9887929b205f414554f583ee07940f481e329ea01ac009899f013624e2a7ac87109f153c61ca94f0a9e70e5434d936129e3015c02d8c88a9af0d3ca6b4ecd87ee023c1868ecca88b0c34a2254ef82f20fb49994ecd861e017271fce3f00663b32a76c3f31a9953962bd855e91af079c0f281e903c62e340248b20908b0e540b042a385fa211447b82a3058a235a61ec06d18d211645cc8c3ca6a3103c0ea4c31872230c2671c2d526a131061c88ce318824c6263cc6d1079601ac60e8c7929ca4c621a1c36d06860cb245bc8b704f553ae34a8583274553a6094812f0c420712159c37505650486090815e85c31b443c542d385c20b4aa2bc02728ad539e2d08560a9cb107404754e381f2157aa67cbd5299d53861a7869d0425537e1ba8754a9bb03d40ef42bf861e026415f4cc9818e33240654dab87aa36aaa6dc627038936ae1c18daaa9b3046c0e147e783ee01d43f354d796d64d6aa69c41d0616023a37cc24f0d32084c37c940aa9a315fc2ae54cf8b7630aa612c6c91849533630a85bb0c861162a65c1f52993443c01991e6a9831cf41fa8360a74f4e9c9b0549f89b212faa40c1b90c5151a636286bf062a4d729f8c3970e7d4f9e0d5818ca7c719343c553a788fa3c2c2af53998d1a0e641ce86c4a6fb29a4538847f14ed4b569b084790b764b52998c72b23c54c7e2768478a63b297451486d714c14bb60fa8012a58f0d7c42c41238142048c9c652b9803e530208cc7b502312dc63d78b7099cf01ac67349c188be270273cc0791cf12f263678bc88f931ec43e44ca78d32329a58dc69516354ade34a9480a50b118499b444583ea111263cc06b18f1338e3688ce285ef148c17b47378d361cda5bbc07716ed39d603b8e7493cf26ac4f35173802a036c030507b8d2a4f8a438c45f03ee21c25b2c07100261a3c5b242d385a6023a0a6c04b029941d618683f9057538b64d580711c593c561f583d09dd73bac84b80191ead3bae01180171f192d9616d89ab16c9394e00c8f9a9c9b005c7cd4e318a825042661c9ab1985367e34c92ec8cc7117c0fa86629ae701ac6b94d33802e211a685c2630032085a682c0710521330e0388e30994f001c9764c9d83ee4c7a649c1f51103117c661482d910220b43958c930ad222c478a8ca705b200440079317195e140c2778cb0916339348994881905a0b6400180090a92118c0b2872b11023c5464e88b104ea341407e856919e2342c88290751abe45cc9f6824b045a34cc9d3834f1dd534ce0178fb49a17059414d8d0b20e934164408f150e5620b49d0823b113a1f14449887b09ae22c464e82d9000634cc6ca8d9f27ce4b1c7364c9d9e2a2204395882d1a0a32748a547c385364fc411b87c29a0703f472948af87321d0a440c72b105a3c546818f0722b222042b485d908d612042418843115e154a681c82d22a122c678a872b105a0b64008800f1a0641ec892912711624c5c8975075806a445a760c035234934ce01a93c89a0b44cc078908099cf1b4495c4b3fa63a3b641269469054e2cfa416c0331e2a1cac41682d900063414018802b19ce34cc7608d5f1f6603d47be4ec1a38603d48b44b778d9e2dda73ac6cf1d8134ce95b82d900224cdc73a8d331d02220c9984d33a4c203d48cb4ce799ce47ca682d19101ea496a673c0f522e120b6019816505b2000c2a4882d0e56339c6998cf109ae08ec2b1856911263414018802b11ba4a149cc91f29a6741d4367882d23a600c4a4f4ce78e5620b48ec926100620d3c9088ce728f120b683a86cf0da21524395937d1a6653242ec8cf10476159c449889d006200ac96e88dd0f8a20b2a64c29b02ca496c01880f11a16482a699d0750da21b3c39581fb02ca4a2c93085d901e2435c2b492bf09a613648318d3328f300ac7e7537da8f24df236ec29b29211aae38686dd0d554e6607d93991f65531e8db8d5f1f51530e3869388821307940f38108a983085c10c824b056152a61bb82e50459529606d8cad991232b2a4fc2d90006482c6af802b1f91526e2eb86c50a7a522259fcb3f011d524626b8d90a91b175c3629489862a1c92a40c7630e7951e62b4923f19e24912458c5690bb22204281846b0982) (ReplayFast.packedGroup 6 0x18945da84cb17611e6e0b881e903c6079c58780e1012609d447c8bad04ee2e9c20e8b9d088e2ea44ba8973052a04940e0801301e20de443c8f2f0f362e8a265c1e303ce0fec5de897512e6199432f86db0f2a244c48c891b117622d444f84cb024a070400980fd0ae220b42b944cb89a6078c0f38bb30cce197c32d81bb0c36132c5dc84b91c4a176c2b484e2973b07840e2808f0c42189c1cb874091f30fb4675829282e3024c0f381e103d2078c004806702e223e458780e1016a2e9c13b8bad07da30c414948f982e20a5403980670002024c0f18395173a038407180b500aa015c22d87d7174223e40df81c107e61884108847718be31c42328c6f991e09dc63748f9973a02d41ca80e108b6019c02a8009023621c421e842111f131c66fd82991d2d317e64a827718e92e86638827719212e7e14d829d1bd92e760b8829500ce002c0048001012607a40f187f707da0fec1f98b4b16b609dc5a38b9f169e18940e08b9d065e0a6c14e82111bd92e7e0f181e902e2019c3fb83ed07f62d6c1f9800b00121b6c1708b9d83c607a40498b4b04ee2d1c5a48437086603f408e832f16a62d0c3ca81fd12324ce419f47f78cca197c21b843303d2078c0df81c501fa046c08e86250c4e2d245a98b4f16b61b6c3ca8919267222d419f857303fa11945a1805b169905c6033809303ce07a40f18171161e2d141fb8e0d0fee2d3a0b8c0670002024c13a81e101c205c41fb82b51e5207145b1862708b6023c210878682e302dc071807300ce00040f381e3174a015c0b887d78c4a070427b811d122105c60f1807300ce31745ce87d703c605c462f4b9d9bd239dc26d8e828faf379472784db1cb905c601981711ba638020b8c1e503c61f5c400817109723c224edc9cd139e004a4ecc9d913b6004a5b5c395050a070a447c1fd1d4921362a58f2a8fef09d432f8437086607a40f181bf295a071407e811b023a2d5c3138b4916a62d6c1d58b4b082a0f4418c8da30f210eae332865f086e10cc32d81e90f22244c48c88bb267222d419d8573075e11946f493d507551e6e0fe8e65075e3a4a27ec277174d0a4e0df944d002e04ba049ce3f00e2024a083c3fb0f0d024e27e82930126041c71f81e703ca07a458680b90d0513f60f281e703d2041c1498b0d0126107c71f8667087210b432d80db0176077c5ce80b90c9219545c98b9f1bc62e843768d1105962e6c42684b9111e142a149c0931c7e078427e879b083e077c06d80b90cd6512c149479b89fa024c20f8e3f03c205e405c829289fb38fc27e886d1c7e1fdc00b8015024a06fc76b86210c4e0fcc3cd47f7820e38fc049841f09fa078402e839303be194c06583bd29291fa620f817b1cb113f6049841f020e078427e80150fd113f6049841f020e38fc0f084fd0fd301741c98ecc89fb0fdc00c8017297a1a0c0df42bf8c42189c3a0428791a64eac3af409383ce041c0f281e3171a1fa41f681e9161e38fc0f080930c4e1de41e78bb9038a070c073809b01324e7c444845b18621fdc5d2839317522e8c0fe8e651d3e1764752409383ce041c0f281e3171a1fa41f689751c7e2ef40498287176218949c68d87038a03bc4234287820e1fa40f181e703ca2e341f681e9161e07841438ba5061e0afc618801916d50a1e26981070fd2078c0f38bbd01260a1c0f28b8d07da07a458789751c7e07dc0f082950db60a3c7078309017a116c61884fd07262ea478f8ba318f213640fe869d2109024e0f381e503c62e341f681e9161e078404980e70136026422d8c3117622e941c98ba904221b6c72bcba31c4307f47544287820e078c0f38bbd03ca2e341f681e9161e25d471f81f703c21a243698287174a306c5d886db1e3e31e4073845b18624fc263cce0f09b23c0c00d847d02fa513260dc53f0136189427d4bf1a69e37723f4c1e703c6041c0f08e3f03ca2e340f48b0f17e21b4414887e907ee0afc1c8839300322162149c29305161a2418783f7057e023c1c8937297e3107420a9386820f38fc083841d082a2cfe038938691f33ca40e286270f0d041e71f8071020d21c69ad82da876f00249ad42db84520de2083c1e11c7e041c16d839503ca07a40f183b70d1e267c49c87e908b60c3c184828e8fd30a4c148830907ee023a1dbce3f03c2041c16d801703ca07a40f183b725da043c590805529610ede71f8107002e0e540fb930506f10b6e20f839500e221c43f482db0196194c0ef80ef11f10b6ea4a82db06f20edc078834926b521c6038841f002e0e54347884701e203bc1bc81df05b652c432980550195041e1ca81e1020e107c4f8866d03be21c436888f980e238b41bc83c9120a4d6c029829090e3107c00894dd06f21ff666193368fd301c405c80e11835041e1ca9413020d04260b787fd0fd20422083cd1303d2078c083805100922d545a681e903c62d4c46b801b000623e430d855f10e123e600a80011b0e53b41fb83ed07f61e6c148487183d2078c312861b169e2d5c3f3c4650a963bfa3cdc6890e890c9e07b855c85c30e540e082858cea057a141cf111cae1664793410783ee53cc08386890d160a0c170828500250b8603a806b037e07041f6879a85071a2c0fb828510e2004c03584f905050a1608b82d91de5041e08388610e860fd439e428383ca078c5fe8bf917ee119403c806b1df6)))) (q (q (ReplayFast.packedGroup 6 0x7f4265c0191d1200c471b4285962a2c4c13b8b18842305dc0c0804d083e024c13a81e107ee071c76681e1012609d4026841f03020fdc0e38211002e06fc0bc82bc84230fdc047830525bd071e22782b500322d8a0bbc181009a107c0f083950422132c0bc81c7057a05dc1fb808f04a20c144384177809a107c1ca8211099605e40c081c7057a086c0bb81e1050a199421c843703d200dc2ad894125da005c027805110c22d7c5b38b6f0f371aa43af82450be320d4486455b8126060402681c7083e0e5410884cb02f20af427ecf2f0755071e08d81c6899701340c0841f03be19ac32481078caa07141f6810687572e7c75482991c1d0af69ad8378850b08441ca841f00aa038405c808f08b60fcc4384247817221c20c0c04d083e06041ca828301b6091a141c1f903ea0de2123c04d030208441ca8015083e024c0f081e9048e077c0bc81b103564ac44a7808f19120c34183894104ee2512123c04d030208441ca8015083e07840f4866d0c92194c32789f1023604740db855b011e4ac4969868b12be52144b1896712920c1410c854b127a223c4a04211883e043c0ba89f10cda077a0c0c015009a107c049827503ce07840f480db00ce24c402e892f07261fa4009817503be194c9698307044e023c17683fb184905fe4bc827712f904964bd827712fd04564c28987002501360f3812503c607a458780db03ce078c092809304ea07a4587804d174a0fdc698404d809a00640f181e7024a25d44b98115012606040be8bad02fe13f20c0c295009a0064049827516c607a40f181e7024a2c3c4ba8973022a078410883f3057a2e9c13b817d175901360f181e7024a25d44b98115012609d40c08247174a2e7c026828307da0fcc5d68ba904ee2e9c72b817f82fe4e2c07a88788507024c08a812503c6079c13a8181048e2e94026897512e605f4049812503c6079c13a8181048e2e945cf81e9161e07845d68277174e0af41c883931cae2ea2123c3f7056901360f181e703d22c3c0258ba3009a2ebc00b801b000600040f08037173e31c414181b507da0fcc5d68195175209dc0fe8ba71c32091c05e8bbb176615141428bb5299a2edc23f8e98850b07a40f181e7161e11942b48bb11d4a17dc0c1428383ce078c0f48b0f009a2ebc00b8d87271a0a0a0c0c1e903c6079c0928b0f012611241878309174a2e9c13b8bad0302006c00b804d1b0e31c49c68baf050718845d884651769060608a81e303ce04944ba897302f904960c08125022a043c00b806f11f1091e21c84370d4e1c6c47e82468303049408e811b022a06b40d781ab021e005c1ca809304ea07840f1805500ae34c41088283057a0eac0c0828518dd0eae0f08395057a015c02a8157002e024c3cd853f08b20eac0ca841505b607e4009845f08ba060a1d5c5f104de060a142c1e3030201dc1428c710306132a15ec41d19690a16a50853f12210a0e13a806f0755060e29f84f6824b04941ca9412824b0a0c0c180570092049408a88eb1a26078c1428d4d07ee27344e7817f0ab20af429f84fe850b0e5414242e1861e0ad215ec1e318c6316c62e8c650fce31820e3c395038d0a0e09283950506071e0e3815e85070a540c1805700aa01240928d130126078c10882e107da0af463e8c8118f609dc63680bd050631fa170c125072a0b82265cba108ca317a15ec3ed052a08445cf81e3057a388462742bd852a08445cf82771c42078c6288c4d18aa02f4629828388fe380414c8e98830704946898395022a024c0f481e316aa0a0c5a382bd07ee0fec1f98b452826060a193c24128d61e4a0c1c1e303d22d6c49c893702ca197c2198b53099605fc5ab832711521e420bfc18302fe004a265c1e303d22d2400c804f173e38845a143278cbe196c2a585dc857b078c0f48b5503c235349c682bd29a618843138b4f16ae2d645a9855916b61b544264283824a0e5404981e903c60a0c170c2851a990a0e1fb83ed168a09dc5a5417185061a543624125822a0e54689812502e201a400a809303d2078c06d8937127223e40be80f519122d2c43c8277168d05c6034801503d2078c5a289cd139e318c02b809b100a004c62d8c5d02fe044c6328c6108ee1f9a092c115002a344c1ca81e903c6029404c8b4f16aa057c2e585c7169a11dc1938b5308ca391477f85991de50456049827503d2078c0b88125022a0eac17080db168a0fdc5b542e1812609d40b88125022a0b841d5c1e3002e043c4ed88f907ee02646984115824a05c4049827503ce07a40f18975161e2e9404c80e107ee38340df94ad038a0ad45d880fd002e2ee4310862716c6225c5da8bbd08b604545d683ab175104960b881e703d2078c14a812507e6132c4b98975161e036c0df801725b5132e1f9811b29b206fc3128cf6824b0a540b881e703d2078c092801501b633dc58788f90c4a0e54087811310c2070c1fd8740824b05c404984cb072a1fdc09281c1038a043c08e88f901c6015c3cd87d708be324c00981f9087a0de247cc1e903c624dc49c80128fef132c0b880930c42189447c810f03761e6c3fb48f98cea27c4265479b852a078c024805500ae084423b8c710f3623e423289e113c6004a47cc9eb13d2004a3cdc9dd13be004a265c171012609d40f381e903c62c3c5d480e111f22eb413b8ba7083a02f45ce879b0c42) (q (ReplayFast.packedGroup 6 0x1b9c9a540c38736046c0af40c186fa0c6c19d40bf8f4224843c840b7a7ca163a049c11d188d014622f93b2809f12e430188c3009b22f42ef404983d2079402680c3072a02dc20f828303020de40928049126a0144027805b00262cbc05f80c100de01cc6eb8b3303be2cdc23f86491e1239cc6938b390bb23c32028c04d01860e5405b841f050606041bc8125009207940f48b230126005c0288d1313e221840b84093816e107c0618395050606041bc812503d201340f28093009224d495886670cca197c216865b0026018464480bf018201bc03981bf01fa2c9c6eb8b3303be0b1459b866b0cde192432a8b3916821e8c49289291166229c28584b916623bb427b8b3508c6152c2b7404983ca012402b80bb0166004c23089b1136e061c23f89bd0c9e17042d141879c9200c475b4181818602dc20f8395038e060402a80b905b5060606180b7072a07a40f2843708721994026821b083e071c0f08283030208440098113166a061c64482db01de03cc062890103be2ccc59b86491672152c2428f0c830f013406180b7072a07a40f284370872199410d841f03c20a0c0c082110026044c59a805b044e2cbc065865303be4e1407781871a262ce459b854b09063c32108c1c70436030c05b841f072a01343338439085a196c0f281e9017e030403780b3164e0b6c599890103be2cdc02d8655165e2d0423f86ed0a1a0b3442788aa83c300dc00b804f00a201244308b23165e1e6c59e41c783d2079402680c3016e060410d841f072a0a0c09281bf0026005c02780510092344c4f88861164605c65978b370b8e2cf443486a902e106fe20f8439085a196c0f281e9017e030403780b3164e077c599865516821bb4166884b12521e8a0c0c93500aa02e41144125883e5374078866d13e102de061804d012609d40f281e903c600dc59088d7133e2fdc4ce805500ae038407180b7017a02d45fd8013024a086c98a81e503c62fac0c087251805061623f8498830307940f1839502262ff43328439086e1a9c0c0824511ea20c471489090dce1d7c6048749180904960f281e317f610745f5839505da0de40788d1310c22ffc3a78c0508fe1bf435486c71e2102de0f2804d03c6030c0f48b2100aa2fac07180e117ee235c0498037024a300c0c280b682ef11fc28640b782ee249c0f181e5009a00dc04980c311ae2fdc0f48b2100aa2fac5f7899d133e199c3328439086e10b432d81bf17f602dc00981c7093208a471d41c7872a22444358835121609143af821b058a30143d18861181203c495e41bf82ee249c02681e503c62fbc06181e9164201545f58bf70126199c3328439086e10b432d8037037e24243af8c05038e224441a8245058a1e8c3a48c08838f126423f874b17fd06fe418888d048a1264162847f0f462ffc3a68c0882ef078c0f2804d006e024c06188d717ee07a459080e300aa2fac0928c0301c2199421b934f037e2fec0bb8c090e923014354875e837f07940f1899d133e07a45908395016e004c0898bfd030206163508728830322d4445934f03ca078c33386650cbe10dc24d875f105a301443080fd0ae105de9a7804d03ca078c5f780c303d22c8402a8beb17ee199c3328437085a196c37687a31252229c286847f17fe05dc3a5875f180904960f281e317de07a459086670cca10e421b842d0cb61a9c0c08245058a1c6447888f5268e4d3c16281250e921adc60241818d4e26744cf8833105e21ac47a849905ee38a45fd86e50dd202dc6048013286a045c4e0417f80da004a0bbc6a90e963012092c7a31811030e02681e503ce078c5c681e9161a02e45c980e1083e024c0f080c3172209dc5cb8125011e0eec0f281e7009a07a458681e3171a02e45c9809301862e4413b8b97083e03840f08125011e0fa406d84fd06f104960f281e7009a07a458681e3171a02e45c9809301862e4413b8b970166036c4b7897104ea111c0929333030a004c00c83aa824b07940f3804d07222e540618b9107262e3c0fe81e9161a078c5c680b91726024c13b8b97016625bc4b8832906d6132c00940c383ca079c0f4804d161a036c04982750186111c0e340c3809a07940f381e3171a07a458680b90166038420f896f12e2078404783f907d60fc4061810729ba192432a8786820f004c0258870818707940f3804d03c62e3420f81e9161a02e406d809304ea0de416d824d05710136026841f0302030c0ba87e903be19ac08340c3809a107c0f0812507220fcc04780e1018605dc02683f303ce07a4049827502fe107c0f08391011e0a4c766828482ff0c94a7740c382ee01340c083f303ce07a420f81e10722023c32f8433085a006400b8d8708e60d840df862716320c640b28b1f0f22030c1d9412582ee0604049865f087210dc21981e703d200dc108812504363cbc0bf83fb057e0af415f817f07da111c026841f048d0afe0bf83ed024a08440bb804d0126079c0f48227050a02cc0258114857b2c5c5898b11163e2e7c0fe832682ff06040bb804d02fe049420f81e106de023c12882d510e104960bb8181009a107c09282bf02fe0af215fc125009a107c1f682bc85270c1c02e4125842205dc0c0804d0126111c1cb8393024a05fe0bc8292824b156c05c80b303ce0afc08ac115024a05fc00942bf857e361a2adc1e703d22c5c5888b1300ba) (ReplayFast.packedGroup 6 0x1d42428cdf09961dea09ac5df09361a040f881ed0cf608240568e051bbe1bcc2c788071c2213dc0f581ef09ae2f7c09a8ca88de707b40f5806f19bd177e24d81f103da03bc24282090bbe02b470281f103da02b4228844b08aa110c3e78def1c22135c14d8834890b01d4242449b893613642708f20893713dc08882090de604d424d884c8de707b40f78b9b03e207bc5e3807d1639126e0f881eb03da126c5fc807d169d126e0f881eb03da020c0408b20827713dc0f881ed0066044410480ad093604ec70183a7022213dc015803108a207ac0f6844b08aa110c26c8cd10de63acc6e08ed91d1e0a7c76d46f3874e07ac0f684d919a213dc0158299053a20cc3798dd8906713dc0188ec88de73b64755449b83e207b410480ad09ee00ac01881ef1da638146e68ebf1db23a8414c884d026a20ca09dc1f103da044410480ad09ee00c409d8df31d62136441a829d1d9104ee0f881ed0222082405681eb0936031c06485010276136426b8e1082770b0427b802b03e207ac0f7813b25f2370425e889310f611a42448065044e1bca24dc1f103da044410480ad09ee00ac24d8ed91b4e370426c8835053a376224dc1f103da044410480ad09ee00ac24d8da71b8236e426c82991069126e00081f103de126c02f45df83e207b42ef8df490d310b42b746cb80e61b2a42dc0171101213e0398bdc906720cc589484d83e207ac0f68c5d17da01fc5a2484b89ee00cc77a483589ee07ac0f78bc7026a3172419c1ed03de2e4403f8bc690630a645f247d780661f5c6e3479ba5ea224a3bdc82d1c1104ee27b81eb03de04ea379cc8b026a2f4209dc13b02822ec22fbc01725d9156e0198e0289ef156c0888e5109ee134c0f881ed041202b46f384db1cbd156e2ad81f90bee199634d89c08ab717dc27b84d30ab615fc48345f78cca379c27b8e4709c2397a286c0f70bed13de3cd8de709ee39440f881eb00e6392c3bd89171c82031c06482c105d21404731850d005e0a6413d8839107e20dc47487d911ba1bcc04580890a620c0c06b87df2752397c59486e28f3713dc728866583e207b403d885b00da391c3cd86651c951e6e0f881ed1065081e00a82070f3513de0f881ed0d0a19ec25b8111041213dc05684f509fb00840338c6889ef1dec41a81f9106212dc088820903d61a1433d84fd0d92212c95284f718b913f625b86850cf613ec7318831096e04441048e41109a1a1422a87251a0e33ec27e8d08909b12dc0888209106228dc731883503f21144225868508aa110c3f18e5b0e4e397c3868d06909720d40fc8831096e04441048e4103e207ac0f686850cf61b2417492a5018e033427b806f0a02304471a8167264d20d64188e43022239040f881eb106a00e42e784bf1b2222741d787c51c6a09ec037882a906b07c40f5844b08860e9c1e8932700de5262418cde70222390414e8e5e8a1b392c286802f106117de0f581ed0bed20ce0548207840e31a2332cde71c8e00543328db2812307c40f6801f1da20242418cedd1c79044603881108bef17dc03b818c8ab7156c721477b9c9600d471e455b8e563952088c8310ab607c40f589170d021144342845503de2f6c3bd826b266e006434f81108ab707c40f5855b122e20cc0158e3c906700b42ad48318fce1dee22f877a901311843f347f787964c0a3f3c6d11ac11f5e0158e4a8ef719cc0f881eb0d0a1dec064455b9b6607c40f589170ab51e6e0f881ed002a02a23bdc0c705c6146a35bc569272d199e2bf84fe8ccb1a043428664812307c40f68c69012202a2332c4ad1705197e34c942e8bbf0824056449b8d0207c434281ef093612b2239d337138211ca219c809182d0826219856f0cbe4c5421682090bbd197e33986850a3607c40f5844b08aa3434064465b8e1a22da2efc00d03e64c5a2b7c50d1d7200cc71e450d806a00c472544738ce6112c33d844308e513f63be877b0071132e0f881ed001237f224dc05d04b212aa24cc44b056d12160f581ed079e062a239c3d128a5081e26986850cf6118c10393d70932126c14a845f0da6132c0fb84630d0211443428455088626ac134847306f212146dc8e391d2a3a2c1b384ad1d3612445ba448588aa114413481f1089613f40798361090a36cc71e8b811c8638545e7850d066e010c5b044fd905a13f46e8448588a2112c22a844306c212146d68e1b179e12447114485890a156e0188dbc890b114422a826908be12140a58bd90a1b07b40f7823527862e3c5df8823110652fa27ec82d17a63b0a239c82d01f211ca265c00303ee07c40f581ef00be017448b845108aa2dca24dc4630d0a19ec10393d7093201e422f81f7089611546674485892a12149e7449988c61a1433d84f4890b08fc11c8e8a88e739540158dd0840f112c22a82bb012310cc0f9809108c63b1c3678207260d10ce2258455056d10b633981f103d61a1406380c905d2146a1d5c2c50a063cc21cbc6991a150cee1d08329861a09c2193c7770e7d0c961cf8c4685b7092c11542bf8d2e1b1215ec58d0d361d0a149c211045a108c047428589b24afa0e3c1c702bd091e2e78888848b0dd4108c22b060e08b20f0c25105aa08a20e3c5c10b8e1572090c5c7024106fe2de84aa830f0c4c076416d8d3205b20c0c5bb0c3e11620b8c41d082e10fc21e930306c1049631d87af0606))) (q (ReplayFast.packedGroup 6 0x1a440fc81f303ee0fcc30d8361035e24941e8841b0f0524963488788924307cc0fb916b122f245c14f829922f5245e80d829b202123f626b8fec91f328ec0418ac291eb2b0c080898a8f7b01f403f8a34837f07cc0fb81bf0c46189c47c41bf87e2042c34681f903e61cf41ce836111fa173c0df9481120d06fe0f981f718e6245c08581f903e60fc4346873d073a0d84002800f0c4a04ac07e88f50cea0c3c18687bd037e244603081608f7b1ef44b641bf821623d40fc81f307e21a3439e839d06c203f447e8911122e0c3448381e50f7a1a3408593430cee17fc5738aff0f6a14c42a88af3099206fa48bc6251222270c4e387b1021626e40fc81f307e21a3439e839d06c223f42e780fd0bfe07dc15c809d126607a4298855113761a4448ac7470f0521164d089331386001434681f50912011435380610d863e84422821d135124460f981f7062231ca47ec8fd1222189430b89be922307e40f983f102161a3439e839d06c2241c0dc88f091fb07e40f983f102161a3439e839d06c203f40cb88fd15f2185c478890783e607dc15c48fd8f7a23d60f981f700f60ae22a8c62d0a96169c2a888c490d307d40fc8716821707cc0fb819d10d201ec15c810a90d323d4310861d03e607dc43488f991e20ae2027c62f0a3e013a47ac6210c3a21c4478c005001607cc0fb80a91ab202ba438c61510f2003ca72419d8cee19ac22c410b833a18844d1861d146a01fc49f88690c2a2904005800f0216136425c8a39017627340c681692319042e0f9869100162f5430e8869033a28d44388563066649f410188230fda220c23586910c3e002c5ea88690c4206744d18a4707ce158c19985ff0b161ccc3c990dd148a246408585b5269e51ba434c621033a268c30f8a470c3a28d43488005001602bc30a8bd5066619dc00781f303ee1b54521858b11221ccc434857b0e4a23c427084db218e472c91b81991d0a46241d3819291e323c452386d51486290434884b914721bec3c148f183f2419c395904c91af0a7414f88bfa3761cac8d948bd8e5640f2459c1f303ee21c414c88ada492136491d4871a3a213648ee419d8d22185445688b30e66162c30f86210bfe07e40f98361073606744e389c512de0f943c98919269e30620cec1f903e6162c1b08399116622442bd87330c3e1874002800b0c4202bc33b85ff07c621c443c8083159a067450686a10d4a1ca4565487183f22b3c04188709167162c44887330c3e187431086770bfe07e40f981f7111e0f8c4598acf160a020c36c8aff0e521a8445e83e906c210fc1bd839b07a226640b285b9034e4e543af48bd8c2a1a4498448b38c3a187c310888f07c6162c44887330d22185433b85ff0db61b5c5668acb0e521a840ce88ad87d24c220cec1f903e60d841bd839b131616e40ce489183f207cc224844f06c1223e4e386db136521e60fc8871a0da21ae395905290d319dc33580050d1a116423e86230e7920660fc81f7103206945178165109f1064a10484d8d1a1d0a1c5c38b0d4a1d7a342c30301ad160607980250b021a12425c00f022e1a4a41ac6490c9e349a12ac3c9260509461288255011d20ce31383fb0385202e2bf8684900f03c498147d7888e0e64a7447818bbe133c04d812a8d0b1a142ae477d8012032a3bdc5350a822c92379caa715521a4a343c005000e1a4a01cc03929ad1a1601c93a68d0300e496042d380720b4a33dc03925a9060601c81808ce700e4a6945df8072533a2b7c0391855156e01c8c408aa700e4a66450d807230c2159c03905650a4e01c829289fb00e476644f78072329a265c03928e5131e01c92b8893700e46cf42dd80720b7224cc0391ae5121601c8bc888e700e45cc44598072529a22ac03910150ac601c82b088a300e4a43444d80725252225c0391e15110e01c8eb4885b00e478042a580723b82104c0391229014e01c8052840f00e46ad41f1807234020f7c03919c107b601c88be83d700e49c1416d80721a1a0a3c03908b1023e01c808e822730b45fa83950225050e22e869b1b0500e627b8033007104f634f844c807300e409e81ed00ee14340f5936319463c3a09ec03900de21a2032c01b110100e609e803900ca050c09dc68901f253442bf855f0f021dd409d93f6828704f40fc92a500c900e6032813d03f2199409e81f90ce619ec2fe803927b6019201cc6730d0a146c01c83cb0d0219cc0f881eb08aa110c06682ed0b4607e403294df0efa4a9209ec0650d3615bc032845d266e019422e81f50d26112c22183d1007204f4263884e827b019410484fd027a0004216413d80ca11740fa84730896110c1e880390d0a4c9495d413b8e961cf209ac89b286d024615280d880cb0244032884b09ee1a1433d84ff00da081c3eb4111803205b2056c01d18790246342867b09ea0196425813500e613dc09a89ad00ca00cc787406589ee1cac03285991dce13dc0f581ef0ade051c09e814306ea2eaa032c1350d9e133c2e7809109ee04440198ecf09ee1cac77381f9105a117c34081f10d0a07bc3f184ab015a154c01588ad1b8e4b74440801900ca3a6c11794b6815b07b40f785630ad2388c1a8812c812302442ad84f6812304d4088845500da02440f881ed093202b209ac1f103da04ec24d81351bd602b40888208826b126c22881eb03da112c22a8443026a) (q (ReplayFast.packedGroup 6 0x2a4186805526b90a1e0fc8286858701fc1cf867501fa0cdc0b180550f2e042c33b866b000a1a34005869103f21d1422c8bd50c3a02a4143d0530532223c5ae423180fe042c2ff89a704621e5c4e382c30d421ae435d89c5135e16d414342c380fe08c43cb810b062a1a340fa81f304d60e8439f42a38206054a143c387050d08ce30e87448463042c4d38797138e0f844e1807f0bfe07d40f981a90c3a26cc1188529087a1124223826b0d4223cc0fa81f70e26233c37282ed134908c64e189b30a52042c4d38797138e0f8403f85ff000a1a340fa800b0d221d1439f87930c2a0e8448d87890f06106c152808f015e268c1838299134a0a8c81c407f8f2e01fa0dfc3f902cf07cc0fb8311056d01fe0858167073a187430a88bf00fe29fc4d38a0107ce07941188233046e06fc0858a7f0f6217fc0fa869103ee1e0c3c9841b1236247c47b8da50586293417686e50dfa1c5453d41bf8216269c0fc81f7088211240d3c3d102ca06fa03fc8bf073a185430e81670bfe07e40fb87ad046208cc11b81fd1262291c4d18a3514821ec41f081e517c2106c285844907a205943c9891d123e13746d281a7058601fc5148309127d142e1f087b10cee17fc20d893d0dca250452186fd0df628a451c82c30c5e147c25c8da51156142a4a0c6e507c21c54479ce0711e524f60fa81f70e4a0bb45218a290a520b146194931800a002c0f981f707d6241c0548921861e0ada3d6c69103f207dc51189a107c21eb4490893107d61e0c3c9841b123a0f4426e8165034d24c6002800b03f202bc829492180f60a6448389fc917f0e7430a89248f5b0cdc3d648bd8a3e12e428548ad83ea07dc3e4c30505d91eb60fc81f303ee288c4d087ad0f9205941d7807b0532281c4fe83eb07a2110415a486b853240e20dfc10b14da29fc1f385ff16762354515891d120e137403d81a682cf059c0fa81f9037e21ac19b91fa90d7042c2ff8a7f134e0f9c3c9891d09ba069c03d8299120e28aa314c3eb0f110e7608581a8837f059c085868d02ca06fc19b83af134e299c0cc874503f207dc00281f500161a4430e86150f06106c1e883eb015e40e20dfc0fd02161a340fa800b0d2207e43a2873f0af62f5430a91f723ea17644df8a7901fe21844c941a98d1a1d120b3c10b0d1a07d40fc8167213e1d142bd872b214d059e085800f000a162c098410b915a06a445e829b0c5224c400781670c2e1a44a5d81f907d21e5c3c1841b02161a3439e839d011e35a40df88bf10d606fc49881670d2252ec1f4879702161a3439e839d0c2e1e0c20d808f000a002c9f047ad94461eb44d048bf800a002c9f0906c917b22b431481670d2252ec1f4879702161a3439e839d0c2e1e0c20d808f0352003c6b48931037e001400581f7299622f482280a7249a0c5c18980e7117e08d47d548bd83f207dc49e81f70c5207e445e81f7299622b40858931000a07e43cb868d0e7a0e740b3869129760fa430b87830836023c0d481bf0016029c18b831301ce22fc11a88d78e563e9a45fca230dae287a456c62902ce1a44a5d83e90f2e042c346873d073a185c3c1841b011e003c6b48931037e001400581f3115a4f8481348ad8e5618a40b3869129760fa43cb810b0d1a1cf41ce86170f06106c0478931037e001400581f903e64f8480f4629801e059c0d48d690c520a7414c81f903e6471c40cc72b23bd18a60fc81f303ee18a445f48038e5646ea314c1f703f20a7c4a042cb884e077a0d4c1bf0f2e291c49889a307ce059c30b8a4102161a3439e839d0bfe003c005869103f207cc0fb94bb0f062ca41f4841b123a0d841e884dd01fa20640c6416792621e5c0df810b000a1a3423e86291006059c51a8a2f035207e40fb85e70bd20b2c44788ad075e463426c919a911f495c26c9266859707e40fb84e109b648dc92883af231106a60df879702ce291c49889a307ce042c51d868d0e7a17fc594891d09ba06a407e810110c225e20b3c8030d1a06fc3cb8005001624c4057810b0c5211f40b389c7159e2a9404182cb0bce21e60f981f710f20a6c81f84d7208521e681084d720490b2e49a85e91241059e4018879152e24c44d985ff02161e5c002800b037e02bc346862911ae0f9439e86770cea17942f48b291226247442484dd02ce1b5c565888f035203f447a889113e21ca43928a850d721b9437e8401141a295417c82770595059e0fc81f71242059c4f089350f7a255405c8a5504ee2506926893d8e5648c249ac1f903ee414c1d7904690f31a340df8797000a002c49880af021618a423e86db0bca179c459887891af1a443c2480387d206fc3cb810b126218a433b81f903ee1dfc2f483d10882106420b8803148e268c52489cd14522ca4489934703961b9437487251485200e0fb81f907d21e5c08589310c5217a41e8841708820ffc99985e70bca001400781f30d1a1cf41ce8361025606fc00580af08fa19dc401888f116626cc5678a8514aa07941f188d50f7a1ec4178891f12aa3694076837f00aa2832447c1f903e607dc46b480383ee07e41f48797021624c431485e907a2106422083ff0efe17940f9868d0e7a0e741b080fd037e001400580af0cee17fc43c888f07c606a440184dd268e247449a8b29159d24d636c86db15fe2c244fc87250c7e1b943d149318f2e042c346873d073a) (ReplayFast.packedGroup 6 0x20bc99c8da504820ce410d831906ca0de469a46278db6183c17d80810c4e0362048c03700b6015c6668b7b05f207f42958090910f0fb422385a50b4e16b46a18a7917ad024604080908a4b078c03d809b16f60bec292888694f304740af4a678c4a14ec0a3846f09ea13fc2f581b70b1d288e299819093f30fa420b808e93e330a415249eb8e1a310a46cc70d27b21b8446688d88d03107434045758aea051a4f1c6d30bf60f3c3c4480d847e203499f49df8a72061a4edc5c90a6a051a4ebc21d1499258e0208963125d273e18082f91485273652b8ad70dd22b7208ac00f000a002c08a49bf950e087452b47138e26260a4dec92b102e2f2a4dcc00500ba150c03149b7808e010452885450dd62ad24c6c98d008e2aaa4d8d223047e46c24d5c00b0191269629c85351276267e0218a08933b283450f893b000a002c05589fd01021b647a34987866e3e424bfc1f503e63dcc7b182371ec925ee11f911a92eb15543a249719556150c4ac49679b7e08d411f91f892c701144c4495fa12208e484c494989a6001400581f3052a07f404086db015640a24a2ca8d14f20c6c54e4941846e3e3a43ac1f903e621d249ecfb1091e3eca492c2371f32123c7cd4921846e3d3a47ecf8d1c163e2a43ac8751f110106020804712a123ce326878290eb07d40fc8874919f22fc7d88fb3091e3ee245fd2d91157124c24a924e90eb3e5c11b8fb890e321c4545813713d921c609c813f13ad206689f914f092a3db2401c9af137611fc4da47bb820603fc4dc4715913e246a389c977043a25f235dc33723e11a8e31c863f15e9046e0fc81f302360d820b8c891001e07d40f981f702e20bb233cc5bb287e077a33bc52b0c1e18a606a86278f264ea43ef46199afa080a2ffc105020625ba1cec68d0a7614f435f42c383e612bc11982c31f163e3424782ac858707d40f982330472469c24a82ad95721a9455a4233943e28843518a0884630c349ae41a98d1a07cc0fb8c73056e0fe439f419d95b211fc55c407f84620b0c03f81f903e607dc2c481a9236606748e341a9858607cc2bd807f03ee200c16181f3046216242bd807f103206760ce81a90d22002c1618bd50c3a01fc0f9829d146a138426d91ca84630b0c30e819d035200140058621015e01fc0fc81f3203e15ec395902683530b0c310861d1261067634882c30c3e0ab2085d09b053a3f9203fc1a9033a01fc08580050d1a002c34881f303ee188c30c861f0e2629b4267847d057228ac14f887883530674085868d035208cc53641a9821621c40cec10b0d1a189c3a2858b0c4e08c41ce81a9033a0cdc19a807f021617fc34681f70e8a16242bd85630c4242bc85a84d719e22b3c33c89b28b6316c40d24627873a06a40ce833700fe042c007800503ee188c30f86270e2604c43d68fe8873b06a40ce83370216003c002800b0d2207dc1ce86230c32187c31384cf026242ca1cec1a9033a0cdc085868d00161a441ce8bd50e890e76085868d03ee4e74859423182161a3411941a982161a3429481a90e260014005869103e607dc31481a90e260e720d4c07f0536067419b810b0d1a07cc0fb82b916ba1aec52386d5148606a43a28b5d00161a445ea867708c608c233bc1f703e60ae431089a30d22002c5ea8b5d0cee1c543de893f062e21d439481330463162c1184715a0b216347f841a983ee07cc03f82b905362d740ce83370d76291c19a810b0bfe1eb40d486210f76268a35dc07f0216003c002868d00161a4430c861f0c4e133c23e813104621eb447e42319fe21384863419d80fe042c007800500161a440fc81f303ee1c5435d819d0c46186430f86270e26133c09882b9245642f414d82308d771aec38a807f0216002c34881f903e607dc45586190e26133c15c922b053628aa455c10b14da21c603f868d03e607dc53f86d50db629ec5158311056e0fac49286150e891c5603f80050d1a07e40fb86bb0e2a1eb481e829b16ba50642c4847c8f5b0a7c26d8b5c8e2b1aec002800b0d2207cc0fb8713073a18a630a8621015e02a41878629056d1c4e002800b03e607dc31380af01520fe449046bb82161a34294c623046508c651d810513450676085868d0466042c002868d00161a440f981f7033a08c405480af061e0adc1f58745055b18543c4423182161a343108744833b067407e807f021619dc335868d00161a440fc81f70e8a11642bd915524564944826829b09c22d720cec10b0d1a06743a241a78bce133a0cec69100162f540fc819d0b1642f20cec19d0c2a158c03f858b0d2207e40fb90ad21720a6c3c483a704fa4f14957407f8462162c03f82ad034d08c603f81a704620ab60fc81f71d3a48c2118c10b001e001434682ad0261069e08582310216001400581f70c3a187c310861514da269c49281a7145602bc285c083208d01fe085868d00fe1884156407f821601fc118c68d0f2e1d1203fc2310f2e042c03f80050016187430a8925034e28ac057829910e1069e34881f903ee0fac3c1841b034d0b0e3cb839c80ff0014007810b058604a43cb807f0cee19ac005869103e607dc0d48bd50c3a185422c850b015e0c3415b83eb2611142e14383370a510b0e3cb807f021619dc335868d00161a4416187450b1611645ea861d0a1614a686690dd1fea0a6426c8b5c8a170e7c002800b015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc17d81e907f635443d8844707a610f408f8d43037a0cf416483390cda34ec2978d470c86288c6a28d3f08fe035c3ee87e11146222c21442c9888e0fb40488d39023e350c19e83f31a560fdc67a82fb05920b2c6a7433d80860cf42e38bd6859714bc06b8bf10fc10b2621e83ed07ee0fec0488d39017e01ec67a80811a76189408f8d431aa206f41648d3f05f60b2c29784470b8a0cf406b87dd0fc2228c445833f1a8a11fc214c509257e125a19fc3ed07a60fdc1fd83f31a56024469c8cf5023e350c6a882fb0a5e111c2e2833d01ae1f940f487b10e8e354c3a58d3506fa103421d433d8086112c2a543398c0a3372165c7b103d214bc30288a1123a0f4c3c842c98a5e07a46a887b10a66051c2e385c517ae353c1208d470c0a19c20dec6250c56056c69f8533028e16ec6a2862d0482351a0adc62b0c7a1494243411f87da0fdc67a80bf012234e429782fb03d20fec6a887b107e634ac1e9843d0c160b245eb815b035a06f408f8795123a228431582cb0b82077c197cd450c72326a165c44701ae00dc0b0411f87a60fb41fd8d51012234e41fb8cf5017e0fcc69582c917ae056c07e82cb0c160a7c19e8791023e2462165c60b2672189a164c3850086040c0a987f327524d143ca829f067d056e1f683fb1aa2182c1fb8cf5017e020469d807b012234e429782fb0f62111c0ad8c471a89056e31281c103d2057c46487cb01ae00dc0ad42418a664d920afc6390c5a0ce205fc3ed012234e429783f719ea0bec0f483fb1aa21ec41f98d2b017e1f7c3f087cb27524d3c120815f0592350c305879511921b6c3158d3b0c4a0b2c69f8533028e0cbc5eb85cd1bba353a197c10304190b2e315863d0c76149464d82cb1aa5057e22385a50b6e057c5eb42c9817e1f843fa87df27521f2c1f680911a720fec6a883f31a560fdc1e982c90b3618146a3817b19360cbc2e385bb17ae35141c2804302a304e40a8432f87da0b241fd8d5107a60fdc1f98d2b012234e405f87e10f961f7c9d482410362166c3028d4702f6326c3108f1b0cae059441787dd0f7e33d417d8aa1088e10f42a5935b03aa4d44214840b1a3234d41978379199a086c7d7459b8c4214bc67a81e91aa21ec4464862b0a4a34fc2cd81470a6634ec2edc6db0f25166e9a785c70b8a2f5c60c8d4e8a4b18f43178339993605ec6a342c98c42090405f87e10fea1f7c9d487cb07da024469c852f07ee33d40f483fb1aa21ec41f98d2b07a610f40e08339119218ac3c986db1a760b2429281470c5611cc2998d3f0c6a18bc6a28be91a8d0ce63108241038202fc3f0888b0fea1f7445c83ed012234e429783fb1aa20fcc6958447087a195c302860f1a8e34ec1648525144634fc2a583390a9215546a2847f0b35152e01b804302c62f5a292c66d0b8e16ec5eb8d450086054409c848783be326a19cc6211446163c69f846309e2125c2a9847f1a890b261c2838717ae21846a742738c1e34ea106c52f0419090605f83ed012234e429783f719ea0bec1fd8d5107e634ac1e980fd037a350c08e8bd70b6e08361c287c6837b1f7c9d4860b0f2102fe1f680911a7214bc1fb8cf505f60352048c3f707da33d41fd8d5107a602fc69d860f0db6024433081bd0a862dec17d80810c5106f61f68091110e351405f8661048216941fd81bb0c8619343c3409187da0fec6a883f719ea02fc69d86db0c1e0fcc69583d3041a0b2469f8535037a051c0dd8621006e02446a18bd70f2a0e140818487123106f61e985cb0b92170c5eb8d4f1a860e1408188d30a4a4ea4139833e83770fb41fd8d5107ee33d469d86db07e634ac2238449028e06f40dd862101da058c6a18b7b17ae02040818ff4859308341f683fb1aa20fdc67a80bf1a761b6c30787b107a6147c12082c906721e4a225c11d17ad0ce628f891b123a1f2c45086350c5e35146a385bd0c36051c2a18b7b05f6020406a42c987da111c22481e903ce2dec5eb854301da172c0db8162841b0fb41fd80bf1a7608341f683fb1aa20fdc67a80bf1a761b6c30783d30f2508363158d510c1e1ec49d4820d1a8e19243228c9b1a7e078c28f88c2841b35443d8860f123a08342e78786841b19b4315866f0cd607ac32a8d3f1936147c8a140bf87da0fec6a883d3041a18ac2258d470bb6350c05f82c91a8a152c302853b0c4a1e4419c8919096e22d42b6846309e90b2605f85db07da0fec6a8820d0896351c302862b0c4a1ec41fb8cf507e6192c3278d3f0592326a05fc3ed07f63544106844b1a8e181431583d3110e3514327864d1936354c20980be9153350c049cd4501262f5a313c9190f2109ce1c389030ebe1a84223844903f607f4666827300b62f5c0818626841b14ec31283f707da33d41fd8d5107e634ac1e981470b4a172c2e485c317ae353c6a183850206182c292820d03f607f466693550c4f111c22489030fe61d7c0a986a1006e09ca292d34512063062225c3ed08963514443862507f635443d883f719ea0fcc315866d0c92191464d8d3f14ce350c30582c98a4a14ec16487448bb7189429d85c3028e18ac23783ed07f635441e98a6709ea13fc6a384b7036e163c2a483398c0a1e4445485da84830fb41f98d2b07a60fdc67a8d3b07f6354436d809117ae0e140f380370c1e1ec4223843d0c4e2dec02c8ccd05f207f43c98919123e) (q (ReplayFast.packedGroup 6 0x23ae11a82371fbd239e8e0872b23991cb639693170e4123568219069053640920c8c7af0321048e1f9812291a700f417a80d6863b0c7447348d1899a17bc4ed48c5804e126a45cc66f0cfa168a0adc77502b522d643f883b286d22a629e8146913f139c0a3446f8d9e2adc98f92f70a6a11ba445cfa908c63e1ca6581f51f5a09b42578237091e28223f9c7f32891221e10893f686770d7c3e7857306761d0a108c211045a522c4fc434986924e02432c1ab1b09217603984848fe70d343f4c62706590a2617d82888f2b02a474680aa8f271de44ba42a18b660a823b6c5350a86032238fd3610bae14f422c47158a2213322f8c61d028d066e35485b5033617c447d468580121f3c1af8583011a4b8a33fd4a90422023a338c415083e062a335c2e70e0a1084116466180ce4f8232bc0f900710dae230931685b70dac16d411384b2044a31ec3d506362da443283b28c770bec30982888a1b0fa428646318c8a18a62998146885b0c1c22784410da210b230fc7632746187c39f4627882a086410b83930549176e34f8d5e899f00cc896446f8d9e116423785ef099d044e114845d094a006c9e0811300c202d497645d589c20a74371459b87964d6c2cd93028b8b1db42c392ce82fb06540c683ed2719009634d874503f2117401280f126b604c41f7817d29b516762708f248b370e4442e8cd7277a014a2b9c023258d15b63d286c9164a4edc38f941a8a97031c4ef80ce8a4b01e4242450989c20a7c62244e589ae4fe221cc8830871138e2e793f4813f01d4a1f85f910da0f3c04f8192892f0f3c477448789c20a7ca324467891e12547e5444b8b0650fa21cc89b285110dea27812a886b1704095442b81ea4d6c9e68052885301d4198855b17890a361608277051a46f2206c427231d0e1e18a833f8726023a144ccc100fa0a2219ec7a519a5069e36781a68207148408143398c6210343d093b50ebd0cbe20a82a4859714bc2db8043070a03fc6bf403980724c8a164c68b0d861afc18382a38742023a139c3eb011e0f1415d421d8b062b4a0dec1e50c263cb446a41bb8b5e1194468419b870e1d7a0c8c63726f105de3b5814682bf245c8069165053a45aa0adc6890e7905461d185cd02c1047e30e81098a76051a083c01500ce33dc1fb80a8820718d40bb40bf8a621a12059c0b30122491414f904081674764811829d236d024e92192450e1a491a048c29b0532418a02ac385054501261fd83f307ee0fb46958d5119ea024469c80bf16f6024c6a180b300921b6c69d86250a7e312427f801b11d501261f683f31a560fec6a883f719ea024469c80bf16f6024c6a1860b0b5e1ec41e9843d0f2a246448e891f275220bc0818c490092015469f852102b6228202ac0bd0176346464d840f05e2369433f838317ae01546664049806e078c0f384370872012464d8bd71a6a02e402a8d19199a08747d741039aa2350c3ca891b113e246445a891d19ea34e4059860b0b5e1ec469d852708ca138c2b9856d01fa040c5eb810711423c0c34d8474820f17546a3861b038214940af8d3f1a8a14e42e08190816701ec04d8d3b0db6139438a879481270fb405f8b7b012234e41fb8cf507f635441e98093016610e41788d190212026c69d86db0a4e041c64d811f0c7a02f469f411f8c1e1ec40cd410787da024469c80bf16f6042404d8d3b0a4e0fec6a883f719ea1b6c30780b30872024c3d883d3020e066a084c3ed07ee33d405982f11a3202fc5bd81090172326a084c43d07da02fc5bd83f719ea02cc1788d19017a34fc0ad80911a72148421c809307f635443d883d30212351413985530672351a084c43d07da188405f8b7b07ee33d405982f11a3202f469f815b05922f5c21a842b01260fec6a883d3089204e408f891d067a04e4076803703ae34540a840b38c420fb405f8b7b087a02cc315815b1a7e14e40a380bb0b760cba083c3ed017e2dec04d862b07ee33dc06f80bb037634fc2dd86351a8902ce049856307da02fc5bd80911a720fec6a887b107ee33d40cb83d3016606c404d81b71a76183c36d8527020e06f44508e2b02123a0a0decd3b0db6183ca2841078db6183c3d881e3033502ce049862107da02fc5bd80911a720fdc67a83fb1aa20fcc69582c917ae02cc64d82cb037902ce1f680bf16f60fcc69583fb1aa2024469c809305922f5c1c281e70f620f4c05d80b91a7e346429080b30ff21fd421d88c50812181469a87e91a8d02ce1f680911a7202fc5bd844907e634ac1fd8d5107ee33d4310809305922f5c19f80bb1a7e148405c8d19016603b401b838503ce1ec45518aa1088e0f4c21e815301fa07040bd81751a8e041c30284671a690cfe0f3827384e6247419f42c9888e0b220dec91d03c61ec41e98449070a10ec2078d19017a34fc19f80ed006e06f219fc3d3067b14fc69d860f0bb506f61e981bd1a8a054409c847f0b3a1fc2165c1e3012618841f680bf16f6024469c83fb1aa20fcc695844707a611243fc827301da00dc1648bd7070a05440de8d4485930474a0942738f62147429f8273114106f62dd81470aa6192c3268d471a7e354c302852116f1047e40b87f9029e074c07e81650381024e1f680911a72111c2d485b7012502fe1f680911a72111c05f85af0b5216dc45440bf87da0fdc67a80bf010234ec03d80911a72) (ReplayFast.packedGroup 6 0x183e29b8763051916be293878a8b531d5400585af083a033a17cca4d13fe16a418082f914ba06fc51445af8e9e1d9c14187548b53293c6d589fe8acf1cbc098452b8e9e1d9c3aa86910f0a149e20a82828a0f1b6436d8afe832b065452a44df83ea07cc50f8ab5148629cc53d44d5939a518c37686eb160106564ff8a4d1452250c4a48a608323144c0a340c38c1e18444e340a381860014346847d001e15740ca80a30f521d243a1814587220a0a051c1450322137c56f89e915861cb457485a90c72347c0518b7112521c8429b84d5114e141c56a44df88ca16bc2b389e1158a255456881e30f39064694d848f2521028e293846515be25744f48ae315d216a40f486391a3e064449484df11ee028a0cac1f925061cac92c4145954e2ab44a889dd15622af430481e90a5618e42d38a7e8187003c2ae807f26361d543a987a70f521d940a3851d032a030c5538aad12a22a0c4ee8ab1156a18240f481450c72169c3da8840832b14dc4d540c38ece0014346847d001607e40f981f70a8e2be406182b901520fdc047830d00c23f1c7e88e1f1fb5030e3b380050d1a11f400781f5001607cc0558aed15ea017c03080c304d61d1422487710ee60654a6d4af583ea07cc57a4af983ea07cc01b826d02a2258c4d2897695db0014346847d03ea07cc57680fd10c2017c57ac26d11fa23ec4ce4aed95da003c002805f02563d7a576c00500161d9c0fa81f302a201841358307018d18ee5678a350c7626ca573c7b50f662bf2569c1f303ea16cc569823f046a4812569c1f503e63f14564c92511f92afe70b8fd692bf3d140cc8f809273258c4bf4921924224e44af41c983921644438814513052ace31f81ba918707a42d488c2955f185c321814692eb011c4ba8fc5046e3e620e7c1cf0b72053e663814e95434adc95185d6953b03e444e87c511264b7414d8922910f30041ba8886879301d41e4890508560a4254ac37706de023a1a5c01727090d161a2834b011d28f62fc943f1b1a0f3439c94d50f0d1dbe3b793ae82430e6c0904685947a1a148894a3d88f6446434f8a3c88f715fc9a6847b093e128c0a385a11503081c2ac4a3d80321cac26591108d0b1a142a681f325623d9401791148d0b007c3428a3d2806445401794a51ec928f600f8a8122221a74673910f0e56446407b90e70a9a07cc98b911f045e2a5414a82051c4e447441c88cb222a28f4017911b072e3d9254aca8122221cac88c80f70012007c34e854d03e64c5c342937b04320d6c6418313011e2a544e09116952b1ea418980f7001212dc06d80df04e21d8c51387510b42240420e851b019d2a0600f8657007220b488c4685803e03f43429111279200e2342d0790a9a1cac88c8cbf0d0a225a2a6d11d1502118488c845d2226117c88b872b0a9a44446788d8d21cd2a06199846122321174889911508be445c00880070e5615348888039223a43ec67884ef21ce10a48874a75868a0db4196454d88c24464395911108ba444c008868b0ac615a42a6854f20f20d449ad832d0e8a1d0c3bc874b15d929be1e2808e94d70d7c9714a538d4e3232525c06701b6332251ec48f27b128de183841d044e0bb2519c08f06221322513c7632602285e95e8752941706ac9ac43b787960edc98c4a038f2e13ea4eac0c9193e032a277c4ef0536135c240946492af0024000880b8d36202a04fc46103ee01d404f801292a71f4c43d808b08da065ca4e4939846a08fc85448c38a5e230a283c47f0a42141a42cc47f10311e7629781908e5b149c2958b7c8c030efc3c244118326077a146c76510b218ac396845d0e5e4cd4255828d08be51d4003868b0e62366410c868f0f4e1de49d687290e424edc1148efd05de0c5c372864b00c227542088a9d155d1046003806104521a2c34786010f3a28cc3798a0b14a6254c55f8ab307ba0e0c0f4852b0b4e10423cec5af12721e74293852f12ad18063048601159124e622e8a2714e6292a3cec7af0f3a2dc44958939114307a445049d594d629d45378a8113aa16bc293860916e10a363b2828d10b31e5c0a3428d8e5a11743b293350956001c1468aa100c10a36396845f08ba51d4230872f146e4cd46cc828d00221cc49ad80070d16086442c8a3d14062a5447e4a038c56118422e8a03141f1cac7e14a0388ba08fc2498a171406283c7798ef7066e06ea51ec72b24fd28de3b29335051a1cb422e84ab000e1a2c3988d9904322b4c51b872906160c5c11480610b6528de5698a3703fa29d42328a6e946f28f42328a3695a7285c2328a0e952b117424984952391216622e88ce851b1cb422e876509561cc45358a95000e0034347933510b2282c394831106160c5c1488a330452294c03081fd04ee0a348d182391f0d2a8618b8728953b117451e8a73142d29fe3d79378936307d40f98aad14e628ea396c72d136201fc53cc7650f4e051a539c1fd0b6526c639689b10eaa07d40fc87170e5101060fa81f3008224824d8c07f0b7e051c32589b094cf03fc0808a7294471d940a349df862a09aa4d8c691276e1c822d9c97511fa125424891d680ab16cc02a49759f16473c11c91a692433d6c4908f4c923f119430482a092333d1479f848f1e8106ee2938609037521de2d785b7178510463d784110c6e21da48bc48f1ed5240e11a82371f5923ee47589b11f49))) (q (ReplayFast.packedGroup 6 0x18dc213851d02ca1c1c3ce803700be218407e863b034625b44998b3b127d068e06180370ece14740fa81f304ca09ac17780d70fbe4ea498981a3181e1e444e34265818600dc3508265011e0f4c21987a101020a2469089c28f43290c3d089a28867030c283843314861e863de87b88c7718ec4aa479d83e61d4c3b381f503f2289c136472d927e010c4bc47078a7214cc002868d0d86018457c899c8d731d4c3b386b90ddb07cc0fb80e501c6037c9ae82b90b611ae6051800b084e1e9431ec63d01951a8e3b1826a8c6b28c431a88c28cb307cc0fb89a3100602ca31ec00503ea07dc17688ad060e19842d8463983e607dc5798a4707aa2aea075c3e701d518de3d280a3084e002c29b85450c6716bc065460f8d1a1a4451886f3135e2cec55d43ab83ea07cc0fb804515a616cc4928919111623ec7e68fdd1f423f5414f84e1075518160fa81f303ee1aa42d985cd9fba0a6c7d645b183e607dc50c89fd14220f5450445af83ea07dc18582ec8b53109c0fa800b03ee113c2d3c2ed019515460bc87888a57290c36a8a4688031514200447f83e607dc4b0893f12b225441eac47f016504fe4b0894b127624bc09f81c88183252c4a3894d07aa0302293c527147d10865428acb152e108453645279486290451a8a3b0f6a180c2a844018d2214e405c870681831004060831b10ae218c1d94431950e2b5c54c8a7108431ed420dc4010c7910161b294c4827322f430193b0826f144c00586910196151438340eb9652184c2d840a3826e028c0fa81f70f521e94075838b02370c1c17640eb826e101405187a90f4a04e420d811b01d6001434681510842150c29f85390d8611e40e48a0910b22842210c00b0eda001434686c3127225dc49d8a091356010c2998f731eda11e448b441b8a6e15144d544078ece07d40f984068273028c20287490f4a1ea409b811b027203ac0a844078d72277a081c6eb0205101609b80a30716109475683b583ea07e40fb82ed0e2e1d4a1c5c00b018e14e4067433581020b1e0228918852f19f403f800500161a442c786f509ce13320e9c1f5001607dc9e54137814601fc53c8136839f00140fa81f328b504de09b8752839307d44bf82c7052d04e60e4887112e504de08d80a300fe07d40fb8421026e113c1bd876707260e441ca87a70f4a051c176868d0272074c36241398b4a00143468727039e04e40e98062827307d40f983b511f604e44bf82c7846a25ea09cc1f51b762b9c0fc81f7080a0bcc20394cb058e0e2c09c89f713a627cc35291f9066a19621c5cae703ea07e44c08997132a1a941c591f9121a0cd46d24407858a240a202c9d1027225f21dac1f503e607dc14b83e1027227dc4e883b513e50f860fa81f303ee265c4ca897d076b1a948de91e1058a46ba14bc1f503e625fc87d82392211073e0fa81f303ee272c4bb89ff0272073c87e910d058a43ea0e7c9771402288434681f9039e08cc0e9c5c30e85073e89c8337039d04de05184210505046e4f680a300fe074c3d387a90f4a0a0c5458753023604dc4c885cd02a2051c075c1f5001607dc07582ed01c6031a075c00b01d6031c075800500160c1c3b680608237074c05187a905062a2c3d289ed02362a6c20281f503f207cc0fb83b5224243fc888913d058a296c17688ad060e0c241858a3f14322584577829b052e0dfc11b8118876b046c54d81d301461ea414183211515074e3b381d31cd629da0e9c1d313221d9c57887b3089e10fc4f6811b1536101405181f503ee0f5417c83930f4a28641768a5b05e6196435086a50d522bbc9948ab085f31d9c3a941d38ece05a61ca87528237074c4f680a308361dfc57581690c661dcc579860505f22bc43b38283151621c42058991076a003c00581f903ee0fa408d8369831a0f4217cc1d313da028c20d877f15d605a4319877315e6181417c8a8b10e2102c4c8840706d20f4c1f083e714ee046c4dd440787360ed653b83e106d31e441da891285f31dcc57987b10836078c0fa81f903ee1c5c1bc83930f4a1434176837b072a286453b8a5b13220f8420782f31c65074e4f680a308361dfc57581690ee62bcc2038a8b05f2074a0b4c1f903ee05940b483d107da26ea0e9c40b0c6618140e9881110264ea442f879108620da2203c7730d1a07d40fc87170e92143439f42f98efe2bac20d8773081618cc579860503f207dc17c8a7707d20f440b2872b101d0be657983e10f22244c3df81d6851b151438141778d1a1cf2051c00f000a002c3aa874f0ece14ac2d480a313da27ec31b87af02ee27a42d3828d0ef2276420387a112561d94322807f0c62051c4f0851d0a7218244508936851b1a442d741778a561cbc3a740a38e9e1d9c3aa80a3083a0a0a051c52b0f321d3c3b387550a4e028c3a787650ec616a4348878b0c8a01fc0a386310e9e276c3aa85390a6e1d9c00281f503f207cc0fb871715f209ac15b80611339028e2d4852b0e9e1d9c3aa807f03ea1a440fc8379082a1e2c32280a30a6e05dc14640a38b521d3c03f86910eaa07d43b381f906f210543c5864513b60ffc38b822f0a56183c35181e303e61cc4002868d03ee1b0c37685330a721cbc23c8061014618e415b87af1a3e137c9a386e905f11bb63a7807f0d221e2c3228a228c1f183c19e4639800a1a3423c8ad1157a2ba4308c46515a5) (q (ReplayFast.packedGroup 6 0x7cc47d81f30586478208dc1f503ee108c08d43b5876a2bf43538ab8876b1a943548ab480ab028c02a840c856b07d40f98963016e0ad42818f9b1f9a08dc7c642b583ea07cc7ea89411f3902de0fa81f31f2623ac7d24055816e01543a486370f4a028c21381f500161a440fc816502f6057ca5183fb06f20ed438b839307220e546bc82b508fe10cc4bb897907c207f44c0447f82be0fec0f981f7056d10ce1ca839313721d246bc83fb00fe0014346800b07aa16a42998535015611e46a680fd08ae258c21987b71571115e29989a5133910ce4b183ab0f6e25aa1eacd79000a1a3406885430a7e14e44b8847915b2284451c80470c090ad61ca839313721d246bc839115ce147403f80050d1a07cc0fb85010b52150c29f80df08f2353415a84df01fa16c44e783d503ce10cc02389b715721a9422b43d583e607dc4c8898907aa25e2163ca21127625dc5068a1b0b720b1a219c7b715e22b645668af70b5a013a218c00f00161dc43b981928823268c51580ff12f10f4e50f86d913f9051680d8163126a281a081c2890206268a05bc0550e92028c213800f0d1a002c05b873f0ee21dcc0c9918e816f015405184270289015605184270cde003c00580b70ee21dcc02a841085130f4c03e828887a724cc04089b28217042c14c829b1fe90cd64a5831b12990b1e0f4804e827f25640f4843080ab1d4c3b380a3084e02dc1fd808f05de1dc40fc81f30e621dcc31b87a50a3a01fc00281f50016039420681650e5e0cd46a6886100f6289c16385330a76029427880cb00be0c1c09f84df03d203543f087cb0fea0f4c490896310ea0f949be89b100aa0cdc2d9898887cb3f447e7870d1f990b1e07282ef0ece1474002868d001602ac23e88ad061a13f425780cb027e2be40f480d708421f743e5878f11760f4c0e482c710ea251431686030bba16642ca8dc90cd10f4e50f8a05140e28043da85d2866b1d4c05b800f0e5e1cc4002812f0ea61d9c0518427016e0fec04780e501fa10340b281ab05de19f40b0811d03e61d4c05b87310ee603040f4869100161dc4a5186370f4a1474002868d03ea07dc15c833526c213e42938421010221e4804803120710cd60fb81f3057207a4348800b2946147429a853b093e10c429384210166020443c81a2858f0014346847d158a2ac43088ade846b124411a920e837b1cac7eb40b78146109c33780b703be057e348817b0aa1030e94984911fb902de3a986370f4a028c002800b03e607dc0af81bd016e0ae406f80a8816f028c3d286370ea6057c0de822f000a1a3400580af016e14d429c86c3018609dc3de82898206255213bc22f000a018434686c308f2058c1328d8f058e2552132c5070a55058e0fa81f3207240a411a8f46818708bc00280610d1a11e400580af1266268c4d98335135d02de05187a50c6e1d4c0af81bd00161a4426680b70a8609dc06183e51265030e348800b099a09dc00280af03e607dc08182890d22002c26682770206001405781f503e607dc06180b30db600d481c40c38d22002c2668277000a02bc49f8a431472030c36a877f20d212e452041038f7a020c49f40b781461e9431b875302be06f42a380e301461d4c3b387a50c6e057c0de8005001602bc13286590cfa08bc34686c307a611e4213866f00fe07d40f981031242058c0cc81df0c1e509456980b711ea119447c41038c260f9c3c8891b11ee244c451822f0d1a1b0c00284790a8e109c07280b9011e0d7426f8433147e28e45188103145110ce04186d70e362a9a1e9c4270cde1ad40b281de837b08bc3b3867d0a3a001400585330a7614fc03081bd139e029c23f865904ca1ec43098b29123624749d487cb09ba0f4c03e8cc101b203f40b1896287a728fc31a8a38837b109c00588ad0195057e005815f0efe1d4c31b87a50146109c0de85330a7614fc31e426583ee07cc15c863915b506f600785610ece1474002800b03e607dc49880af07a609944aa8acb158a2b3c4d98ac716ba1ed436b87bd0c5a02cc8368593037909963b38005001602bc1e986912946003c2b082650866031428583e59346271c17d850701020f9433b450b8f7a142c5218a4706061b541f386768a1707d40fb82fb0a0e0f8c8399047207219dc1628a6088671d9c002800b015e0f4c34894a303e607dc2a38433142226844fe8a1b09721ef446a44338ece07d400581f30d7a520c13543d38a8614e4376426583e607dc4b4896d1266259449f86d50106235459d85d920d9057e3a986370f4a028c213807f000a07d4005869103ee1e240af85430a6a14ec46880a904ee030c49d811b04c9030e0fb81f30572030c4d189b50166141c04081a2818707dc0f982b90f7a030c144ca4715b602cc28381a284ef07dc0f98005001602a415c895515962b0456789b316ba1b5c3de80b303472354281907282bf18dc0518005001607cc0fb86b90a6614e405482b9018a068c0af895515962b3c54b89b314aa2d7436b87bd04ee411a0afc1f703e6001400580a9057209940af89a3181e271c040828882bf07dc0f982b90f7a030c5238aa50a0e24d40af40c383ee07cc15c87bd01860f9c1448a43145e1e8436a893485130bec283867684cb07dc0f982b912d2250c4b6894d126624fc13b86d50a15068e05186b903ee07cc002800b0a7214cc05482b90ea6) (ReplayFast.packedGroup 6 0x304002805f03fa003c0fa81f303ee169c11084050a4e09b418a844707321a8415d81290b62057455c8989150626bc4a88a6900fa03fc31685ad1fcd05760fe80c10b4e0884202800500be149c1cc81f503e609b435081f7062a111c15d85b102ba265c4b589c50b5629f417d82ca82bb07f4060800500be05942d38221080a149c1bd839903ea07cc13686a103ee0c5422382bb0b621844007812903d21ecc2da86050c6a24bc290898105f6106c4c2818913260ce44cd843102b918d60fa81f303ee010c499894701fe18b42d694cb1fce0a64848462d83f207cc0fb8feb212a0a6485646119306252c4d48a6501fe23fa302c6010bfe16d43d981e90bba24bc4b7852f07c518060fa81f303ee532c7c282991e7517fe0fc81f303ee3e247d382991e7917761b391608b630014007812900be07d40fc8a2d148a28c420889790e5a3d3c7a985ad86ce1d82202c00500be07a40f981f7144228145048977127626843d9838d008614bc1f182b913f90f8e0fa81f907c60bec03e80d91e76101479e42218182001402f868d03e607dc11789630d8a151c11085ab0d5226bc4a8807d057228c22d5c1f303ee25ac4e2807d05722912110c0c1000a017c346822f0d8a258c2a381fd03e607dc7d68f910532088415c8a2c84430304002805f0d1a08bc362896303ea08847d045a7818207f418ec1f5000a017c0f9868d0d7e09b40fb82b9063a28244bb89fd127608cc4d0804300fa3d1218ec1f703e60ae434686bf000a017c4b188750a8e0ed47d68fdd053a28b47c8829d0639151e0fa81f30a8d154651c8a430dce292222bc74700a910863a3878488031ce409540c180aa193c03f85bd028e07e40f984010882112422781df01820d8422588b88183001400580550c9e01fc2de81470a7610040f6844108b202ac34682f70196046c0ef844f001e030421081610e8e11fc5c48103170e1cbca1f847d27d2115c0c2c551030a269a22bc1f503e6248428389fc884301fc02a85bd000a1082060c00500160154327807f0b7a10040f6844105ee032c08d81df089e0304210c451188e0b1e22585a281830154327807f0b7a051c2a08ae7000a002c29d840103da110422c80ab0d220bdc065811b03be0594227844905de13340fe800f02c207a422b84210b4e05ec6a682c701fa04bc060858d0b5228ac517841b145916a6040887902c5169e02a85bd00fe051c005800f032617e445c44578d1a07f43a887730e7d10ce4d986b5159d0b1e1638a1082bb266435a896e823b04740ae440180aa193c03f85bd028e07b4005877b01960ab60fa81f708460bb20fec0550c9e01fc0fa800b03f207dc20f871703fa07b42de81470ef6150c2d341fd80aa24040fc81f50e9a11fc20f8379072a00141c8864f072601fc22884470e96059438b800f0d1a002c0f981f70d8a16a40a385a3090a17e4a1f857f056e16ac05781fd0a6e14e422b81030b5907f634686c50b621514200843303fa0ab22d8c005001602bc34686c5020616b45089353058d16b60fa81c912c600c479d45ab800a002c29f80a709f116a634685bb0e85164e007800503f207dc1e883ed07d204a20a7c38d029e30622b0c1f3130e21d2293c68d03ea07cc9ae826d062a1afa0b4c037008e010c500894706264d72051c68d03f207cca60405580aa01fc05181470eca05a2290c96f12f201f4497416982d207d40fc8a170e9d07a60f481e7125d137e1fd815e88b3002c187830501950be634887990c010bde005869105ae501a0c2c55114ce2602051c169014607d40fc86550ac210641bc875482d31d9c0b481848587258c49d899f12ed08360fa81f903e622fc4b38a0883fb13541f0419d8a2e39d20c2c767089e01540c28ead0e49066e5478a8d150a1ecc0278a86830b0be4223843f014606140cd847f0b25066e346876707321d0c2238055014601fc0fa81f30caa051c2e285c31a9a1afc596826c830b1d9c73587671af20be40f98447089e07dc15b80050d1a1cfc3a1820d0586018c15683b5139e1d9c1bd819d03fa066c3af8aef156a2b5c4ca8909008e1484446818483fb16ac2da8ab0833b2bc455c8997033a011c7e6419b85ee2aac5388a39131a07f40cd42f786f61d7c48488f7111a113c21f81f503ee148c17b84530dca0bb45288a5b12fa011c0c242ad8ece0dec4bb8a1113fa288450f82330a460bf42dc82ad08a50b0e02a80a300fe170c25581470b1a195429342ad889e10fc0fa81f70dca1bac17689fe841b1a343b387431af20be40f98447089e07dc15b8055014601fc00281f90ca6051c22c85a50b8a15dc2e18d4d00c602ec03d84df055a25dc4fe8a010466282449d82fd0086083447e83371f710ab600280631af2258c43a81bd1af207d41618925055916664ca89790dae26622cac3d314190be6223843f01460be42c9c4fd03be158634886490caa1e2a2a8c5ff0f76263a17cc2f907221d9c346874f08621cfa2a3cf3b27d63ce2295c7310acd08e647d80b7236208e48f0452788fe20ca144c1f303ee0a0e21e930c80ab0154141875482070a240818a348a0f07cc0fb810b1fd113f60fc81f7284d137603f869108fe07143cc83ed0f0911fe348817b02f21e2a141c47f0ece028c20f828288af14d4002853900c2115c4bb447f80aa1d3a219c1f503ee108c9e343e183ea)))) (q (q (ReplayFast.packedGroup 6 0x1704002800b03ee01840b0811d089e111c054843105760654081860f108a10cc13b850b1275046600282ad0236113c48840ff801614dc319404380aa193c02080c1000a07d40f9876702a2018402181df08821a8a021c05500821d1c0218731000a2184007847f0acd010e5c480550c9e1a4420683b10f09010602a86910082010c0938119024a1cc407f8420824f0fcc03f812703861ce40af411983fa04642138750823307f43a8868d001e04642af87710e790466002868d01824d840fa805f03e6010c0a7826d05860154327807f00161a4409f814702321e940b4853d0a6e05ec26682b5155505a606a816882f70154327807f028e03040fa800500be07cc13682c303fa002c348853d0a6e133456487a51f420ad42d789be82330014346936100aa193c03f814702d207d40f9826d03fa002c3488a09142a21dc08c853d0a6e13345068a1108ca3f047df87a50a063f1a0b4c1f503e609b40fc88751f7224f4504413f800a1a34060936103ea017c0f98043029e09b4161833303f207dc39e878d027e3eec7d888751f4e3e2414d8a09142a05762328c44829f1a349cc9468827f169433e804100860fcc19980c1000a017c0fe81f903e604fc1b08145029e1e94390414f876a04620a2c1f303ee3eb47c88fc51fba14247438f4503563e0208cc1f503e609b44bb8a05144208cc1c68118827f07d4002805f03e609b42d2867d089e0dec39480d512ee28145108233023317747d040d5876a06f2021c04100aa1a34021847f01aa1d1c3a140d580aa002c3488041008605ec2ef864f01aa06042dd847f084e05e41fd80c103fa01fc3978119058e353208cc16507f6001402f81e903ea002c0f981ab028a02ac29e8533073a2b9c13683a5011e0bbc09f81190f4a0ad20a2c00500be07a434681f503e607dc0df82b7060a2b9c35f82ef061a04644b18921076a15847d089d714c904665028a010836281a021c04101aa0fec02a864f001e001400586911066010ca6d8bcd03020464213878b17d213a414480aa823352ac02a410b92ee042c51040d580820154346869102be1cfc210804380fe10642c98c2e8083001402a864f001e1a3400580410152010c09480d50e8a015403f868d0d2216ec0a384f1190e1cfc2aa891481ab010c00580050082029c054807b018207f402a864f03e607dc0df83f9056e0bbc18680d5030214cc22c40d58d1a1b0c002800f0252017c0fa81f3030a24844bb8a05143e282449d8877070214b43e340438016001402080a70152003c021873103521004448404380aa193c03f80d5024a05dc2dd8043028d042e2dc814e81ab0154327807f0d1a1a4407f87890086051c2a985bf0e79010e0f981f70a66116463940418082035407f80c1000a017c08c8043052a07f4007868d00161a4408587310e720c74362936102562244a0d8729020614dc2838145099a21e447a89b28217015402080d501fe03040fe868d00161a443c2878902161d1c39e855317d214dc29e84cc82171d1c18e40ff83f207dc42740d58086003c00281f303ee04a406a81850a0e042c85b829f2125035602a864f00fe16ec0a380d5000a003c0948041018207f43468691063a1cbc3a387850f061e4c14b8be881ab010402a864f00fe1a34005869101aa16ec0a385370a7a13345f480ff0e7e1e6427e840d0f1503fe02a86910016193c03f85bb028e14f429b84cd17d21cbc48a40d5800a003c0948043052a0154327807f0d1a06143a185070b7e22a4081407d8b7616fc3a1404383e607dc15c804300820304002805f03fa0154327807f001e28b4518893f13461cb41c085b70a5e01f408c89fd05fe035407e84371afe16ec08181470a7a1ccc18e40d593fa0ccc518868d01aa040451d87330d8a2914354895e81ab07e40f981f71e963d4c7a68f511d0e3d7203ec9a3001e00140fa81f903e607dc094841114563d3c7a98f4d1ea236bc1ef836506360e24a304043808203040fe81f303ee260c0218989125e14bc4b7800500be07a403e80d5023225dc4b1837f01fd046603f800f000a07d40f983990a4e09a44488733086d0356497896f00fa0bec14a89890a5e001402f81e9001e04a44c0833912c625dc08c935d088e1d9c27e8997130a1ecc06a87cb0ba504660fc81f708920c1c27e8115130a0c6c81e40418182001402f81fd001e07d40f9816502ba1d9c09281290082260c497896f13020df41ef8169052a0bec03e833912c625dc203826904da0c1c4ca86a112fa1ed420481a102320614397859882d301040f981f700870ae44bc4041800a003c060815d024a04a402a805f03fa010c22b8b890e5e06140fa81f303ee1d8c15c826d008227f2092c0550e621d1c5c440438c9e01fc2df81470a3a1d9c002805f03d2010c5348a65134e251c0b4838100fa03fe6d483e280871d9c0b2800500be088402189af00fa2542021c64f00fe16fc0a38295020614cc29e83dd070a001400781290a3a07a430885b701fe010c03e85ff0c0226d44e183650e8e04944e440ff87ba0594499896912b203fc3da862d066a06244b286070c5e38740d2422187ba0e14002800f0252017c0fa81f30596184419c8047008624ec499826901fe0bbc110433983e617fc79c83371e690b2e1ee838503ea2a0c4d7895101fe0bec110cde10c5a3f9c1b281a082bb) (q (ReplayFast.packedGroup 6 0x4f4c064404d8082015403f800b0d221e94026864b0272051a026c7a50dca010402a807f00161a440fc81f70e121c0c18384070296051c3158643016e045408d841707a2023c9db808302ca099c02681870136049a0a5c69100fe002c09c413f83c6079c4b941398a260a34041411b80aa1a4432581150236042a09bc5bb086904ae3b98a0682530134093c9e115a226f40e5404d809a049c0ea8815102e229c49587a315ba22f457d404d93ca27bc30188bd09720134452412783c610bc209840b15ba2c1c57d8a910a3e04e41ca85b9133504962708d7a824314dc384410b80820154007800b03f207dc321810a8237105c384411580fa0fbc05b410b86d202da07fc63f03ad03960fc8047157d03560fa81f303ee0c1c134843f05d903062de8543028d02de02a86910c864f8a04cc5bf0ea1010e02a807f0d22241c05b809d0132010c2de854301a9010e05b830f03e607dc060804301ca073c074c447056d039648380b701320304074804301ca010402a807f001e002c34881f903ee17040a386430c9a01f43c5818d07f24ccc3a840e580aa01fc00780050ece16fc0e7814700fa14ac6234043920e02dc06080e9013a1a3404c805500fe1a4402186bf0b7e03560a386430c9a24c43c54043920e02dc06080e900aa01fc0df807d00850306072823101aa0302072c907016e037c02a807f0d1a039436186c5037e16fc03e814681cb039407f8289115903fe48380b701be001404e868d08f2026402a807f001e1a4407f89a1141228340858e610c9a051c2dd85bf0b8204ac50a811912ee040423290ca8217241c05b80df061e1ca207fc0b7120e037c1878729120e02dc06f8099013a015403f800f000a07d434881f31cc219340a385bb0b8204ac08540e5920e02dc04c809d0082015403f800f000a1a340fa800b03e60e2c067864b028e16ec2df85c10256039436280ff02172484478818481ff0014007812b0d1a11e44d08a1512ee2824506810108ca432c7aa84932189030634681f503e609b411887670d7d02de020800b1056015405b85bd000a170402f85bf0cfa010434681f50016030408a80e502161b1416180ff1f410456002805f0d1a07d408a86c50586046c7d04115800a017c34681f503e60482060c055016e16fc020811501810486186826d0e4a1afa060c0c1115a047620e8c3682371a343628103060a1c9c08cc3b50465045602a80b70b7a00142e0805f0b7e010400580e50216045407fc0ff02060ed437f80c8822b015405b85c10b7a001402f80e505861a342df86c5006a3f32085c04100165262081ca5114be1aa44ff40ff942227fc37f823281cb16f42df868d03ea07cc13682310d7e03562238166816f0a2405b88ad0082030600580c6816f010403f800b0107032428c819080fb0154348864311e5013e0fa81f30471010e06081468083010405b807d01ca010c04d84310819010e02a804300fa17042de8b2d0d1a16fc2dd804f029e1d0a027c04101761a4400580b701ca1dc4268877300aa010c2e085bd00fa2cb432780050d1a19f433d85bf0b7616940fa81f903e607dc1368083144228245088977142a281c5068a1b0f66079c23284b9009e49441d79236810707d402a80430b8216f403e8b2d03e609b40fe8041017202dc06e80e50ee603fc32784270cf219f42df85bb03ee213449083f5056e1ca404181c90296035443a40ff884e17042dd800f000a04ac09781b706ae023a041c1f70e26020a072c055008603062dd85bf02ed01f602a80430b7e16ec346873d00aa193c02180b7084e010405d85bd000a1a3433e867b0b7e002c34881f90ee21344060807d01ca1e64047831301c21b1410680351f65039603f818303ea07e40f981f7299647d481691a50f5a0a1a03ec0c10082015402185bd0c9e0014346867d0cf601fc05d8691001602dc3b884d103061e3421385c10b7e16ec2d280b903fa003c0fa81f300fa0ccc05183f501fa10dc04781650626038417b83170d8a039407f836702060ed481b9205235e142491041038d1a1b140fa8233143e28444ff86eb244503fe0e4810a81cb260c0f3819a80fb0154021868d00f9030602080550086193c002868d0cfa01fc2e085bf0b76113c07688af08a102de02a80430b7e07f43a84043808202e405d81fd00aa193c03f800f000a07d40058691028e14fc2a280e501be038c09b84cd008613543a8876709ba02dc04784190f0a0544398872f025206148558031211502de02a807f0d1a1a443cc82f90f0a1e0c1f487930bf9010e02080550c9e01fc0a380b9026e038c06f80e50085020e08a94ca808707d40f9804100aa193c03f81470a861a342a284270e8e1afc13681fd0b461034a1f85f90086020c08e81270749020e0fb81f3088e0b840b285430d1a14fc02a84310c1e020c635873e81071a342a2853f03ea07cc2a186bf04da001423c80c1016e030c4d08a0d010627f2061c68d0d7e0ed40618ad2816f07d40f985430d1a151435f826d0a7e16646878265263a0f5402380b70dd62b2a060c1f503e61a3435f826d0182166468780470a8d03060fa81f30d1a1afc1368163046641c2021c00f0016023c0f884df032501060fe80550c9e01fc00580c1008217040a380430b461d443d28427081a50fc07f8119019614cc081844b0649040e090816500aa) (ReplayFast.packedGroup 6 0x68634e91c883370b6408b924e832b0b6408b90c4832310640634189952a1152096c12f025a03bc70641858bc6051a0c1c4d7255e11a42b184891541060638e86c082f70c141848c8282ef0b540b8ca950cfd05a60339387183a11320b3c7e926b5038e011869901e20d34a248ce5065a038c10c41638ec61a5426486c50a8212b20b0c06d08dd057e0fd88fa82bb22ac49e40bd8d3a02f20a9c30d273500962c68024829f1a746f840ff882603fa0a5c0ef10c9051629788d2827f007450541398d2a187a09bc01b0bb504ae07a82548253185c12041278022212a08fc0f10685046e1a882bc8233008498f4115803221ba085c01f19cd040e00c8d5e81cb1a549d140e387260cba06cc0f10691035630b86308187170c08f40bd803e132a05bc7630d2a1cf41fa93a281471d4c326875081370ebc191409985720c349f74081811e0ac412e813c80ff11743e6407d89ae0a6c95f92af0ba221fc44292a7119a209413e827b0dc607fc101840305e60f6c3c883832855015623c871f0bae1d8c3379489057d013e45c8552809b1d543a88c851172193c2df8146808f1b4c55b40438e5647c2020c72b22cd002e29f84fb09ea025c9b040058d1a015402685bb0b7e1d0c027800b000a05c40518701001f0e443a840058016013c02a804d0b7e1a342dd873d0f1a1d0c33685bd000a19f433d85c1001e171409b8043017a149c1618040808700145f14041866607e40a78527275a04640a28fb88017013c02a804d0b7e1a342dd873d0f321d0c021866d0b7a001433e867b0b82169403f800f00161a440fc81f3008228a452f897d14a20e3403e8a5509ea13fc261807b008e0d8407e8781128614bc17d87c6808f29444be807f000a07cc0fb8399273211444ff8103008e020203ec055009a16f40208a510b8225f42dd8a590b7e1a343a1866d000a19f433d807f03ea07cc232807d01460e649cc845112ea27fa03ec055009a16ec0208a590c1216f452884650b8225f42df8a5f071a1a3407e85c5054200dc023852713fd01060278055009a16fc34685bb0e7a1e6402085c1027e1d0c021866d0b7a001433e867b0b4a01fc00781f903e601f41cc83610a4e03f409b803700be073c18986a10d7e4f7c04786e50df60ffca78809b0132105405b8a3513c22b345688a9705e2072c3d980d4816f02dc55e8b0701862ba205bc7af016e27745188ab91526072c17880d5871a0f5c9a440b7816e27dc4f480c3871a247a05bc7af0c7e072c0dd892715ca4d3c1d4409b827e25cc4c4898f17ce266c559898a813302640a987f10ff24d1c485879f0ebe2c1a04cc381071a2a3a040c5cd1f2101f602a804d0b7e1a342de86c50cfa01f419e872910d2304a03ec055009a16fc34685bd0d8a01042e0813f0b761cf402185a50cfa1c84573811900fa272c4fe8a09144225dc50f840f05e20e343af852d121a114c6d28a2507ae04aa03ec00f0016013433e866d009e146c24280550b7e16f434686c500861c8408c80050b8201fc228867b07c201f451880e512f101f61798055009a16fc2de8119000a1704336807f08a21a34362867d0cf607d40f981f70102030c56985b300fa0a6c445408180aa01342df8ae70082170409f868d0b761cf42de85a513ba2ad455c8989081e1ba41c6875f157a24343b98da507ae2a4a03ec1f503e62b4c11a85b2809f01540208043009a19b42df868d0b761d0c39e878d0f3216f433e85c10d22013c35f86c527320c54a44808f0f561c243398098809f0ccc002868d0cf601fc02784510732073a027c1f5001607cc13680cf275a04640279293006a4882027c1f503e609b402789fd146228ec569815d0b65013e0f981f5009e475c01a91ae809f07dc14d94cb006a490a026c04d0086015403f804f03da192c0a38513000a1a3429984790a6e1b0c29c8061001602ac288807d13fa28c41d5893e80fb1a34361800500c2002c05581f303ee02cc04d807d143e282449d8a0d133a124c0408d2080fb0014346847902c622cc03e409b800a1a3423c86c300c2002c055859500fa16a436c896880fb001434684790d221bcc1d58954809f0104005807d0136013c05b80cf082e074a027c04d0086010403f800b028e013c29f80c8809f1a3400580cf01921db40e980e301be1b0c21280d513fa154402740d5800a1a3423c86910016133406a8a1115ae2b0436c88b302c5035634686c3000a11e406a8a0d15962b44373804e81ab07cc0fb80b30d1a1b0c06a83d30db221e455a84e115a503560f981f71166068a04dc04100fe002c04d81470a8a032204dc07d0082002c3379443019d01f6020805500fe002c348807d164a14f40a38aaf0c9a02dc08d856f1836020a03ecb250016010406782eb00fe020c17b86e500aa07e40fb85450dfa051c3158643016e04541e8808f02ca1d9c094404d80820154005804d058204e432580ce809b010402a807f00161a4406a804d0ade17bc093404d808203544e880431452013402a81390cde18ac325864d14ae298c209948914ba135417e85230f4624a43e588f70e321a8403e8ddb0db2295203ec1f503e609b401b811500fa19bc501807b01b2250c189809b04d610fc085413981aa0104093c07f0716051a06ac04d008201fc34681f5001607cc0fb830701aa0bb421f841704d602dc0a3876d01c6))) (q (ReplayFast.packedGroup 6 0x50c01990f8827714742188f7d0036465414d831923321a6c95d858109a623b409d451da32e3e0c0a184312341142e0178d888a0f044c283800f1efd141e007802b21e5050e00d869b028615fc9b0815b0f82127c2c88a8088ff0dac15e84dd08fe142c01985068a170dd462591968a0f315c87b44dda1d200cc8bc447f88fe460223cc69b0b0110e630a878687c70a641014041808211e216ac0331ec1010615e84df00820b5421c82bd071613fc1f1872b22ee461426e918289ff20b415944fd836e029a22cc06708b10b5621c82bd105a0acc6fc404188720af441682b30081094e16a825289e715a440d44398872135226fc6d11c59135626a919289bb135c9508e8089ab00cc87944cb89a64be2258c8b51b290e06253838088ff00cc8754439887211e68768033230d10e615e846106d611fc3fe838b110e10e4258847909871b2425cc7a51d5d11e61c5847909ae365443f8885254e20ec41284bd0716140c765917c887311848ca9179230210e48cb829b08a2045c26b88e504424e3c8cc413b82764232258c03321e910e68bc8439232d11fe1b584610fce0e2c23f84b107c200cc87444b187c245e2256c3750fed1266359833c88ff465c23cc03321ed11de661928488df17942be443988723a02232c4d30d55116600e801287630ec43fb445791ba060a15ec2bd08ab439c229c03322e110ce17f85851a6d0d861b0874707d21e1a0adc1bd0eca056a09dd179232e39c48c0400f8d2e160422e83f50ec615fc09d80b7256e03941b08433001d114614d88250f8a33541014437846e32e20bfc2c114950016002817e812f001404b4435800a199203fc00500fd10ce002876e869700141a54431800a4f6a217c0051b250196002806480a300140284427800a4ffa210c00516c9106e0028880882f00144e04413800a4eba208c0052561103e0028d8a881700144024409800a4e12203c0052559101600292a4880300146c043ff800a231a1fdc0051ad5004e002801287eb001434943e38e5646148bb83e1853608ca1efc26700b90eee1dd87f687bb1c3414d8c42876b00b41da42bd806200d4877423389ae0af42b18233274a1e341998b1a87af00c487743d58066439a1e9d2ef25cd0ea600283a8876b00141da43bb80e20ec21dacf7d256240521d6c29b09ae0eb21d8c3cb0ab64d6a1d6ca9d056a12fc1d5c5630b9e538a1d4cf7b2562404a1a2c117266d09160a18375295204b6122834506560eeca4987670cfd016e1af87cf04de016c096433b8d3e0d7c2c680e5067504b6013858d025a373a1d2c01900710e7634e8102871b006432b41ef86361cdc59593010c8e07ba1c5d0f1006646420b1c69d0206093c462816284731a5426486c50ce6129c11c80b686f711841bd43898036202a1c2c69d09310e06114944309910df62f294e483fb00140fe430989460c221bdc95703f10dae872803322d10da614c92f086cf1fec02f43658b8e170c02f434d8a6617c21a4c76909521afa1a1c76b04d50ce614d829920a50cd60178f9682d7136c14e81ff104651843ec889b011605ac25f41eb8a6a07aa0dfc511037d0cbe06386530a350c96002836a8627325c0c940ed8c3a15d204bc01b2709012e189853f012e012c07641f983f2336a18ec3f105750c6e2bf8558862f14ec255431186221b1a18ac31520da0a648ef4315853a0b84813417f803e05fa0d0c147062a068434b84b28213008434d857f25760c540849360834300842bc81a0862b15e49a14309893e051a17fc003022e4d820b0c69b0042058217ec9d501da50f42208e7c85f70b1432d42f9846e310a17bc0050fc50bce275889e85e301cc38a41a58aca06920f9c89d03e50b1e27082c685b3138416c42e1853e0a6c82242d999fa11a2168c29d1c4d06162f5818485970eb423442c7a8ce24b2161c2490496023a15fc24904961a74263835b011d046e14c88250f8a4b0a083c0db020d00960fc845d004a163408d80f106a24ac40a88bcc857b039476a92b6856b11b49d2887f06664a9c9b693f2855b0d449ad42a3907e20dc3ec888325ba0224234804503fd0a8641f85cf11064fd214bc1e50c263372146c7990e7d0a2618682a2850f006410a4277a4ce1cac94c426d85a20b7c02989f91a0909a641a83b081c3023c226807101c23322132c29b28c1095608b868d10b5090608b868b00324bb211cc57b028d08d68318033201108ce95784d7258900961a880248247000c00083cd1b1a2ddc2fd8123032508c69b881928443001498b421d890212f2106c55f0b9e527a0fec01502fd07de6b681c083eb03e41a88889043a160c5f9935b0ef21d2c3a041f3910a50a20f4c3f92979079e3f781991b89011e36980470a2204620f1c5bd0b45075e22081ba83ab0944114417f88be05fa0e9d1d90d324a4a0e7c29d116d072e26d81992389072601780351f09046608b800925ee046455b8bd50b8606fe28a8146837b15dc2cf8558822f1a6c08b41bb862633220d4c5c11659068e1cf9454834313cc23b419589624d9a08bc2d9022e06540d0419b819e10343844195832a066c16c8117227e49e401891ff19860dd46259234832b0c640cd82d9022e1cac0d481a3032a03cc93a41a983361cac16c811724ea03dc8c341a385b2045c89f819b066e0b6408b803123fe49e46618e872469) (q (ReplayFast.packedGroup 6 0x11c99e8fb4837b04cc0de82a1008e00b47d58fd30a7b0f847ec41bd8266510409981bd0a7a15b42b4802d00623dd46da8db100f915b601680311e9114f609983dd805a00c47b341bd826606f21d5c01700de06ac674436b8a9e11b2198c06f0be6076c0c64133806a1474099872b043f00c48994149965a45cc0a4822f0fd504ce01a800f1b1a0d442ba800f043e1474295800f1b1a0ccc2bc85690062400c099822f0403080468d882309121fb45a88b2c843f087c1ee83cd00de136478b82990ac20bc42e787d92802064a10fc52b1b1a0ccc26c85790ad24e940188299053e44b2099c0db002a0cc46c683911a5d003e10f800f006a04cc28e42f1907e208c1b5421f806a087a070c0e119050a860168fc2843f087c2b682a1101214f4016857d1f510a8610f81332875087e295821f0da204cc275851c843f15b410f8047008204cc15084610822150c0598e270f8a07cc2c242a1a4820f84947421f8ada04cc150851d08c20c9420880b30756087c0f982f120c50eae3508ff6843f20943e2821e854315b401883ab08c21044892856f24c6412c16284d90532165c150827a8adf118420883ad056a418a1d5c13322990bc693082b5856a0eac2b041bd808e15ba099c72b006a15ec0238041037a04cc023857b19de06f42bd924f07c24982099d25b05e2507422e81330822498c269904b181a0a642ca4565a57e134c2b245978532527c2cad2c925cd164e30b84f48af706f42bd8593006a00c4012913e8b27011c2688031006a0f848a8457d87c23f3a2bdc035008e15eca1c8031227e1a5c252801b02660fec688871e89a300d4268457b837a00d402380410aea15ec2be856919e200c40168f748b0b00c48a8457d80620f84844457b808e01042ba85d90ac215e42b48cf1257e134c2b290628af300c48404575806a15b22b7c02d00623dba2b6c04709a11596033801501b610447488795015218845704561a93e224c44e92dd0f8a0daa1efcf6708223ff20dec04700820f7c2b685610da2159401a84630379156e01a854287bf156c67740e1983a007403880db01c205541ef455b8776156a2b6c0350ad907a634a84a503d115b61dd85428acf44d4019925a83d3006c02a41bd8bb249840f481bc8acb00d4209924e8ac300d49144169983a29bc0b4455b8062449a2accfa9013e3f2a2a8c2211fa1102e00e840a8a73122469e413b88ba04ea297d2f30a1d149e08b85968a47140c42144ed84024bbc13f41218d921e94090833c89d7118417b44d18062452a221c4d9183d0f5e325937485a70b4c861808e85e31b2420941e989ae33c496688930ac6122446e8aa0837b493c11d9260808f11fc02340518bea1b3c0048003022e26b426882f109d615640f69360808f0144023819d806a4752023c051008e39d45bb85fb033a134c1eb81bd0aa607a21eec03524e907a601a928d25224a3c11b83dc837b011c2fd8e7516ee0f5c05280511e2d069e2fa81bd034d011e23f804700a200d48c940a58bf62ddc73a80a503d10f5e07b8442876b09542924051806a0142052c3cf0d0621b406280a5031d014602883b516ee13b42a3852308be151c4168526876b01440b080350a5e461c028807b0a5e117c41683b480a300d402883d70a8e35721ebc0510a5e45a2028c03507ae01440f480b30a72067436784130aa114e61eb81e90a8e156a028c03507ae01442a38538824700b47d440518a560f5c0f4819d105a0144091855b0532154c2a8c031086f453c21b915287af00d429783d68a8f01dc07a845f0246004a0f4c68310da07a44f1452f806a14ba2a2c02d1f0d14de0168f8c8a5f011c266c031220506fe25481571659069e03686cf034e133426885ef08e5069e0368515037e11cc0d3452d86e60f0c4034521805e3d0a283c6cf08be1a5c1fa42f189ce18743334047806a011a04ec09d13a9095608b8416823313b41788118808f141c2968551008e14b426e85530aa2141c20b8255086a148a12ac2550a5e1cac11b904b0a161484930425584aa1cac29b452f805a3f32293c4110a4d14b6296845f082e045c297452d8d9e117c1fa85530a0e02cc08b802d00e61b3c22f85610a5a10d4295452d89aa117c039802d022e15142a3852d1fa1151e08b8073086e41942a392948a8b418494986b70a89158682092451f52101428f92350d6e42c22adc72b2451154e22f86cf05ed1376367845f09b9154620b81170b35151e22f80650a3e49ec35b90d88a8b3f3428f90d48a8700c4892453d805a3efa29cc72b2095148627085208a6f412c93086b7217514be20894388a5b3f3c3e18fcc8a5700c489f4047808e149e395941c808f117c208882d008e148e395924e81c3038422683c5270d148614f89ea8a3f005c009451d80624532285c03122a5141e22f86cf05ee1b3c22f83f50a0e11fc946845f022e142c82f84112875142e2859241022e166c92e8237005a3f2c032825524ea434c73f881f119a4a3c14f84e1271d142e21b829b251d0f4e14c83d30405141e367845f05ee11fc26a929089bb39e41fa44d58d96145c2b6447f882e045c42e438b80e20b8c9c9436b8532248a16ac2d51efd0ad614c84d905690b562089018857b00d40178f788277006c00940418082083c23f872b08fe01041b582bd09ba141c26a838b0a1604ec218850b05aa) (ReplayFast.packedGroup 6 0x10428186d108c200bc01a803309be07242e680710a3e1364848943703322254449889911d21f4c40092b3010e0a541478d0505820e9c6b786f702de02fca3680fe8597066426c82ca8b6b06740cf809b033a067c29284df0b69131634d84c488af0084581423d9106115a0cec23d0b6e20b42e9819c8b6f06741dd819e833b067c2db86d11c5a06722dbc19f0e561b447168ec089430aa4147423d8b6e08f40cf8c070b61089625087692935067e11285d702861cec2a485c5033e03dc2a48033022e00443ff83af006a43ec6c1910b0d9e4414281802f09ae3d8c97c932705820a74a548a4b1ff1050e0a18ca08baf050c11285d7194220b40cf45d7844a16dc019882d220d16de18c85b68ba70c640cf45d181b6000c12c82571959089639d85c50ba617440a185b11a8211842088ca100663fe426c94371126227443d87c51b2a442478982c10449174e6ba885d0ba332cc6ff82b30b611736208901c8b8f39d4062817d80ee2ddc2fd817c8b6f239c0a1c73b028616dc2a4819f0b9916de0a185b70b8e17346a085d10082174c0cfc033033d174e2e885030a46225447480331cda03f42d8811327da442411682c126ce442a2e8c1650066309a2e6c1430b6200cc15990fe8b8b00cc87e41438b8a171c6a081430b61171e2db8d748b8b1cac65945c3875e176497d45c189a6041a2dfc69b0cfa12843b5948c8b6f16dc2dec69b08ba16ee3678d828b6f00d42db91a502c200bc7c2806500a21cac8d645b78b6e16c22dcc45f07fd16de12a82b28b6b00d48d545058b1a14122d9c5af099a16c601a85af8d5e46a203fc0ef00fd16162c28e808b5b4fec9c745ab87f60c4a2d4cf9f005644622d3cfab005644a22d2c29902363a04270888511ca1f64371808b08da15a4075459b80de004a2ccc44d167d165e6398744835f005c0d781308b2b13840e74585913633121e4c35f0791073e38681ce832b0654421457d80ce185c30d8ce8833b06748d6457ba82e516215ac0f9056915e622782ec836b06d40c94575853a0a7c8d1456f8fb64aca2b6c0f3112d0a1e12d82868acb041c128456189b24b2ca4f45559f763cf47dc829d07cf1c3416c4329842e0ca410c43c9a5c60d2e10b944504310cee34e8c9c862b007c01c429787ce0a5a189c2750629075e18381d682f711240bd43018602294a156c39f0fad056e2bb815a80b70cec02d857283f311840fc41538732054a027c555009d08de07882ac801f07ec00740558d2a0152095c12b079210744824225925a442a0cec00f03390346068877c840303cc28f4133862e517425540d981ee027a04dc1172509003e01a809b001e00c48a7409b806a04cc06c846101361584018802d210244946998f6c8267011c09982370062158404d80d9006a00b4100422388223d5a100c461040242047b68299069651841d78040813700c404d8047006a452a04dc1330ac200c411b804701b2026c01a802d0446010404f9124844739fc41187d908c21594100409b81b204cc11b8e7f1042214c40f92a710461fb419b8561008e026c1128041044601bc2fc943f0646158c1d3831281b300c406c856c844b207c953881d10520894190827e8adb00d48a645618ac200c401a85272249159695a91508ac300c411b813301b2158442a83af28c20a6c8474561826608dc73f882110a6207c95383370062036401a875d01370ebca04809a826700c401a813284cf13646ca413381b2099c09985612266011c51e804107761184007914f224a08dc2b2802d040115960b591508ac303648a64559a09610447d940d980620362197c6f5065d036606c8527006a0364007914f224a15643e191508ab3004408b81bc8a5b045c9af40d98e5600c406c4471a0a210447dc4437827e34ba06cc03501b20eec8994201a00610447b640d981b24494007820107f6400a100c299086210da08fc06f0275036689f80d92266449409984710ad2003c0239003229e08dc0168f6d023e36341998200823f15a407e80410bb2159206cd13f226604cc8409125005a4cf4238811f01b214b40478549001e011c02085d920063db48a78a4b003a036c2088237060e018450e947f28f617f2238c4d905e21584441836a8267011c8a5400f801e004408b9337006a04ca16fc117002208842384133801e011c16f804101ee04cc28e42df85be003c3958543006235c419b8e8722a10b7e099800f006200d4133d13301f24532099c035001e00c4008840f026607a4a594133905a44fa007c00f0266099c16f803504ea1cac016855885bf003c099842904ce00d4a0e426790da1a0c1e788ef0d2a0b7c3b183dd04ce05b4146844c87bb34f471884c88267003c099844b001e04cc2fc932f006a0f742ad8047001e04cc2689439287e158c23084110a5615e419b84070a7b00c48014407853213649d243dd801e04cc51e83d3806a087a150c2211eed06f611091528267003c09981bd005a01bc09d83d2837b1cac09982a103790f4e0188f70854300d40078407001e01bc09d941d00de04ec34b845d1b1a0884199802d054200c479b42a187a600c47bb41bd8266003c037813b07b904ce0238133037a00b450782a10e5614f47d542a18e563f4a0dec1bd02660a84016800f267a3ec2150c1bd026600b4150800f0ada4cf41f08fba8adb4cf47d342a1801e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecc08981e124be2a5438680d120960fbc2198107045e122426988d881a33a043ec829b09b6161445b93fd0a020b04068419d80961cac0d6818f033a00cc89e8d0327423c1c11e8522833b00cc89a8caf1962140c14d8d9d03c23a042c2930f11363ffc54a85c10979063e08b80110b7504d60ce91b680ab52a408b800304a616fc12b80b700aa1d8c04781f10b121274146814707e617cc0ed818e809f00bc7ba404b809e0704025825106720704128804b026a4a449209287088649d494783e18536135c1f08451251a23949c74443a4824a1c1fd80b320be4a3c26d914d00563f2c08f811300824a3483e83a9921e4e3a09ac1c10b3e012c0e08251026a0ea21f3c11b08850ea697e8d290b560e1e2818259197909e69c78279286d0d7682d825920d90d1669485030b0a4a04170c11b09b24bfa09ac1c104a2012c1fd82e104a20fec97e869b026a41b48378503068a01041d78e27264e20dc26992dd1ce214147f9434587f6047c2904135a5fa0d1402080331c4e45748af883f09b604d21a2c11f1a2d0ce6916926d24ba499493585030b0a413c1fd825924a50c4e2818cc485ab00ac7d941c18382013e364931525ca0ba4a54833d0f4a0e1c382804f0f321e0a0e0c72b035a012c2b381c100820b54914926102fa412c1fd8339249d0b56679831307f60b5492c9271067308f411d431385aa49c482a817d89b605f474042d58066148c44d8e812275070639581ad0096159c0e092291dd23b94930831305aa493a189c11f04ff3ecc015913283831cac0d6804b0ace09fc91992310382489c26b84b1005e48bc1228fa684ff070413f8ef11dde496493882d580fa135c2a7945f1d0109fe19c8503038239ec12ccea3047b226c74041c1823e36720d6c19d238505f644d8c0c82bb52a412982570ec61a54047835d051904261df81f1152a308a050c6c90932360a025cc930096057412880a124ba48b4649804b24da117c935829b0cc649a4386810900ca1044929817d209d04269348fb709260962050cc930096057412880a124824a3c14d929100e6117c2de92750212434c22c801720be3f2c27082a304f609f46cb907d05820e9c9469193045a094c2fd8a95035a064a084c29b0d9e117c19b8e711d0e207c8c988cd16ee360c269938f26210286649804b02ba094464980a1002e0424050845f08b216f41898c93002e117c22c804b0d9e0bdc1d481a30382123c0178fdb07ce3d0a0e0cfd7068a13fc83541a3a5063f0c11e927e814316f433180a1216a48e4926924b066e123c243904503fa04260178faa8143117c050803708220c4c08481a3066e43248708ff308e2437a0d1c2030346208c40f8883254e389c8cf919d16fe0b52050cc93009600a405090c921c2438c7ac827f21bd028603d80a103820ea60178fd883830cdc22f8e87005e0b520d1d2811d0e462a050c33700e6324c2fd8e7516ee02840c68193018a0e9c114822d045e0d8c25d8e7e82fb123c16c415d888a16f4649804b08be0574395922924c6493c0be855924c2198c92f88bf101905f614c811b11ca4984270938f0cc6497a0aec4450b7a05f4395815d03fa324c00e8db70752198c22f802f1ea63eec2b481c082bb1cac2de8c930096068c00b815d075300bc7d3415d9b6e198c019802f22723ef40ae855483470ae4395817d088a16f40d190ad207a48c435b92268347324c01481e1006e012c0d1845f0cc60ea47f590c1217e11c608d888516fd0ea62b481c1067300cc89d41c1a72e3a0423888831e39068e19c81650d9e496485c92572092066433192550e461c3460a88331616068c0e0417d888a16f4395817d03fa36720eac02f1ed105f60be8c93002e36720becc9308be00a401b8109075245dc8bf85a5230904260f080730d9e17ec0be85c703b2384c0ea81f102121e22222cc93009611122d5c03322b9167e01991288adf497401991368a2f1f1483e44ff910a1672222c19d1ab909460ce91d4828709440a1404f816e013c98040b7a952094c12b80b7011d0966935825924d10fbe06d80151a5d0eee01991348703036c00a805c85c316ac170924c868b492c08d906a84ff123c406404b80e6145c174804b0d9509664068fb6848b09641c08d3c847b124c4064231891e12447ea416f86b61d12084c3ef0461012e065804b045103fe372808702121b940b7888701fd08e629383ba839300c487e416f8dca05ba0d1c5e70f1105be0438109010e475407f816f048a03fa096c375295204b46c1416f89fe472207fc08701fe042626691a881ff137c07f8087212e470c0b78109239211848db81a323a607248eb823922d252a40f0872323b21c3426b823d0012045c1fa815b04fe34dc255876d0cde077a13fc4f9057202cc683423da3b2135c230841103e6408c059856e8473068c8e9943f088a158c81184d923b202cca6141c9a3923c4c8ec82c1039245a41d7827f107e08f441b41c984ae3c4c616825901ee17e4a1294e70e96167c11c41a388c2217436781171b050426043810909be46da084c0870226475c08c809700360e244ab857f2576476417f84d3093e128c54094a90b42077c084851b019e408c16081ce82df021c7c6802b2205046642e86cf023201420a1c05d0346023a07fc08723861cac8ea40878e7606740cf81430b6a11841a280d9096e) (q (ReplayFast.packedGroup 6 0x15fc688936106121e5c378873d13aa218402c84328303105ca5a8445006a060429e846104420c7493c927324f649dc17dc29d09b60bea18ec31d058a00c41cb92890b2a4a2a1cbc4d9229e073c8a8431d88c2088428543118e561472179c47d26c2128c179411184c604441cb84a527820c74399831088df098c1ee81108303098c088818107b91196416875c8303006413181110ec64aac0c082ba80a3014440544578afe202c95d936100a214ec27d8a030cea1cf43b184b2888700040018484843f433c14e84e1043d01b603684e9187d10ce10a92ab1a6201721a9c46107e90a2e1538215060e0a2a156c02306a60ab410b42e1883e0132046c69d0119087e4a98836811b023410f41c59106226c219408d88de112c3e7844307ee071404682e0843f00d422283e7043d111639580350a3905260a4892c888703cc2c18a6a88671364209c4e3293d0f9e01180f10fe50f861588214871323741c443df84e616621c4c6df0d5a1e343ab875a84cf11e4007838904ce4754395802523850eee110926284cf003c13383898436016a1c3c6c905c60a3c364841302430cf40908d9886c709b4147435d8822418a104c4d30411034622380d082ff00840bf42258d2e08921a2c4630af50a5e3d8829682df1a740b7433980ce33a20d7c0ef035d0676043819c864701bca1942e188c215b2169c0150af90ace02591ac84df24b448785d484cf10c404342578da20b4a129c02f1eed08f60158fa8841b00cc8a041f1a66e045c1d841e189b631620eac3250e6a30920e0c45f1b0506b62ce8b850ba9049e36881270a49068e22e8456834306847df4089853e138404441a19f9611e47ab415d8c3a13d20a4c7c503e5050e1d783688237136493c409fa28a07ca014c029009611dc679804b0142021c01485490236027c0798143006652a489e913b1fc2140c14d8e81261e226c1b784bd1b3a0fbc2698564828700cc0a1409f8066012c08d80a1010e00a4230809f028744f428185852275046e014804b08fe0eea04fcfff08220752027c3e70236158c44e820c8053012c05084770052013c04f8033024e44bc896815b0286448c01784d71ece12c4122912a8287045c001857f25761f0417f85910a762a0204fc04f009611fc23b92d6809f012c0508029010e00cc027804b08fe03dc02083af014203cc00180092952027c0e0802f02923dd48b181e11496036c28182c10286132c610409f8142049c0798117000600bc04f814902b606820a4c3af05363a1c132930f066e08bc1b783ef1e91027e0a48e27107e1f6444d92bb09a650dc84592b32015013e025847f01ee01041d780f3013d00a602580290066118423b847f224e0284897802f1ece10441ef8389224606b426c8563096202dc8954029809611fc01480410142021c027803308c21164050815d08f2068a0dac4d912a5068e0a481b50346389a0dad163228e0b8480441a3907e226c3e281f322920c4c800415d88fe0ebc8028d9b107e11e40ae888322b245045bf9156809f012c23f8029008202840438033036a012c0f880a108c2070420881a3066e3a1c02741c1875e0524713930f107e20dc41e802f06c6220c96e885303820c8c12283371fc6421c133907e83e30fec0a48e27106e4b741c4802f03833d247388f74836b0ebc025847f013f00cc84183371d0a4562014c029013d06b68978ffd2246140c9c8409f809611fc050809f0bf250fc2b18033224e44bc896932f22464abc26b88b48053012c225802882930a6414d9008805300cc02580a1010e012c050847f0052422c84490830a06161412c8fe307f641fa014c04b287e158c2308337035a05240148411009e13bc084c02f1ed500a6025840900de17e4a1f94250052078408481930c424dc4a7687890f0e1a243a3873e82930cdc23f943f0ac645648a0829b0c324e94017848909c23dbc0a49004835b15fc02540a188c20ba498a86c90f4a028438241a3805e3d220d0d2bb0afe13c454085910f8200cc8b1419d81fe476a0c7c08723a505fe54f81a082fb44840158fa6825b00ac89840dd81ba320a068c5e903e206d2025c4df01a2012c089c117002204b2068c2b30095015626b84b08097044c2b7804b0a5a044c0258117000609440bf92912482105c947928705360f8493a8055033a41f4869883702ba163446e85ad251901561289291022e105c943928f07c249d400480410eba03bc02a90d3251a0cdc386802b0a5e03447e582c120be10cc06d92d3018e127c0be417f8b3e34a408b8417031e06b497e83450a060d740e0825302ca140ca54825920fa432441c815d11d249fc0d1817f26cd07061c38f04835b045c00181ad038208f4129c033211d08f628183af02ca045c001829b0b0a4c9c269847d006600bc2c4858d1e463a447ac41c1882e4a6486d907d02ba16341378839106e4a5c23e84891196237423241ad806621520c7c18f033b0cdc07e8165075e4fb4115822d045e0b04276418f822e105c97e85030066345c75381e105363a042c2930f1136401c54a85c1286d044e025852d0e56044c679922882fb076c28d41138e56012c0ce926124c620b492781ad022e000c14d818f24b652a4089816502fa412c89980fb02ba163492f847d0e1a00ac2698fb302fe22da089d25b053620b49278041116203bc987802b06de) (ReplayFast.packedGroup 6 0xf061a3819c85a70b4c5b643b7809600a407c84ac872f00bc7b74387803e126a1b9c06f01950db602591a284a300d42a1836d00e2003c016819d0e560944100853686db1b44016800f07160b8c8ec829506da14ac26b87a5067a1c243858501288d0db6038838686cf03bc28f43638d361b3c2a683f480db01b40878353a22a0d260158f9a85c300bc7ca41bf805e3e8a087c02f171501b6087834703f606fc00a806d03d20dcc09941bf821e00540df80f3101501fe034807e821f07ec1a3810e837f1cac0dccdcb2419026604c80aa821f01b4087817581b6019c00a817525a6031c329851b0cfa14d41b3417586c605d2087c0db00ce043c0df81b9075604fc17092d3018e1bc4329862885c30c140ba41b9837e036c03381b925a6031c52586f10ca610f42208147056e14cc67b41b980ce00540ba830503ae198467b91730372129c27a417581b6019c176843d08460adc06482e119ed043e06d8067021e0eac1ff813f02ea4b4c170c6f118ed05d605687c8821f0d4c06d8067021e104408e80c714961034170411d81b6019c05682ed060a075c67b838122e6055c18b40ad883a108c212811d01921d543b283d680db02b400a841b022e0d4c06d806701f60db403692d3018e14542888175039e0ce4a08834880db0db405680150836045c06d806706c60bb421e843f03b20adc1f780c919ee01b4a44851506930d24239436d815a005420d80db00ce0dcc0638175039e0db4227830d07dd0db615b844706d90dce1b182ed087e0db613583ee86c7113c18383ee815b005420d845f07fe043c0df836325a6292c6558515087a110415b80ac86c7005420d806708be0ffc08781bf01b60d8c176843d08460adc064806d0a2a02b2087c01506da292c21e843f0882043a1b6c01506c60bb421e843f021f0adc135810f039d0d8e0338015060a075c330810f821e0e02185c763023a0bb418581d709910d4e06d8067002a102410083531a96292a1a9c17b05da10f46a44347824e0cfe0fd84770095083e1608132824f0294070cedf23e5029607080a5041e1b4409384eb067d049e90092192416485c2478127214a0cdc243903300d61cac90a846101b2445c900920b242e123c90c8487206600ac7ce8bc1068234b42084127824e0cfe3959214824f118407980710a3e00bc7ce40a5814a0ed419f40a588be1b4417b84c503f61cac0938347214e0cdc05292032436123c90e8487206a117c88c802b01f610447cf434780f203f422f80331baa32fc28f40e181c23264909427380661532070c0e10da2101419f91ff222a484426b80710da212dc0fd846101b20104404920f0e1a00ac7cd82730a020804851834126ee40c21a0c0db08224da45e089d50cde12aa100c461040109ce6b784bd0582224c139828e867f1cac90640e18da21014368833f0e56487490184d7096200bc90d8f9f00e21a541198687052a0a7c1de886d206a036c070433f8da213ac67c832f00aa0cee0199112865f00cc88d42bd857a45c2023c02d008d0c6e1ae8fce861300d417dc00f005a13320d2c1a50ae10bce14c8d9b036a20da158ca4b25a60eac68e851302b90a9e1f681ce854b00b401a84cc8517003c016826708620672088c01f04be1a74158923d022100b60b3802c822b1a7408a42618eca15dc39e41ef8b420c6a0bfc69d06aa0984109408d811a07ba05ec69d07ba0852016c02d054a11bca5a408d8b4205fa016c035017a0c4401a828b005a02340289438854b00d405e828706210a2e01680bd006a0c4423d94b4850f118434e82208267036c033832f25a5014600f840901b62f040998366805b02f401a80510d3a00b401881151ed9095e34e8c9d001a001ca0282870ec651f412b411580320452140c07105020a1e153842d0429045608a825f050301c4368828105560f7a140c3630431097e12f940281db139c07682f284e70a5461c425d8d9a0d4a05ec0bd07a5085e3458117084d073e0338e688237136c08d40bd817a059e34e8416817b02f436883cb02ce1a741a7935b265a0edc0048003083a0a2c19f8c0a82cf0d1c15594b88273007c1f040bd817a073c04680e5869e1a6458d80e50272059c17d879908021ddc83d936b190e023c12e945683770f0c14340bd84e64a7c1a7869d02ce0bec11080bd105a00e4991935b282a29d4000801f011e085c51b81ba842f53841408d31199102f634e834f011a073c23180bd042d09ce04681cf04e6510405ec34f05f61a7400c80bd0612302c10c9075054a209c3ad932d06531d943a484390b1d09ce10d834f05f61a740b382211aaa515c18682ed004e00e4004929f039e0ca405e830904e6508c83a932d051a209c3a485890f0e17f43248645019d0ca61a79457004e1a740b3821b06524dac1b683a12926348a17dc3c306e60caa10bc1670442086c17d8329042e0db41d0832b29260fd217dc1cf003e00b417d4167800e00440b342fb9f563f647e98fd71e860bec7ed431d806a14aa184c34126e50b1634c834104c2085a143c37326050826230833a839f0e34a5a418183e61f6c0e540dd80ce007c15880dd011d044604782b1050d01ce1e0930280a3156c34e8309296a0604088801900a200d422e872b251a417c11086cf25224a3c16280730412073a184d4b5088a060404b808d08ba088400c89572576))) (q (ReplayFast.packedGroup 6 0x6e00d880b05fe128c34d849f01da255c95d847906f6025c22e82211502101410385a10da2146c0a38ca513aa188c294805700b2523c39e843306c101a60178f3a80a70c248f9401d80fe014c4fa801d0bf6034c2c9401d835603bc02980d313ea007400683310cc203940a38587078d014e05680ab050601a40d580d1018a032400e80df015214cc1ab80530199032603481ab01de03440c685e90bf6032406240d181de06ac06a86750b16034206ac1db018a06ac034801d01aa051c06f80a906ae14cc029837281ab16e4062867d019302b40558c7300fe0322062c0ef001a02b405581ab003a2e1c22780e8815b03140d5801d01de0d7c2b9814b073e2e1a055c0ab02961a0c60e8357089902ae07780ad01aa21b41548151267a02ac20583cf02d233640ac8ec50ea5039633a861d1acd035600e80ef0841034e09f853f13e9032627a80c881a300740068d66819306ac034801d01520c3c4fa40c581de02b60348014815706ac07780690ce20de41ca83910295028e0378f650a9a0d9c83c4099874e5122041c851053621aa039c0e301c9017e01183c880bb4aa4905400d801a104200ac015001a004a026c1b324290036026800d01b6017406381d9035d017606d804d001a02b2026c11100ba017c96982eb001a036c064807308c20b6c051804c80bf020c02f81ae8107036c02f805d00e6118416d800d018e076404c8083009b0de43d2804c8107118422e868b0362041c041870f261502661d584d3027e0a540d5805f001a031c0ec850100ba0644184846105b6117422f82b1066605b48b982b709120e9c1954083836202aa02fc50100ba004422e845f05821bfc062805f01b6146428982eb01060eac04c84f4810701743728191061201cc23082db001a117c00a807b0082034406980831e2a13f41e840d38566468c2e191a481a3118416d845f01a9020e22f845d08c20b6c04180d123d247dc1d7894f15464be426b84b481a3118416d9331108622743e285c30a1e47ea041d203240247942e191f080bf036c02e851900be0174008800d0a260b5c17580990106034404781b10e1e02ae0838290813319d4169405f80ba0644006801502f6146402f809927de02aa04cc67503221a2c00a8625069a188c2cb81ce80bf017422f800d08ba2f04041405d88be01740c8845d08c20b6c0ba405d832201cc23082db001a01740aa80db00be026428080c908460bb41bc8305027e1034a55875481330c2423082db00e6117c069809901ab4ee490a40d3861201740ab846105b6064402f80db02aa01cc006807b006e03244ad842305da0de4177830703c62a240698a130d420dfca0f87e08133118402e815708be1bc404c80d50c8a0eac2fe409988be1bc402e830902ae118416d81910a9a017c062845d0d1e039c020809909822264400812f032e06dc0b983a70f1610940f5865105920472097c45d08be005463b833881cf004400693e681331764031c0332419017e06d800d08be4b4c06386530a3614cc1d581ae80bb036c031826d08c20b6c22e800d002a017c02e809904d60c5c9ee4099802a01740c8800d0132005402f84a700c6039c22e845f02b9039e00a805d00be064423082db00221174345800d025e039c25386bd0e7a51dc006809881cf054c0d4406384da118416d80110d16003400a867d00c6036c1b2805f00ba04bc254873d02a651dc055406388c20b6c00a85c900c6017c073834284db118416d819104da10fc00680db25a606c406386530296077a157c72b23e50a9e1a3827285231a2c3a14191814600343478191094205a2139c087235109b621f857883c71174006801501ce0c1403081a9862e02aa051c461020e09b43a980a30b46078c0d4410787420e8c1c040d180221174006845f0892041c06884f4835f118400680db1496031c0bc840d00990646006868f002a113415782a7052101ce18481af00e6118416d845d001a06442208449089e09cc1c091731496172c226830505ae33dc185831684e700340eb41b389ae48720c8c01103220cb40d9826d872a0e4c1c041b3882a005422d808f07d6073a0c8c0db001a0fa40d889f90322023a0d8c39b07320e020d7c01126b64c0c03981b103660e4406d8179035e292a0bcc00d02f106ce23082db04e506c623082db0b5d06be23082db06661a3c160826d23ce14bc9084179883a107c06340c39d460a6c3cd407380e61a3c095846105b61174006845f002a036c96980c70a02194c0d8844f03660e9c0bc83390cc2134c2998295061a01841f784f50912030c0d7833306120cae195932723ca51941b6432ba356519490041b38362113c039800d01b6031c0ec92d30022117422f801526b60adc0d981ab1a5e05b463b80aa856f004422e800d08be00540c983390c2e31da0d8c073001a036c06381d90022005415b935b279a023c0d883f1039d0ade039800d01b6031c347812b002a0ee40bc82b7039d01ce03983cd279901ce03980150656023c1dc81b10856073a195c015060e039c182843680e7107403942db8d160906081804a83df0b6c1ba832d04560cac001811713e208620c2c241020501ce07a807281db4aec076818503dd0f5e386829d09c24e221e9c54323cd0b9e173940b0cd50afe00f869d26fe0afc09c43cb863202921e1c117202d0a7e908829f2061) (q (ReplayFast.packedGroup 6 0x33600183fa816f50c425f408f80060e9203fc72b1f2d018e00183148023012c8d4400380221cac00140518066014a008c1090006152406680b7022e0144008804a80a303fc05b91f28007033401880028093002c7cc400980164792001c0cd00c6002401980028043002c8f84003816e000c8f991c3016e033408b801182060b52001c0f30006428c84b80f3019a045c081802b1ead000e079811700060c940ce400380a2008406e80db019a51e408383af0006126c13a80f7016e045c008811907ca360c005937f0d9e3efc7e484d700fe52a467184f91e82023c3918d3b053a06640248f151821041e08b832481b703dc08c8f7c80a300848d48107241e484407b917101e6033408b80110006088400592130e1a04647cd825f1d7a036c12d810f04320d6c047811d053a40c40d38050823b0ebc67a8415083233b40a08c66821f08bc14a82051c4e20e441b88cb0711036e13a8117000608549558d2f01b634c2083c0cd022e004411080a588de0d2204dc00b2469008604d91e70006033408b802b298d002603180f3016e045c0fd8021005200240528417023a42c4087800b066e045c19281fb016e00a400883f5019a056c08382450479041e05b81fb005248fc92284d7019a024c0158fa926ae0a5408380b2823b018c07b81fb022e03cc05b80210052029420b8041064a047486890d921ae41f414d883f106e002c44188dd218a060c26b938f21a9047601081fb016e045c052806301ee00a400883f5082e01041d780cd00160cdc743814320c64bc414a815b28f2041e07980f70ba24da418b8cf6814b018c083800b0149002605b800905ba0d1a052c0b701ee07ec014918101e642ec0668117002200241929337082e4984914925b1d02096414d84d700561f6428092b31f66412c12283408043029405b80210199029603180f7019a114c03180b7022e047412e80a4823b532403183af01e6033405b803300ae3a14908411980560332031c11900c604248ea802d241903a616780e904320d6c16781888233042402580cd022e040c4334113805e040c7e14111840a08ac3408228821f018c083800b066e03dc0fd80b7022e03fc087802922de481c74391e504ba049a087d1ff230e49e4743833f2469042601980cc820f018c06680b7001600cc927406381fe07ec0258063019903fe01880cc81cb00bc7d240e1805a46e412891b281bb045c08140cd819a038401680dd2226039408b80fb8206042206ec0e5019a00b4001882d01f6037424d915b091e03fc16f807f0a0613949e840ff81f620b412a932a81f7033412a802d01fe017407280fb022e00440018221223e00bc7b2868504be3fec26c9437113a1f14140911d05a2443a07fc0cd01ca045c017810301fe0334001849b01ca045c0088f73091e0a847ba8503264103fe07280cd04aa045c081839681cb03840668003005a445424d81170206206489f882d08ca149c8928d7104aa452c03f900322a20a7416540cd819a038489f80ff019a03ec05b882d220635c419b800f222a0cfc8928e8701c903fe066846501c244fc066c0b7005203840669101001e444a066c0ff019a02dc0148035105a03ec05b910f020e03d207fc82d016e00a407d808701fe00d4887810781ba32fc19b8e87223903fe07d80b7006a029207dc0b701c244c4416913301da00a407d85571cce367207dc0b701c244c4416913301da000c014849b2272095489a848f226e03cc281802f27a23da426c80511ffd038600580e081eb43ec014910281c302dc070826701f6059410d80ed005a003c39587fe81cf01fc79b40e181c2039c07a872b223204dc7b8802f229903d605b80ed026e03d489940f986b60a3207ac0b71b3903c601680ef801e021a076c309222103a6155818881cf012c87d40e5a23a00a48a840e1816e07ec02593bf2231037687380f7223102de05b8011001207c2066c6cd078502de0898309299203d41848455022e00441fa80dd019a0c2407881170022000c070911521461b3c02e82212426484406a903100563e6c0f480b70266483c28082c1032903860708319061200cc9e440e181ba033418481170022000c01980e11ff6039402e8221223e148c44e87c5021e44743428087041e143a072c30900660d8c06e40e180660374066830901c20d8c02e40e181aa447206ec309019a20b405640d58bb2072c26d8cca81a7444c0158f9881a300ac7ca40cd861203e408981b88193012c062c34f03dd030607f8221237d02de07880f5000600246b28ca525a607740bd82ec815b444c01991fe81571a7436981c081530a6496e88310369027688a80f9001a0d22046c02f1f3101f621e841f052501661578eb71d7615a494f91a90852479c03e9210804300cc8f9401b86120172005c28b001615fc00d400b801601642bf869b00424d8495d853b023250fc4ab847908ba088403f808d0966027413088c10f321d0c1aa80dc811b15fc34d802126c24aec29d822501190276220843f0a7612cc138866d027a146c04e407fa9520afa02cc57f0d36002c0109361257614ec1bd847908ba088402c8d83016e056c2594059833a01b40704057a1460cdc8f9400b8afe50fc4ab869b08ae000c997855d06fa17b400581ed01822752005c69b08ae000c99785ed023215fca1f837d12ae11d4005812913a9) (ReplayFast.packedGroup 6 0x3db461d823f092a1c448a841098d3a03f607e8107a22a00b4007910281fb01648928319043603f407a81071d024542083c319043603f407a80e12006033489f88831136051c8a840e180b2449402780e081fb03f4441889b22a2051c07040fd88c2055c8018059224a20fc47180fd22a20a7426d892d271e0b04a05914e81fb11840de40e1801644fa05bc30923fd01fe18483ad02a201fa038c0710bf20754a1f40a39bee00cc0178035001a444405191131ff60cdc087882307c501c614380a100e2010405b80e10b5e010403880b701c20a9206cc05901b1038607080e900b2156a074c05929910386007805d01d2038401980ec81c3038467c40e9a3e64844070c51702e9036607091a2816f002c056800b063901c60388461081d01fe18482b5075a40e2038c1f50082002c02c807100ce05cc03f9315057213e411780b701b203a405990d120ba4a2c0cc84e1182103a60748059006640148ab912708e24562074cd7523a5036606c80e901fa00cc84b91d90302408a07ed0771ff2060488540e980b217148db40d980b203640748175104a07fc6e180b300663ff2074c059099e491206cc2b5075a08d205bc059016e49e491a9273239205ac82b40b7841a00cc8809123228e05ac800407f801601fc06c4071801601c405b80d980360c24065c0592352479c04e91ff056a40c205bc00b00e201fe03a807980b200d42d88df7006600348879113056a3fea03ac03500b901c6972931505d207e41b881d7029a332202cc015001e0162035c00b23910166152801480931434313401580d6016402480e9002901ae0038059266d004e22e80270025016634e80498092005460389e70781012600a807101fa301c716868f0026279c1db8347220600ac7754015802a012411c806b00ea01648d240758e5601aa00ac0790032012403a8015006615340094079847201ac00a802f00fd012605b804904ae0b8c090838a809301e403880b70d3a042c02480cb022a03640038107087e111c0c9937b06aa500c14493410cfa19b428d82fc81b301ac00a80b70e5606d2065c01508ba118c0d940b78472012400a81090da201c447782e307160f14664830f0336144c019854d085e0cf2044c027007101ae0248dcb00290166214849702390056908805923fe01249068015214601e402e86d1086202248d48347031610a4818917109b601aa044c6d1242201648ff845d0092483400a90a300f2017401383852062136c035917100ea004a035c07900ba17640cc8c0d016e226414a880125d20e9c6824059802a428c024920d00f20174908803d8ad233c402c9170802b01e402e80cb23fe005426b9210802b01e402e80d922e2012406591ff007a40c4035801506a500f69068c0d112621ec2ec82852676158c01e91a900460d7c3e7829502d900f603d92dd0fa6484414f8cb70112080c0cb803d0666393409740d981b20124906872b178a47ca06cc049241a0d4415740cb8092483404ac025055d0126005804923fe02540248461047247cc1e591a902a60d4a063c203104a046204ac04924221184024820923520e2c14a807100f2017411c8175104a080c0ff8057081e0804907823f1f350126017817f08c202540a98048812b05fc024807900ba01c409d817f001a469c230817b2142050406c838b052a23bc1f582e30d9a481c04a94170196031c28084bd11264b7409586bb040504ae095826882ff05fc06c86cd09d505fe0dd8501065e00bc03c805d00e20364171838b052a118424781c102fe365443f88cd038a00347d186e10e1652ba0e2c8ef07160fac17180711e76054c0a080950195070677c93d482ff01e40bf805c837700cc017807900ba446c0bf80e5a5c212f206cc0d901c905fe26b834502a300347d140e5837603940a8846102a60af20a8c4610366118403c805d005e01c40a980a902a23d3c26c943711261f4c43d92b31b2a0a547d0817f0da20ef4226828e81cb06ec230815301c906ee1398239068d06ce01781b2836b00bc0a982391f2d06ce03881530026009c7cc40a9805e055c79d4079876a01e2001c003015106c6001859a802b000c00a405f8006017a0d7c00305e506ae001831a8353000c0e241a780060bc20d1c0030445065600181ba8327000c15641918006087a0c0c003030105260018148831b000c1ae404f8006013a0c5c0030345027e001809e8313000c22c411f8006047a0c1c0030ab104ee001813a82f7000c28f4005800600120bac00303e505ce00181f682db000c4a9416980064c8a0b2c0030bed019600180648073000c01c415d8006071a0acc003170d055e001842682ab000c20d41538006525a0a8c003112d052e0019414828f000ca1441418006211a09fc003271504f6001855e8263000c0c5412f800604c2009c0030025049e001935a8157000c0c9407980f202ac90680791b9602ae3698e2c80f301e42a480ab009501e60018079076204bc09384dd068d04be0018079076204ba099c0231e9d04be001872b23e6117c01794971f2d04a681884e12421049e26e8272823b15240fd81088233000c26c889d110a104a08bc00303f90036001800c821f1364441889b043a4cea084c04b054d041e085828081ff103c23740f98d3a03e203ec43f00f903de037836681e700b402e40dd8032097a06dc7db03cd)))) (q (q (ReplayFast.packedGroup 6 0x47e402a806d075a017401781171f4101de03c809700ab01dc01880030612414444390368063015401880770066000c7ff4055806201dc019888706123fea018c055022e37dc4438055006200140144075861247f202ac06d08c2026402a809100ea135c02c84b1000648ca02ac059006a221c02e805523dd0266036809900c60c2404383ad110e017204cc09900ea01b403b805908c2003404d819f005a02a204dc4d7091e1c44258815e81331184048c157005101b603b806d005a024444380632071024603b806d08c2000c0ab905280db01dc043809100520c248fd806d20710246443809a80ef024403b8079910e00a203bc0910006022c03c809924de4614938809f00ee06146d0409f88c6223c25892668133221c048c09b011702442708079053a026404f808b0fb2238c2ea860b107e24b4867840307b61e44489886300060eca04fc0990ac6138403c854903ca183405181ad04de175446f88e311ca233447487d911061f149fe8b7f08d2433c17a848d09160f64201809f020a04040198509006a035c24084830fba1f843f287cb0f7e2124431934f105e07441668243027a173c05a86ef0f5e10ec1d983210eb20e3a05ac7b50dd221cc46440a38c1a0a7427080eb165215ac48d802f0f96028c23482d910fe1f5405f93fc81472ca448d88f70f96244c45d87bf09c200bc14e848b091e0a5c051812527fa1f643e9883f11c6224c01984810906433c3708cc5080619742f081d10dd21902051c29d014620dc46e80bf0dc1028e0a2892c813f18340d24099853a1384236938910fe1f5446693fd0116175418185311652246c3e5802f01ad01e600180790122221c0198029227600bc7b488e11a4a44e4160848f058d01e604880030612118c04d80332222036403c810f030220fc83c8099219d026e1848cf8812300d4074888700660164001912080d7000c0294061801a0cd2018c03100a30144076400980b20022015c2c30271000e00180330055015e248848f1e89013e0e183f71e6500ae015800300ae027c027839d0061015e04b804f8056013c018846120460624050819c8057013c001846100ae01ac192809100c200c4035807b00b2028c015821525564dbc114402b812200c4127807b00d6026c02b8003016a158c01540b58062028c9bf806b027a09242308d830eea05bc0b840a3806201ec035809b0122015c00184610146093c1058d830056158ca38813c8057118401585511f9e0f5c7e640a3806201ac05182130fa20d540bb82288147110c018807b00d6026c048805700060a5411482c104f620fc01581a91f91026e02c824d003203742b9815d08650246018804f00d60c94048800b0006040c0158fbe812347242c0819c80d7013c048869d00d5024602b804f0062000c04886a10d3211fc0e991d3029200ac1608f131f19024601880910d1212e2048c057009e000c230869d00c3067423f818f005606a47c6883f01ee010416891d880af013c02c91b70d3a013c02c91b70062000c01581031f51013e01880570016018419b804f075e02440fd847f0082112c86b80a31d01024602b804f075e018419b81fb000611fc02080b508963fba027c061066e0ccc018800b00ae000c230847f009e026c05a90571fde027c44485cf031a0244a4840b588c2062401581a2813f00ac7a0404f88fe15246cd802b107e028c04f8fc9009e0682051d0c50352434204fcd9b106e237414c8017013e49cc03894eb24f649dc93c811b271d027e0c881af2515026e230905d03124342030c057000601841b48e8508c2027a030c03100ae11fc03081fb08c2002c00183a7075e0104037844b287e17e42b180ab032e026c101829b013f00ac0d5409b904620943f6810d21a2435c0ba90c480c307ec23f807b05320da40a1930f074e0104037844b284a17e43a680ab26e21e1a02bc0590136016423f923f00ae410403090b1066e027c922406180b200c423f80570006410491f802b1f52018411788890b9e0164a4f889325ba370c9224061802e11840b28229016a018424482470ac1015e02c8003001a08f2018c0030062015c25b80d880af000c05180e701c2017402b91a9018e03d48b8802b1ca6102207ad031001647fc0d4883f05a24842063c0a301c2015c8d4809788c2055a02bc0e701c20174051800301ea0d248188319012e45c41d781430666015c0058017035e47fa04bc2990632118407b809700ae031c8ff40f581c2028c07a800d1f3503d6015800281cf028c02c83d281c300c400140a38066000e051800308fe3dbc017800301c1039600c81548147000c05180e188fe452a051c0030632028c014803501b311fc02e40a3805a00640aa839d00b9000e07a80d90146000c070810308c20fd425b807104a6140c017815b01ce058c26c80e51ee503d634e800281b3000c01680a301c212dc2308071223e140c6fb81571ff603fc26c80e52235028e083800b000607ec0708f1901f5000e001805906320384014910f096e003c06c400381fa042c08484630632038401484b708c203d483c8df70146062400b80411ff60ebc00188371b35042e18c80fd01ea0cdc084846301c200a425b8df70146003402081431ff5042618c80e10052041e07e800b222503f601a80e1820e03f402c91250632086c08480f501c2400c066800d227e) (q (ReplayFast.packedGroup 6 0xe9c0cb94bf024e427c7cb8017025d00c640f820303fe0e0c270887f08d21b8401f83008043008400980110dca07ec0d3889b0626007402e4021802213843728015010607ec00e805d096208cc034401d8006011c0258011003a00c42a98011008e00cc6fb811702aa005c0104031800610d402580470159008688e911f1ff6446c9bb9078803b004c2a383d4803700347cf4013800600446e580110e563b7a008c0030026012c17d920d055e000c17d8013009600748ff801b0042483401d8031074e01b48f38011024e08dc19990a30ad2101a01dc00305f6004c025806506a500c6001801305f60044025801d23fe006c010806d23ce0a646cd803100ca3e6c09482a28063000c009804b0036008403682fb23ce00446cd883f110600748ff920d09b20daca07401d8006004c17d804b241a016c001801305f6012c908800300260bec008804b0036008403691e7053248340188053003a0e9c1e68d9b04ca45c441f80d503321f64032808500763e6a018c0030026012c038401d8006004c17d8011009610c4909801b004201b48f3829900a6049c19983e31046207c44d92a7119a24b400e920f0a0e017426d93ba803b4e3c26d843500b9006e1848003003612dc009804b00da004490691e7242203348ff803d214600740188041074e0ebc11b805280b70254851401b8006004c025801b00ba016c0b091fe80b7000c00d8013009601740328f9b0006004c02592110d9e004422f806d23ce0bdc90784d519fe484a00dc0030026012c023801a8043000c009804b2062003c81140138042004c22e80270361004e02d80130e5601bc825816724b6498426d8079053a00b48f9805524be1a74081924f119e13e425782d915521c341dd402180261cac037918124c2059c009872b00de496c2ec869d005a47cc0818fb300aa497c02d904b00f203546bb90bb0042493a037c05b005a4a7c0378009206101be009807902ce00b4004805d22e2484434e83e701aa428a009c003005a483406280130006464c016920d00aa4a3492e805b20be059c943807909864a44947829d09b60ea41684013800600b49068055251a1a74081805b20be059c943928f09b6338c261806f00264a443919275095e13e438684671aad016e001805b001a32ea02dc01f00721a7402d81030e5609fa02dc00302ce00b402e920d2422016c851803d00fe47fa02dc02d003a45c403b805b23fd01de001802d02ce017490685d90102483c9088d7700ee3e6a040c00302ce00b4040838700ba48348ff9211007a428c07182ae8103000c00f802d0102126c9064081803e0e1c3958053058a052c0ca808080f300b403691e7000601b4920872b001248a2008c00300210196032804709a20196001806500ba012c34e800300ca090402e406580ca000c1ce804a80cb01e403291fe80ff0224157407980f2428c00b815480f3000c03c9171241a151c1574079800648342b48077235200348189397242101de001920d011e0aba038c72b0a3a4832036c015001e01b400a802d0472470a036c00306220052035c019026501a600a91ea80ab000c025824f09ee13241158d3d05ee15041b783770df20d6c519867300a90186011844706b206dc0ac405f8006012c0ab817702f208b201bc333074e049a018c003241a017400e91712422176436e4029800604dc02540218d3e099c00a858d00bd002e1a5815880130324001c3090006002c00480d8801712dc03840098142000e184800b001200a40018020801700240188029000601ac8fd808b00c240b2004c06b006200a467c800b006200a419d8029006200dc004808b0066045c7fd4037805237dc0184009801600c4014803700d60234014806b00ba00dc0188009010e01a41d681be80d300c402c82e0806f00a4035805d001200c40058037010e01dc006807f00da481c034902e80ef003403b406b801203bc0184069953a0c4a004c00b00d600a4004802d00624aa4031834f071a01b403b93f30a060e9c034920703c240ba034c031005e01a40458fa280ef01648f691e5011640aa036c031244a4824045903a8013002434c841680d700b401480090062000c0358263066901ae014806b017a0022035c031000600b48fd801f004e40b404591f0805300c44438029001213ac0ad8162806300240188887000644cc12282d480ab50b432f40358c8a146a018c06b0612002c01880cb08fe006a018c309222a0294004c00b00121184001803100aa01ec01a9261249e498c92f8097238633fc0c140558062000c004803524c2493c825926324be0a74270938f11c606a423f925a806b221c00180310612002405b920f242648443868035206204a414e86e111c606a406c403580a60c2404e4031801201640019229006241040068035110e479a01ac059024500c60048059246a490c922809300f6138401891e7005a46dc05982f88063002402c8003110e48a2004c00b00aa00d4004803108c201b401481570006495c92a9049053a11fc928941904f101b6443805580620c24005833a806b00c4005803501e2482201ac88700064962004c00b00b200240cf803100b200b48f28059110e000c9134009806200240fd8078801300d4004403180b200c402a8077006a47aa02ac00300aa00c402c830900ee47e40368063033d01b6184803100ee) (ReplayFast.packedGroup 5 0x6611682e5057d005e088801f002e019c108822d02ee0fcc05380b90261005e10b801f022208546718067000a089c024801725a20c8c06f82c307e602bc2c980aa802f085c00f8111042a019c00b83f3014e02ec098401782ae1a3c00282c300be01f417380df006a04fa006c24b1ac5002e006805900461a742b9835f26fe0934005400d801a085c0308e2f295200aa004c00f002a002400880030d3a044a004c0150012005c395812c802f003c00a839d00121cac7d84015802a003c001802d2406010c016808f01a50056007801502ce03ca00ac00f002a005c3958050802b005c94f802d00720d3c0318127074e00642b4801500d500660038345257e11b42ec887f22ea403c95390ce802f005c001802d009a000c016805d003221fc008802f1f3e000c008802d00ba3654006921b206a098c29c933a8033000c003802d254e20ec25f84bd0b9e14040089437243e1b243d281cd0e120e9c058401781ca000c6ea8010801f000c02585b2800f0164008802f0032001c01c800f11ae0082007c003001e005c010872b073a00b4003801a8033000c007801783920db2003c019002e001c016801d00421cac02a91e2803b000c0038073002d001e00b86a1001e053c00380c08033005c35080070042003c011872b029e46cc1fa8763046e0d4419340178006003c00c8023002e15141b640198612000c007836d0032007c00e802100121cac0be401d8006003c1b68021003a01a484e8f95205615a427988850e56478c94f91ed22da138406d40218006003c8dd802d23d21a7408180030b4d0076001801d0b4e000c007801d237648e434f802d020647a200ec01d001e46d401691e50e560024913401d8d3600840138015003a00a401c88d6803b0074010c00308ba003c1108134803b009c016872b003700e48f14015805e0042007c00303f6012c0078013802633e400840138026005405640138022000c6e580e90026009421a805d019a37dc019811f20f2439c06a8ffa802b008400a801b20560054887800d01a1006e0fd829b0036004c01b801d00ba010411d889b0061007622f81fb003a103c26a403780260a6c6c685470666017406184d728ca1204008401b8026000c01090350036017408b85a88037000c01090350536135c018888300223c9400d4031904620fc101803704f9008603d8021002a532427081fb002a15d401887d5254e23349fe8cb704f6366c2ea86e105821c2c01d94651652246c3e5814480770e9c199831f024e0cf403a403183f600542ba803111ca1f1447187d909c207ec43f846d0ac600542ba881f04060ccc23481ff27fa366c2288cb7008a))) (q (ReplayFast.packedGroup 3 0x3e43cc81670eae05bc2b1800b0022001c02b400b8eae0044235887d10fe232c95386b1005e002a003c007021e4e44017883f11b61204358800a800f001c0018231058e09da005c0071e8a24b47ee400180020d6c6718a94800300641ce8005083e005c34e8213044e0864000801b0586002c1df8003051a1e643b2816f281a0ff200dc1df199219bc0c34019802e00141ce869d0426086411380010a95005e005801707d60fe4001869d0eb60ca43a2401780b2001467182ba800b085c00294a9098d001600f81570d1e085c0338005001a002c0888215002e0064113835b0586017c03e82e701be033c378804f1869) (q (ReplayFast.packedGroup 1 0x22402840078006003c01680010372001600880030052012c0448d9d0e56345a000c009001e00540068005000205a433f822d058208ac117929d073a) (ReplayFast.packedGroup 0 0xc2400180130001000e0028003009500160fd8001800e003c00080050e56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40971 : (runProg 6 (evenMask 217) (s40971,get4 s40971 0) p40971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h71 h75 h99 h115 h118 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s40971 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z6922 u75 75),(R u65 Z20 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4262,Z7589,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1573 32),Z5068,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R Z6065 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z263,Z3637,(R (R Z7179 u75 75) u99 99),Z263⟩,⟨Z1070,Z4468,(R Z7749 u118 118),Z1070⟩,⟨(R u3 Z1772 3),Z5241,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2483 112),Z6328,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z472,Z3858,(R Z7310 u75 75),Z472⟩,⟨(R u32 Z1219 32),Z4718,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨Z2833,Z6548,Z2833,Z2833⟩⟩,⟨⟨Z652,Z4070,(R Z7435 u99 99),Z652⟩,⟨(R u32 Z1419 32),Z4863,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z5816,Z2171,Z2171⟩,⟨(R u125 Z3151 125),Z6787,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z6949,(R u65 Z68 65)⟩,⟨(R u3 Z944 3),Z4302,(R Z7618 u118 118),(R u3 Z944 3)⟩,⟨(R u96 Z1605 96),Z5128,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6193,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z291,Z3677,Z7217,Z291⟩,⟨Z1115,Z4538,Z1115,Z1115⟩,⟨Z1858,Z5267,Z1858,Z1858⟩,⟨Z2628,Z6370,Z2628,Z2628⟩⟩,⟨⟨Z501,Z3880,(R Z7332 u75 75),Z501⟩,⟨(R u57 Z1267 57),Z4751,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2035 48),Z5581,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2887 u118 118),(R Z6610 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z692,Z4126,(R Z7479 u118 118),Z692⟩,⟨(R u96 Z1457 96),Z4920,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),Z5895,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R (R Z3234 u59 59) u61 61),Z6812,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨Z158,Z3525,(R Z6973 u99 99),Z158⟩,⟨Z1010,Z4350,(R Z7653 u99 99),Z1010⟩,⟨(R u96 Z1645 96),Z5183,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2427,(R Z6246 u75 75),Z2427,Z2427⟩⟩,⟨⟨(R u71 Z341 71),Z3741,(R Z7243 u118 118),(R u71 Z341 71)⟩,⟨Z1148,Z4590,Z1148,Z1148⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5309,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2676 u115 115),Z6420,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u3 Z529 3),Z3992,(R Z7354 u75 75),(R u3 Z529 3)⟩,⟨Z1335,Z4767,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z5733,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6722 u99 99),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z719,Z4172,Z7512,Z719⟩,⟨Z1504,Z4942,Z1504,Z1504⟩,⟨(R u112 Z2275 112),Z5982,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3320,Z6840,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3583,(R Z7003 u99 99),(R Z190 u67 67)⟩,⟨Z1030,Z4414,(R (R Z7700 u99 99) u118 118),Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5215,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u71 Z385 71),Z3813,(R Z7273 u118 118),(R u71 Z385 71)⟩,⟨Z1189,Z4656,Z1189,Z1189⟩,⟨Z1943,Z5408,Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),Z6480,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z616 u75 75),Z4026,(R (R Z7383 u75 75) u118 118),(R Z616 u75 75)⟩,⟨Z1354,Z4786,Z1354,Z1354⟩,⟨(R Z2135 u121 121),Z5765,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R Z3078 u58 58),(R Z6764 u75 75),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z777,Z4218,Z7553,Z777⟩,⟨(R u32 Z1532 32),Z5028,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2320 u61 61),Z6035,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3394,(R Z6874 u118 118),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R (R Z6927 u75 75) u118 118),(R u65 Z28 65)⟩,⟨Z922,Z4274,Z7593,Z922⟩,⟨(R u32 Z1577 32),Z5072,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6074,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3644,(R (R Z7183 u75 75) u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨Z1083,Z4484,(R Z7770 u99 99),Z1083⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6349,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3862,(R Z7314 u75 75),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1235 96),Z4730,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1999 u7 7),Z5480,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R Z2839 u115 115),(R Z6569 u99 99),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z660,Z4082,Z7445,Z660⟩,⟨(R u32 Z1430 32),Z4875,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2179 122),Z5834,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z6795,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z87,Z3500,(R Z6954 u118 118),Z87⟩,⟨(R (R Z985 u67 67) u115 115),Z4314,(R Z7634 u99 99),(R (R Z985 u67 67) u115 115)⟩,⟨(R u32 Z1628 32),Z5141,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2399,Z6212,Z2399,Z2399⟩⟩,⟨⟨Z295,Z3686,Z7221,Z295⟩,⟨Z1124,Z4556,Z1124,Z1124⟩,⟨Z1864,Z5278,Z1864,Z1864⟩,⟨Z2648,(R Z6381 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z506,Z3884,(R Z7336 u75 75),Z506⟩,⟨Z1292,Z4755,Z1292,Z1292⟩,⟨(R u48 Z2044 48),Z5603,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),Z6632,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z697,Z4142,(R Z7492 u99 99),Z697⟩,⟨Z1471,Z4924,Z1471,Z1471⟩,⟨(R u48 Z2247 48),Z5955,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 (R u123 Z3250 123) 125),(R Z6820 u99 99),(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩⟩,⟨⟨⟨Z178,Z3536,Z6982,Z178⟩,⟨Z1016,Z4366,(R Z7662 u118 118),Z1016⟩,⟨(R u96 Z1649 96),Z5189,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R Z6257 u75 75) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z3758,Z7250,(R u71 (R Z348 u67 67) 71)⟩,⟨Z1170,Z4604,Z1170,Z1170⟩,⟨Z1918,Z5353,Z1918,Z1918⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6430 u118 118),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z565,Z4000,(R Z7358 u75 75),Z565⟩,⟨Z1339,Z4771,Z1339,Z1339⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R u123 Z3032 123),(R Z6748 u75 75),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z724,Z4186,(R Z7522 u99 99),Z724⟩,⟨Z1509,Z4961,Z1509,Z1509⟩,⟨(R u112 Z2285 112),(R Z5995 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R Z6848 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3596,(R Z7011 u118 118),(R u65 Z225 65)⟩,⟨Z1036,Z4430,Z7712,Z1036⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5220,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6298,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z392,Z3820,(R Z7295 u75 75),Z392⟩,⟨(R u71 Z1193 71),Z4670,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1954,Z5417,Z1954,Z1954⟩,⟨Z2796,(R Z6499 u99 99),Z2796,Z2796⟩⟩,⟨⟨Z622,Z4034,(R Z7402 u99 99),Z622⟩,⟨(R Z1383 u59 59),Z4804,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2145,Z5784,Z2145,Z2145⟩,⟨(R u123 Z3086 123),(R Z6768 u75 75),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4226,Z7571,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1546 96),Z5056,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u125 Z2331 125),Z6041,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3412,Z6905,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3462,Z6934,(R u65 Z32 65)⟩,⟨Z930,Z4282,(R (R Z7600 u99 99) u118 118),Z930⟩,⟨(R u32 Z1581 32),Z5093,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R Z6082 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z283,Z3660,Z7202,Z283⟩,⟨Z1093,Z4510,(R Z7778 u99 99),Z1093⟩,⟨Z1822,Z5259,Z1822,Z1822⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3868,(R Z7321 u75 75),Z488⟩,⟨(R u96 Z1242 96),Z4735,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u71 Z2007 71),Z5505,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,(R Z6577 u99 99),Z2853,Z2853⟩⟩,⟨⟨Z668,Z4098,(R Z7453 u99 99),Z668⟩,⟨(R u96 Z1440 96),Z4906,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R (R Z3181 u58 58) u61 61),Z6800,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3512,(R Z6962 u99 99),(R u3 (R u1 Z102 1) 3)⟩,⟨Z990,Z4330,(R Z7638 u118 118),Z990⟩,⟨(R u32 Z1632 32),Z5146,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),Z6218,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z299,Z3703,(R Z7229 u99 99),Z299⟩,⟨Z1133,Z4566,Z1133,Z1133⟩,⟨(R Z1868 u99 99),Z5288,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6402,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z510,Z3976,(R Z7343 u75 75),Z510⟩,⟨(R Z1306 u121 121),Z4759,(R Z1306 u121 121),(R Z1306 u121 121)⟩,⟨(R u48 Z2050 48),Z5649,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2985 122),Z6660,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z705,Z4152,Z7497,Z705⟩,⟨(R Z1488 u61 61),Z4928,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u48 Z2254 48),(R Z5965 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6829,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3553,Z6986,Z182⟩,⟨Z1021,Z4382,Z7689,Z1021⟩,⟨(R u96 Z1653 96),Z5198,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z6262 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z353,Z3762,(R Z7257 u99 99),Z353⟩,⟨(R u71 Z1177 71),Z4618,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1923,Z5374,Z1923,Z1923⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z6460 u99 99),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z590,Z4010,(R (R (R Z7365 u75 75) u99 99) u118 118),Z590⟩,⟨(R u122 Z1343 122),Z4776,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z6752,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z745 u7 7),Z4198,(R Z7526 u118 118),(R Z745 u7 7)⟩,⟨Z1513,Z4993,Z1513,Z1513⟩,⟨Z2300,Z6002,Z2300,Z2300⟩,⟨Z3341,(R Z6852 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3616,(R Z7022 u118 118),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1040,Z4438,(R Z7723 u118 118),Z1040⟩,⟨Z1750,Z5226,Z1750,Z1750⟩,⟨(R u112 Z2475 112),Z6310,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R Z7299 u75 75),(R u65 Z440 65)⟩,⟨(R u32 Z1203 32),Z4682,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z5455,Z1963,Z1963⟩,⟨(R (R Z2809 u51 51) u53 53),Z6519,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4052,(R Z7414 u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨Z1397,Z4827,Z1397,Z1397⟩,⟨(R Z2159 u58 58),Z5788,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u125 Z3134 125),(R Z6772 u75 75),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4236,Z7578,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1556 96),Z5060,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3432,Z6909,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3467,Z6939,(R u65 Z64 65)⟩,⟨Z934,Z4290,(R Z7607 u118 118),Z934⟩,⟨(R u96 Z1601 96),Z5110,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6177,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z287,Z3666,Z7209,Z287⟩,⟨Z1101,Z4522,(R Z7798 u118 118),Z1101⟩,⟨Z1843,Z5263,Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R Z6365 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3876,(R Z7325 u75 75),Z495⟩,⟨Z1254,Z4740,Z1254,Z1254⟩,⟨(R u71 Z2023 71),Z5538,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2865,(R Z6588 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z676,Z4114,(R Z7457 u99 99),Z676⟩,⟨(R u96 Z1450 96),Z4911,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R u125 (R u122 Z3191 122) 125),Z6808,(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3519,(R Z6966 u118 118),(R u3 Z146 3)⟩,⟨Z999,Z4338,Z7645,Z999⟩,⟨(R u32 Z1639 32),Z5160,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2408 48),(R Z6238 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u71 Z334 71),Z3716,Z7238,(R u71 Z334 71)⟩,⟨(R Z1144 u118 118),Z4578,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1873,Z5304,Z1873,Z1873⟩,⟨Z2672,(R Z6414 u99 99),Z2672,Z2672⟩⟩,⟨⟨Z519,Z3984,(R Z7347 u75 75),Z519⟩,⟨(R Z1329 u58 58),Z4763,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u112 Z2065 112),Z5713,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2991 122),Z6717,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z715,Z4162,Z7504,Z715⟩,⟨Z1498,Z4932,Z1498,Z1498⟩,⟨(R u48 Z2261 48),Z5974,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6833,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3564,Z6993,Z186⟩,⟨Z1025,Z4394,Z7693,Z1025⟩,⟨(R u96 Z1657 96),Z5211,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),(R Z6270 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z379,Z3795,(R Z7261 u99 99),Z379⟩,⟨Z1185,Z4638,Z1185,Z1185⟩,⟨Z1931,Z5381,Z1931,Z1931⟩,⟨Z2750,Z6472,Z2750,Z2750⟩⟩,⟨⟨Z607,Z4018,(R (R Z7372 u75 75) u118 118),Z607⟩,⟨Z1350,Z4780,Z1350,Z1350⟩,⟨(R Z2130 u121 121),Z5758,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3073 u58 58) u59 59),Z6757,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨(R u71 Z764 71),Z4210,(R (R Z7534 u99 99) u118 118),(R u71 Z764 71)⟩,⟨(R u32 Z1522 32),Z5014,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,(R Z6010 u118 118),Z2313,Z2313⟩,⟨Z3378,(R Z6864 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3620,(R Z7175 u75 75),(R u65 Z239 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4450,(R (R Z7736 u99 99) u118 118),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1761,Z5231,Z1761,Z1761⟩,⟨(R u112 Z2479 112),Z6318,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R Z7303 u75 75),(R u65 Z452 65)⟩,⟨(R u32 Z1212 32),Z4702,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1973 u118 118),Z5468,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2817,(R Z6536 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z647,Z4062,(R Z7425 u99 99),Z647⟩,⟨(R Z1407 u75 75),Z4854,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2167,Z5810,Z2167,Z2167⟩,⟨(R u125 Z3141 125),Z6780,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4246,Z7582,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1560 96),Z5064,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u125 Z2340 125),Z6058,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3437,(R Z6918 u75 75),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z6923 u75 75) u99 99),(R u65 Z21 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4264,Z7590,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1574 32),Z5069,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z6066 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z267,Z3639,(R Z7180 u75 75),Z267⟩,⟨Z1072,Z4474,Z7750,Z1072⟩,⟨(R u3 Z1774 3),Z5242,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2484 112),(R Z6329 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z475,Z3859,(R (R Z7311 u75 75) u99 99),Z475⟩,⟨(R u32 Z1221 32),Z4720,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,Z5473,Z1989,Z1989⟩,⟨(R Z2834 u115 115),(R Z6549 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z653,Z4074,Z7438,Z653⟩,⟨(R u32 Z1424 32),Z4865,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u122 Z2172 122),Z5828,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z6788 u118 118),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z6950 u99 99),(R u65 Z69 65)⟩,⟨(R u3 Z953 3),Z4306,Z7619,(R u3 Z953 3)⟩,⟨(R u96 Z1606 96),Z5133,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z6198 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z292,Z3680,(R Z7218 u99 99),Z292⟩,⟨Z1119,Z4540,Z1119,Z1119⟩,⟨Z1859,Z5270,Z1859,Z1859⟩,⟨Z2645,Z6372,Z2645,Z2645⟩⟩,⟨⟨Z502,Z3881,(R Z7333 u75 75),Z502⟩,⟨(R (R Z1275 u9 9) u17 17),Z4752,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z5583,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2888 u118 118),(R Z6612 u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z693,Z4130,Z7489,Z693⟩,⟨(R u96 Z1458 96),Z4921,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2237 u75 75) u99 99),Z5930,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R Z3236 u59 59),(R Z6813 u118 118),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z159,Z3528,Z6974,Z159⟩,⟨Z1012,Z4354,(R Z7654 u99 99),Z1012⟩,⟨(R u96 Z1646 96),Z5184,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z6250 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u71 Z342 71),Z3750,Z7244,(R u71 Z342 71)⟩,⟨Z1159,Z4594,Z1159,Z1159⟩,⟨Z1899,Z5312,Z1899,Z1899⟩,⟨(R Z2677 u115 115),Z6422,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R u3 Z530 3),Z3994,(R Z7355 u75 75),(R u3 Z530 3)⟩,⟨Z1336,Z4768,Z1336,Z1336⟩,⟨(R u112 Z2074 112),Z5734,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6724,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z720,Z4174,(R Z7513 u99 99),Z720⟩,⟨(R u125 Z1505 125),Z4945,(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨(R u112 Z2279 112),Z5990,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,Z6841,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3589,(R (R Z7004 u99 99) u118 118),(R Z191 u67 67)⟩,⟨Z1031,Z4418,(R Z7701 u99 99),Z1031⟩,⟨Z1712,Z5216,Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R Z6278 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u71 Z386 71),Z3816,Z7274,(R u71 Z386 71)⟩,⟨(R u71 Z1190 71),Z4658,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1945,Z5409,Z1945,Z1945⟩,⟨(R (R Z2759 u50 50) u53 53),Z6493,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z617,Z4028,(R (R Z7388 u75 75) u118 118),Z617⟩,⟨Z1360,Z4800,Z1360,Z1360⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6765 u75 75),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4220,Z7567,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1533 32),Z5047,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6036,Z2326,Z2326⟩,⟨Z3395,(R Z6901 u75 75),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R Z6928 u75 75),(R u65 Z29 65)⟩,⟨Z923,Z4276,(R Z7597 u99 99),Z923⟩,⟨(R u32 Z1578 32),Z5078,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6076,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3654,(R Z7184 u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1089,Z4490,(R (R Z7771 u99 99) u118 118),Z1089⟩,⟨Z1819,Z5249,Z1819,Z1819⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3863,(R (R Z7315 u75 75) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1236 96),Z4732,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2001 u7 7),Z5484,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2840,(R Z6572 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z665,Z4086,Z7446,Z665⟩,⟨(R u32 Z1431 32),Z4900,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2181 122),Z5836,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z6796,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3505,Z6959,(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z986 u67 67) u115 115),Z4318,Z7635,(R (R Z986 u67 67) u115 115)⟩,⟨(R u32 Z1629 32),Z5143,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z6213 u118 118),Z2401,Z2401⟩⟩,⟨⟨Z296,Z3688,Z7223,Z296⟩,⟨Z1126,Z4558,Z1126,Z1126⟩,⟨(R Z1865 u99 99),Z5281,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6382 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z507,Z3885,(R Z7337 u75 75),Z507⟩,⟨(R Z1302 u121 121),Z4756,(R Z1302 u121 121),(R Z1302 u121 121)⟩,⟨(R u48 Z2045 48),Z5604,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z6633 u118 118),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z702,Z4146,Z7493,Z702⟩,⟨Z1474,Z4925,Z1474,Z1474⟩,⟨(R u48 Z2248 48),Z5956,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3252 125),Z6822,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨Z179,Z3540,(R Z6983 u99 99),Z179⟩,⟨Z1017,Z4368,Z7667,Z1017⟩,⟨(R u96 Z1650 96),Z5192,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R Z6258 u75 75) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z3759,Z7251,(R u71 (R Z349 u67 67) 71)⟩,⟨(R Z1172 u7 7),Z4606,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1919,Z5368,Z1919,Z1919⟩,⟨(R u113 Z2719 113),(R Z6432 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4002,(R (R Z7362 u75 75) u99 99),Z567⟩,⟨(R u122 Z1340 122),Z4773,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2084,Z5745,Z2084,Z2084⟩,⟨(R u123 Z3035 123),Z6749,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z736,Z4190,Z7523,Z736⟩,⟨(R u125 Z1510 125),Z4969,(R u125 Z1510 125),(R u125 Z1510 125)⟩,⟨(R u112 Z2286 112),(R Z5996 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R Z6849 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3613,Z7016,(R u65 Z226 65)⟩,⟨Z1037,Z4432,(R Z7713 u118 118),Z1037⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5221,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6302,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z398,Z3823,(R Z7296 u75 75),Z398⟩,⟨(R u71 Z1194 71),Z4674,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1955,Z5422,Z1955,Z1955⟩,⟨Z2797,Z6512,Z2797,Z2797⟩⟩,⟨⟨Z628,Z4038,(R Z7406 u118 118),Z628⟩,⟨Z1388,Z4806,Z1388,Z1388⟩,⟨Z2151,Z5785,Z2151,Z2151⟩,⟨(R u122 Z3092 122),(R Z6769 u75 75),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4228,Z7572,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1547 96),Z5057,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z6042,Z2332,Z2332⟩,⟨Z3417,Z6906,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3463,Z6935,(R (R u65 Z34 65) u67 67)⟩,⟨Z931,Z4284,(R Z7601 u99 99),Z931⟩,⟨(R u32 Z1582 32),Z5097,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6084 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z284,Z3661,Z7203,Z284⟩,⟨Z1094,Z4514,(R (R Z7782 u99 99) u118 118),Z1094⟩,⟨Z1828,Z5260,Z1828,Z1828⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6357,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩⟩,⟨⟨Z489,Z3873,(R Z7322 u75 75),Z489⟩,⟨(R u96 Z1244 96),Z4736,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u71 Z2013 71),Z5507,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2861,(R Z6580 u99 99),Z2861,Z2861⟩⟩,⟨⟨Z669,Z4102,(R Z7454 u99 99),Z669⟩,⟨(R u96 Z1444 96),Z4907,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨(R Z3182 u61 61),Z6802,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3514,Z6963,(R u3 (R u1 Z103 1) 3)⟩,⟨Z991,Z4332,Z7639,Z991⟩,⟨(R u32 Z1634 32),Z5147,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2405 48),Z6220,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u71 Z328 71),Z3708,Z7230,(R u71 Z328 71)⟩,⟨Z1138,Z4568,Z1138,Z1138⟩,⟨(R Z1869 u99 99),Z5293,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2667,Z6404,Z2667,Z2667⟩⟩,⟨⟨Z511,Z3978,(R (R Z7344 u75 75) u99 99),Z511⟩,⟨Z1307,Z4760,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2988 122),(R Z6676 u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z706,Z4154,Z7501,Z706⟩,⟨(R Z1489 u61 61),Z4929,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2255 48),(R Z5966 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6830 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3559,(R Z6987 u118 118),Z183⟩,⟨Z1022,Z4384,Z7690,Z1022⟩,⟨(R u96 Z1654 96),Z5200,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z6264 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z374 u7 7),Z3763,(R Z7258 u99 99),(R Z374 u7 7)⟩,⟨Z1178,Z4620,Z1178,Z1178⟩,⟨Z1924,Z5377,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6462,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z591,Z4012,(R (R Z7366 u75 75) u99 99),Z591⟩,⟨Z1347,Z4777,Z1347,Z1347⟩,⟨(R (R Z2105 u9 9) u33 33),Z5749,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z6753,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z747,Z4202,(R Z7531 u99 99),Z747⟩,⟨Z1519,Z5002,Z1519,Z1519⟩,⟨Z2304,Z6005,Z2304,Z2304⟩,⟨Z3372,Z6856,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3617,(R Z7027 u118 118),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z4442,(R Z7733 u99 99),Z1041⟩,⟨Z1751,Z5227,Z1751,Z1751⟩,⟨(R u112 Z2476 112),(R Z6313 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z441 65),Z3827,(R Z7300 u75 75),(R u65 Z441 65)⟩,⟨(R u32 Z1206 32),Z4686,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1968,Z5459,Z1968,Z1968⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6533 u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4054,Z7415,(R (R Z643 u5 5) u9 9)⟩,⟨(R u123 Z1399 123),Z4828,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R Z2162 u58 58),Z5792,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 Z3135 125),(R Z6773 u75 75),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4238,(R Z7579 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1557 96),Z5061,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 Z2337 125),Z6050,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3433,Z6910,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3488,(R Z6941 u118 118),(R u65 Z65 65)⟩,⟨Z936,Z4294,Z7612,Z936⟩,⟨(R u96 Z1602 96),Z5116,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6182,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z288,Z3668,(R Z7210 u118 118),Z288⟩,⟨Z1102,Z4530,Z7819,Z1102⟩,⟨Z1844,Z5264,Z1844,Z1844⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6366 u99 99),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z497,Z3877,(R Z7326 u75 75),Z497⟩,⟨Z1255,Z4741,Z1255,Z1255⟩,⟨(R Z2024 u99 99),Z5558,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2866,Z6606,Z2866,Z2866⟩⟩,⟨⟨Z677,Z4118,(R Z7463 u118 118),Z677⟩,⟨(R u96 Z1451 96),Z4912,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2210 u59 59),Z5872,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3211,(R Z6809 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3521,Z6967,(R u3 Z147 3)⟩,⟨Z1002,Z4342,(R Z7647 u118 118),Z1002⟩,⟨(R u32 Z1642 32),Z5161,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z6241 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u71 Z335 71),Z3733,(R Z7239 u99 99),(R u71 Z335 71)⟩,⟨(R Z1145 u118 118),Z4582,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5305,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2673,(R Z6415 u99 99),Z2673,Z2673⟩⟩,⟨⟨(R u3 Z520 3),Z3986,(R (R Z7348 u75 75) u118 118),(R u3 Z520 3)⟩,⟨(R Z1330 u58 58),Z4764,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2067 112),Z5721,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2992 122),Z6718,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z716,Z4166,Z7505,Z716⟩,⟨(R u125 Z1499 125),Z4933,(R u125 Z1499 125),(R u125 Z1499 125)⟩,⟨(R u112 Z2269 112),Z5977,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6834 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z6994,Z187⟩,⟨Z1027,Z4398,(R Z7697 u99 99),Z1027⟩,⟨(R u96 Z1658 96),Z5212,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2460 48),(R Z6272 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u71 Z380 71),Z3799,Z7265,(R u71 Z380 71)⟩,⟨(R u71 Z1186 71),Z4642,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1934,Z5389,Z1934,Z1934⟩,⟨Z2754,(R Z6474 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R Z612 u75 75),Z4020,(R Z7377 u75 75),(R Z612 u75 75)⟩,⟨(R u122 Z1351 122),Z4782,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2131,Z5759,Z2131,Z2131⟩,⟨(R (R Z3074 u58 58) u59 59),Z6758,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨(R u71 Z765 71),Z4212,(R Z7535 u99 99),(R u71 Z765 71)⟩,⟨(R u32 Z1523 32),Z5015,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2316 u61 61),(R Z6012 u118 118),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,Z6865,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3632,(R Z7176 u75 75),Z247⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4454,(R Z7737 u99 99),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1762,Z5236,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z6322,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z455 u75 75),Z3831,(R Z7307 u75 75),(R Z455 u75 75)⟩,⟨(R u32 Z1215 32),Z4706,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1974 u118 118),Z5469,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2821,Z6537,Z2821,Z2821⟩⟩,⟨⟨Z648,Z4064,(R Z7429 u118 118),Z648⟩,⟨Z1413,Z4855,Z1413,Z1413⟩,⟨(R u122 Z2168 122),Z5811,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u125 Z3145 125),Z6782,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z883,Z4250,(R Z7583 u118 118),Z883⟩,⟨(R u96 Z1561 96),Z5065,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 Z2341 125),Z6061,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3439,(R Z6919 u75 75),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z6924 u75 75),(R u65 Z22 65)⟩,⟨Z920,Z4266,Z7591,Z920⟩,⟨(R u32 Z1575 32),Z5070,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6070,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3641,(R Z7181 u75 75),(R (R Z268 u2 2) u5 5)⟩,⟨Z1076,Z4478,(R Z7759 u118 118),Z1076⟩,⟨(R u3 Z1783 3),Z5243,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2485 112),(R Z6330 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z478,Z3860,(R Z7312 u75 75),Z478⟩,⟨(R u96 Z1229 96),Z4722,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1994,Z5476,Z1994,Z1994⟩,⟨(R Z2835 u115 115),(R Z6552 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z656,Z4078,(R Z7439 u118 118),Z656⟩,⟨(R u32 Z1425 32),Z4866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2176 122),Z5832,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z6793,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z6951,(R u65 Z70 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4310,(R Z7623 u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5138,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6201,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z293,Z3682,Z7219,Z293⟩,⟨Z1121,Z4546,Z1121,Z1121⟩,⟨Z1860,Z5272,Z1860,Z1860⟩,⟨Z2646,Z6373,Z2646,Z2646⟩⟩,⟨⟨Z503,Z3882,(R (R Z7334 u75 75) u99 99),Z503⟩,⟨Z1281,Z4753,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z5585,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u118 118),Z6616,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z694,Z4134,Z7490,Z694⟩,⟨Z1463,Z4922,Z1463,Z1463⟩,⟨Z2242,(R Z5934 u118 118),Z2242,Z2242⟩,⟨(R u125 (R u123 Z3248 123) 125),Z6814,(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩⟩,⟨⟨⟨Z160,Z3531,Z6975,Z160⟩,⟨Z1014,Z4358,(R (R Z7655 u99 99) u118 118),Z1014⟩,⟨(R u96 Z1647 96),Z5185,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6253 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u71 Z346 71),Z3755,(R Z7248 u99 99),(R u71 Z346 71)⟩,⟨Z1161,Z4598,Z1161,Z1161⟩,⟨Z1906,Z5326,Z1906,Z1906⟩,⟨(R Z2678 u115 115),Z6425,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z531,Z3996,(R Z7356 u75 75),Z531⟩,⟨(R u122 Z1337 122),Z4769,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R u112 Z2076 112),Z5739,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6725,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z721,Z4178,Z7516,Z721⟩,⟨(R u125 Z1507 125),Z4955,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u112 Z2280 112),Z5992,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,Z6842,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3591,(R Z7005 u99 99),(R Z192 u67 67)⟩,⟨Z1034,Z4422,Z7705,Z1034⟩,⟨Z1723,Z5217,Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z6293,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u71 Z389 71),Z3817,(R Z7293 u75 75),(R u71 Z389 71)⟩,⟨(R u71 Z1191 71),Z4662,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨Z1950,Z5414,Z1950,Z1950⟩,⟨Z2787,(R Z6497 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z618,Z4030,Z7399,Z618⟩,⟨Z1371,Z4802,Z1371,Z1371⟩,⟨Z2138,Z5779,Z2138,Z2138⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z6766 u75 75),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4222,Z7568,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1534 32),Z5053,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u125 Z2327 125),(R Z6037 u75 75),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3397,Z6903,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,Z6932,(R u65 Z30 65)⟩,⟨Z926,Z4278,(R Z7598 u99 99),Z926⟩,⟨(R u32 Z1579 32),Z5083,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z6080,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z281,Z3656,(R Z7193 u99 99),Z281⟩,⟨Z1090,Z4494,(R Z7776 u99 99),Z1090⟩,⟨Z1820,Z5253,Z1820,Z1820⟩,⟨(R u113 Z2510 113),Z6352,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3864,(R Z7316 u75 75),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1238 96),Z4733,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u7 7),Z5486,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2841,(R Z6573 u99 99),Z2841,Z2841⟩⟩,⟨⟨Z666,Z4090,(R Z7448 u118 118),Z666⟩,⟨(R u32 Z1432 32),Z4904,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2182 122),Z5849,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3158,(R Z6797 u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3509,Z6960,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z988 u67 67) u115 115),Z4322,Z7636,(R (R Z988 u67 67) u115 115)⟩,⟨(R u32 Z1630 32),Z5144,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2402 48),(R Z6214 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z297,Z3697,Z7227,Z297⟩,⟨Z1127,Z4562,Z1127,Z1127⟩,⟨(R Z1866 u99 99),Z5284,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6384 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z508,Z3886,(R (R Z7338 u75 75) u118 118),Z508⟩,⟨(R Z1304 u121 121),Z4757,(R Z1304 u121 121),(R Z1304 u121 121)⟩,⟨(R u48 Z2047 48),Z5613,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2983 122),(R Z6636 u118 118),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z703,Z4148,Z7494,Z703⟩,⟨Z1480,Z4926,Z1480,Z1480⟩,⟨(R u48 Z2249 48),Z5962,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,Z6823,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z180,Z3542,Z6984,Z180⟩,⟨Z1018,Z4370,(R Z7668 u118 118),Z1018⟩,⟨(R u96 Z1651 96),Z5194,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z6260 u75 75) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z3760,(R Z7252 u118 118),(R u71 (R Z351 u67 67) 71)⟩,⟨(R Z1173 u7 7),Z4610,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1920,Z5369,Z1920,Z1920⟩,⟨(R u113 Z2720 113),(R Z6457 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z580,Z4006,(R (R Z7363 u75 75) u99 99),Z580⟩,⟨Z1341,Z4774,Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z5746,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3044 123),Z6750,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z737,Z4194,Z7524,Z737⟩,⟨(R u125 Z1511 125),Z4981,(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u112 Z2287 112),Z5998,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,(R Z6850 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3614,(R Z7017 u118 118),(R u65 Z227 65)⟩,⟨Z1038,Z4434,Z7714,Z1038⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5222,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6306,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z405,Z3824,(R Z7297 u75 75),Z405⟩,⟨Z1196,Z4676,Z1196,Z1196⟩,⟨Z1957,Z5450,Z1957,Z1957⟩,⟨Z2807,(R Z6516 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z634,Z4042,Z7411,Z634⟩,⟨(R u123 Z1390 123),Z4808,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R Z2157 u58 58),Z5786,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3094 122),(R (R Z6770 u75 75) u99 99),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4230,(R Z7573 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1548 96),Z5058,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 Z2333 125),Z6045,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3418,Z6907,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3464,(R Z6937 u99 99),(R u65 Z62 65)⟩,⟨Z932,Z4286,Z7605,Z932⟩,⟨(R u96 Z1599 96),Z5098,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6170 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z285,Z3663,Z7204,Z285⟩,⟨Z1095,Z4516,(R (R Z7787 u99 99) u118 118),Z1095⟩,⟨Z1834,Z5261,Z1834,Z1834⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6358,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z491,Z3874,(R (R Z7323 u75 75) u99 99),Z491⟩,⟨(R u96 Z1245 96),Z4737,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u71 Z2018 71),Z5508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2862,(R (R Z6582 u99 99) u118 118),Z2862,Z2862⟩⟩,⟨⟨Z670,Z4106,(R Z7455 u99 99),Z670⟩,⟨(R u96 Z1445 96),Z4908,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z5865,Z2193,Z2193⟩,⟨(R Z3184 u58 58),Z6806,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3515,Z6964,(R u3 (R u1 Z104 1) 3)⟩,⟨Z992,Z4334,(R Z7643 u99 99),Z992⟩,⟨(R u32 Z1636 32),Z5152,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R Z6234 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u71 Z329 71),Z3710,Z7231,(R u71 Z329 71)⟩,⟨Z1142,Z4574,Z1142,Z1142⟩,⟨Z1870,Z5298,Z1870,Z1870⟩,⟨Z2670,Z6412,Z2670,Z2670⟩⟩,⟨⟨(R u3 Z517 3),Z3980,(R Z7345 u75 75),(R u3 Z517 3)⟩,⟨Z1312,Z4761,Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z5659,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2989 122),Z6714,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z707,Z4158,Z7502,Z707⟩,⟨(R Z1490 u61 61),Z4930,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2259 48),(R Z5967 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6831,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3560,Z6988,Z184⟩,⟨Z1023,Z4386,Z7691,Z1023⟩,⟨(R u96 Z1655 96),Z5202,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R Z6266 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z377 u7 7),Z3764,(R Z7259 u99 99),(R Z377 u7 7)⟩,⟨(R u71 Z1180 71),Z4622,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1929,Z5378,Z1929,Z1929⟩,⟨Z2748,Z6464,Z2748,Z2748⟩⟩,⟨⟨Z605,Z4014,(R Z7370 u75 75),Z605⟩,⟨(R u122 Z1348 122),Z4778,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2110,Z5752,Z2110,Z2110⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6754,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z748 u7 7),Z4204,(R Z7532 u99 99),(R Z748 u7 7)⟩,⟨(R u32 Z1520 32),Z5007,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z6006,Z2306,Z2306⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3618,(R Z7173 u75 75),(R u65 Z237 65)⟩,⟨Z1042,Z4444,(R Z7734 u99 99),Z1042⟩,⟨Z1759,Z5228,Z1759,Z1759⟩,⟨(R u112 Z2477 112),(R Z6314 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3828,(R Z7301 u75 75),(R u65 Z449 65)⟩,⟨(R u32 Z1209 32),Z4690,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1971 u118 118),Z5460,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2811 u53 53),(R Z6534 u99 99),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z645,Z4056,(R Z7418 u118 118),Z645⟩,⟨(R u123 Z1401 123),Z4839,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2164,Z5794,Z2164,Z2164⟩,⟨(R u125 Z3139 125),(R (R Z6774 u75 75) u118 118),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4240,Z7580,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1558 96),Z5062,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u125 Z2338 125),Z6054,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3434,(R Z6912 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3489,Z6946,(R u65 Z66 65)⟩,⟨Z941,Z4296,(R Z7613 u118 118),Z941⟩,⟨(R u96 Z1603 96),Z5122,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6184,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3670,Z7215,Z289⟩,⟨Z1105,Z4534,Z1105,Z1105⟩,⟨Z1856,Z5265,Z1856,Z1856⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6368 u99 99),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z498,Z3878,(R (R Z7327 u75 75) u118 118),Z498⟩,⟨(R u57 Z1258 57),Z4742,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2030,Z5563,Z2030,Z2030⟩,⟨Z2873,Z6608,Z2873,Z2873⟩⟩,⟨⟨Z679,Z4122,Z7468,Z679⟩,⟨(R u96 Z1452 96),Z4913,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2214 u59 59),Z5874,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R Z3232 u59 59) u61 61),Z6810,(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3522,Z6971,(R u3 Z148 3)⟩,⟨Z1004,Z4344,Z7648,Z1004⟩,⟨(R u96 Z1643 96),Z5164,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z6242 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u71 Z336 71),Z3735,Z7240,(R u71 Z336 71)⟩,⟨(R Z1146 u118 118),Z4586,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5306,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R Z6416 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u3 Z521 3),Z3988,(R Z7349 u75 75),(R u3 Z521 3)⟩,⟨(R Z1332 u58 58),Z4765,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u112 Z2070 112),Z5724,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6720,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z717,Z4168,Z7506,Z717⟩,⟨(R u125 Z1501 125),Z4935,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R u112 Z2273 112),Z5978,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6835,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3572,(R Z7001 u99 99),(R Z188 u67 67)⟩,⟨Z1028,Z4406,(R Z7698 u99 99),Z1028⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5213,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z6273 u75 75) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u71 Z382 71),Z3810,(R Z7267 u118 118),(R u71 Z382 71)⟩,⟨Z1187,Z4646,Z1187,Z1187⟩,⟨Z1937,Z5393,Z1937,Z1937⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6476 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z613 u75 75),Z4022,(R (R Z7378 u75 75) u118 118),(R Z613 u75 75)⟩,⟨(R u122 Z1352 122),Z4783,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2133 u121 121),Z5760,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z6759 u118 118),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u71 Z770 71),Z4214,(R Z7541 u118 118),(R u71 Z770 71)⟩,⟨(R u32 Z1530 32),Z5016,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2318 u61 61),Z6016,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3392,(R Z6869 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3633,(R Z7177 u75 75),Z261⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4458,(R Z7743 u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1763,Z5237,Z1763,Z1763⟩,⟨(R u112 Z2481 112),Z6324,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z459,Z3832,(R Z7308 u75 75),Z459⟩,⟨(R u32 Z1216 32),Z4710,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1975 u118 118),Z5470,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2822,Z6540,Z2822,Z2822⟩⟩,⟨⟨Z650,Z4066,Z7430,Z650⟩,⟨(R u32 Z1414 32),Z4861,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,Z5813,Z2169,Z2169⟩,⟨(R u125 Z3146 125),(R Z6784 u99 99),(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z894,Z4254,Z7584,Z894⟩,⟨Z1570,Z5066,Z1570,Z1570⟩,⟨Z2343,Z6062,Z2343,Z2343⟩,⟨Z3441,(R Z6920 u75 75),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z6925 u75 75),(R u65 Z23 65)⟩,⟨Z921,Z4270,(R Z7592 u118 118),Z921⟩,⟨(R u32 Z1576 32),Z5071,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6072,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3642,(R Z7182 u75 75),(R (R Z269 u2 2) u5 5)⟩,⟨Z1077,Z4482,(R Z7769 u99 99),Z1077⟩,⟨(R (R Z1786 u33 33) u51 51),Z5247,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6334,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3861,(R Z7313 u75 75),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1232 96),Z4726,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1998,Z5477,Z1998,Z1998⟩,⟨(R Z2836 u115 115),Z6556,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z657,Z4080,(R Z7444 u99 99),Z657⟩,⟨(R u32 Z1426 32),Z4871,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2178 122),Z5833,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z6794,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z6952,(R u65 Z71 65)⟩,⟨Z967,Z4312,Z7633,Z967⟩,⟨(R u96 Z1608 96),Z5139,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6202,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z294,Z3684,Z7220,Z294⟩,⟨Z1122,Z4554,Z1122,Z1122⟩,⟨Z1863,Z5275,Z1863,Z1863⟩,⟨Z2647,Z6380,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3883,(R Z7335 u75 75),Z504⟩,⟨Z1283,Z4754,Z1283,Z1283⟩,⟨(R u48 Z2041 48),Z5586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2891,Z6629,Z2891,Z2891⟩⟩,⟨⟨Z695,Z4138,Z7491,Z695⟩,⟨Z1466,Z4923,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z5954,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 (R u123 Z3249 123) 125),Z6818,(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩⟩,⟨⟨⟨Z161,Z3533,(R Z6977 u118 118),Z161⟩,⟨Z1015,Z4362,(R Z7656 u99 99),Z1015⟩,⟨(R u96 Z1648 96),Z5186,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6254 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z3756,Z7249,(R u71 (R Z347 u67 67) 71)⟩,⟨Z1163,Z4602,Z1163,Z1163⟩,⟨Z1911,Z5351,Z1911,Z1911⟩,⟨(R Z2679 u115 115),Z6426,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u3 Z532 3),Z3998,(R (R Z7357 u75 75) u118 118),(R u3 Z532 3)⟩,⟨Z1338,Z4770,Z1338,Z1338⟩,⟨Z2079,Z5743,Z2079,Z2079⟩,⟨(R u123 Z3031 123),(R Z6726 u118 118),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z723,Z4182,(R Z7517 u118 118),Z723⟩,⟨(R u125 Z1508 125),Z4957,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2281 112),(R Z5994 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,Z6844,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3595,Z7009,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1035,Z4426,(R Z7707 u118 118),Z1035⟩,⟨(R (R Z1733 u33 33) u50 50),Z5218,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z6294,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z391,Z3818,(R Z7294 u75 75),Z391⟩,⟨Z1192,Z4666,Z1192,Z1192⟩,⟨Z1951,Z5416,Z1951,Z1951⟩,⟨Z2795,(R Z6498 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z621,Z4032,Z7400,Z621⟩,⟨Z1374,Z4803,Z1374,Z1374⟩,⟨Z2141,Z5783,Z2141,Z2141⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z6767 u75 75),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4224,(R Z7569 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1535 32),Z5055,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u125 Z2329 125),(R Z6038 u75 75),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3399,Z6904,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,Z6933,(R u65 Z31 65)⟩,⟨Z927,Z4280,(R Z7599 u99 99),Z927⟩,⟨(R u32 Z1580 32),Z5091,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R Z6081 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z282,Z3658,(R Z7197 u118 118),Z282⟩,⟨Z1091,Z4502,(R (R Z7777 u99 99) u118 118),Z1091⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨(R u113 Z2516 113),Z6354,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3866,(R Z7320 u75 75),Z486⟩,⟨(R u96 Z1241 96),Z4734,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2006,Z5487,Z2006,Z2006⟩,⟨Z2852,(R Z6574 u99 99),Z2852,Z2852⟩⟩,⟨⟨Z667,Z4094,Z7449,Z667⟩,⟨Z1437,Z4905,Z1437,Z1437⟩,⟨Z2184,Z5852,Z2184,Z2184⟩,⟨(R (R Z3180 u58 58) u61 61),Z6798,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3510,Z6961,(R u3 (R u1 Z92 1) 3)⟩,⟨Z989,Z4326,Z7637,Z989⟩,⟨(R u32 Z1631 32),Z5145,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z6216 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z298,Z3701,Z7228,Z298⟩,⟨Z1129,Z4564,Z1129,Z1129⟩,⟨(R Z1867 u99 99),Z5287,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6388,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z509,Z3974,(R Z7339 u75 75),Z509⟩,⟨(R Z1305 u121 121),Z4758,(R Z1305 u121 121),(R Z1305 u121 121)⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2984 122),(R Z6656 u118 118),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z704,Z4150,Z7495,Z704⟩,⟨Z1483,Z4927,Z1483,Z1483⟩,⟨(R u48 Z2253 48),Z5963,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6825,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3543,Z6985,Z181⟩,⟨Z1019,Z4378,(R Z7688 u99 99),Z1019⟩,⟨(R u96 Z1652 96),Z5197,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z6261 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z3761,Z7253,(R u71 (R Z352 u67 67) 71)⟩,⟨Z1175,Z4614,Z1175,Z1175⟩,⟨Z1922,Z5373,Z1922,Z1922⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6458 u99 99),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z588,Z4008,(R (R Z7364 u75 75) u99 99),Z588⟩,⟨(R u122 Z1342 122),Z4775,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u57 Z2089 57),Z5747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z6751,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z740,Z4196,Z7525,Z740⟩,⟨(R u125 Z1512 125),Z4992,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3339,(R (R Z6851 u99 99) u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3615,Z7018,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1039,Z4436,(R Z7718 u118 118),Z1039⟩,⟨Z1749,Z5225,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z6309,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3825,(R (R Z7298 u75 75) u99 99),(R u65 Z437 65)⟩,⟨Z1201,Z4678,Z1201,Z1201⟩,⟨Z1959,Z5454,Z1959,Z1959⟩,⟨(R (R Z2808 u51 51) u53 53),Z6517,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4050,Z7413,(R (R Z639 u5 5) u9 9)⟩,⟨(R u123 Z1395 123),Z4810,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2158,Z5787,Z2158,Z2158⟩,⟨(R u125 Z3133 125),(R Z6771 u75 75),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4234,Z7574,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1549 96),Z5059,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u125 Z2335 125),Z6046,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3420,(R Z6908 u99 99),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3465,Z6938,(R u65 Z63 65)⟩,⟨Z933,Z4288,Z7606,Z933⟩,⟨(R u96 Z1600 96),Z5100,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6174,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z286,Z3665,(R Z7206 u99 99),Z286⟩,⟨Z1100,Z4518,Z7797,Z1100⟩,⟨Z1840,Z5262,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6361,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z3875,(R Z7324 u75 75),Z492⟩,⟨(R u96 Z1247 96),Z4738,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u71 Z2019 71),Z5537,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R (R Z6584 u99 99) u118 118),Z2864,Z2864⟩⟩,⟨⟨Z671,Z4110,(R (R Z7456 u99 99) u118 118),Z671⟩,⟨(R u96 Z1446 96),Z4910,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z5870,Z2200,Z2200⟩,⟨(R u125 (R u122 Z3190 122) 125),Z6807,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z6965,Z141⟩,⟨Z993,Z4336,Z7644,Z993⟩,⟨(R u32 Z1637 32),Z5154,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2407 48),(R Z6237 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u71 Z330 71),Z3715,(R Z7233 u118 118),(R u71 Z330 71)⟩,⟨(R Z1143 u118 118),Z4576,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨Z2671,(R Z6413 u99 99),Z2671,Z2671⟩⟩,⟨⟨Z518,Z3982,(R Z7346 u75 75),Z518⟩,⟨Z1315,Z4762,Z1315,Z1315⟩,⟨(R u112 Z2064 112),Z5712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z2990 122),(R Z6715 u75 75),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z714,Z4160,(R Z7503 u99 99),Z714⟩,⟨Z1497,Z4931,Z1497,Z1497⟩,⟨(R u48 Z2260 48),Z5970,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6832,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3563,(R Z6992 u99 99),Z185⟩,⟨Z1024,Z4390,(R Z7692 u118 118),Z1024⟩,⟨(R u96 Z1656 96),Z5203,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R Z6269 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z378 u7 7),Z3794,(R (R Z7260 u99 99) u118 118),(R Z378 u7 7)⟩,⟨(R u71 Z1184 71),Z4634,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1930,Z5380,Z1930,Z1930⟩,⟨Z2749,Z6470,Z2749,Z2749⟩⟩,⟨⟨Z606,Z4016,(R Z7371 u75 75),Z606⟩,⟨(R u122 Z1349 122),Z4779,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2122,Z5757,Z2122,Z2122⟩,⟨Z3052,(R Z6755 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u7 7),Z4206,(R Z7533 u99 99),(R Z749 u7 7)⟩,⟨(R u32 Z1521 32),Z5008,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,Z6008,Z2308,Z2308⟩,⟨Z3376,Z6863,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,(R Z7174 u75 75),(R u65 Z238 65)⟩,⟨Z1044,Z4446,(R Z7735 u99 99),Z1044⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨(R u112 Z2478 112),Z6317,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R (R Z7302 u75 75) u118 118),(R u65 Z450 65)⟩,⟨(R u32 Z1210 32),Z4698,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z5464,Z1972,Z1972⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6535 u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z646,Z4058,Z7423,Z646⟩,⟨(R u123 Z1404 123),Z4850,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 Z2165 122),Z5795,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u125 Z3140 125),(R Z6775 u75 75),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4242,Z7581,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1559 96),Z5063,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3436,(R Z6917 u75 75),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3491,Z6948,(R u65 Z67 65)⟩,⟨(R u3 Z942 3),Z4298,Z7614,(R u3 Z942 3)⟩,⟨(R u96 Z1604 96),Z5127,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6190,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z290,Z3675,Z7216,Z290⟩,⟨Z1114,Z4536,Z1114,Z1114⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨(R u113 Z2558 113),Z6369,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z3879,(R Z7328 u75 75),Z500⟩,⟨(R u57 Z1261 57),Z4749,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2032 48),Z5577,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2876,(R Z6609 u118 118),Z2876,Z2876⟩⟩,⟨⟨Z680,Z4124,(R Z7469 u118 118),Z680⟩,⟨(R u96 Z1456 96),Z4916,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2218 123),Z5887,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R (R Z3233 u59 59) u61 61),Z6811,(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3524,Z6972,(R u3 Z151 3)⟩,⟨Z1005,Z4346,(R Z7652 u99 99),Z1005⟩,⟨(R u96 Z1644 96),Z5173,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z6245 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u71 Z340 71),Z3739,Z7242,(R u71 Z340 71)⟩,⟨(R Z1147 u118 118),Z4588,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5308,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2675 u115 115),Z6418,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z522,Z3990,(R (R Z7353 u75 75) u99 99),Z522⟩,⟨(R Z1333 u58 58),Z4766,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2071 112),Z5728,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6721,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z718,Z4170,Z7508,Z718⟩,⟨(R u125 Z1502 125),Z4939,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2274 112),Z5980,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3318,(R Z6839 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3575,(R Z7002 u99 99),(R Z189 u67 67)⟩,⟨Z1029,Z4410,(R Z7699 u99 99),Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5214,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2464 48),(R (R Z6274 u75 75) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u71 Z383 71),Z3811,Z7272,(R u71 Z383 71)⟩,⟨(R u71 Z1188 71),Z4650,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1941,Z5394,Z1941,Z1941⟩,⟨(R (R Z2756 u50 50) u53 53),Z6478,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z614 u75 75),Z4024,(R Z7379 u75 75),(R Z614 u75 75)⟩,⟨(R u122 Z1353 122),Z4784,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2134 u121 121),Z5764,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R Z3077 u59 59),Z6760,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z773 u75 75),Z4216,(R Z7547 u118 118),(R Z773 u75 75)⟩,⟨(R u32 Z1531 32),Z5022,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u61 61),Z6034,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3393,Z6870,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z262,Z3635,(R Z7178 u75 75),Z262⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4462,Z7748,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1770,Z5239,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6326,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z471,Z3854,(R Z7309 u75 75),Z471⟩,⟨(R u32 Z1218 32),Z4714,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1976 u118 118),Z5471,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2823,Z6541,Z2823,Z2823⟩⟩,⟨⟨Z651,Z4068,Z7434,Z651⟩,⟨(R u32 Z1418 32),Z4862,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2170 122),Z5815,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u125 Z3147 125),Z6786,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4258,(R Z7588 u99 99),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1572,Z5067,Z1572,Z1572⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨Z3445,(R Z6921 u75 75),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40971 ok40971)

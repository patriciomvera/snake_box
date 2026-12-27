import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s28070 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9371648634557661675544) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010591510958326464662) (lf 8855337967672552390696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 111061479538700) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578889951) (lf 91268994875406) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100066162573463) (lf 6420178592157042720796) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1157555956185153558) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 93469628776486) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843072142) (lf 7896134290838605381660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575865450695) (lf 8855419040162426601526) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104127393965) (lf 134151559979046) (lf 139104127393965) (lf 139104127393965)) (node (lf 3449251) (lf 1099009162371514410) (lf 3449251) (lf 3449251))) (node (node (lf 8781505959783715651750) (lf 8043708244528061857822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 9298122896727891165262) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 141303620681838) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6715371526736136437776))) (node (node (node (lf 614443) (lf 7379454317788934766616) (lf 614443) (lf 614443)) (node (lf 12416639129) (lf 9298113868637915480104) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 10805690382) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 10334978068) (lf 2105585) (lf 2105585))) (node (node (lf 2080612379) (lf 7895963154052764991516) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 9150512897748741242926) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 909815645750247450) (lf 17114587355) (lf 17114587355)) (node (lf 3522881) (lf 16375955498) (lf 3522881) (lf 3522881))) (node (node (lf 127005338443943) (lf 9372080982320913285148) (lf 127005338443943) (lf 127005338443943)) (node (lf 13826097355) (lf 9150512904345811009594) (lf 13826097355) (lf 13826097355)) (node (lf 132507192058031) (lf 1157560355573907498) (lf 132507192058031) (lf 132507192058031)) (lf 3383707)) (node (node (lf 11879686313) (lf 6715389554328785485864) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 9150666042126304673878) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372063017957968232630) (lf 11945787400) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 6641611572038928285712))) (node (node (node (lf 113811198828687) (lf 6862999526919656341528) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 9372080988917983051816) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 1157555955648282638) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 137455329034260) (lf 3195157) (lf 3195157))) (node (node (lf 119859250954395) (lf 9297942725255005323292) (lf 119859250954395) (lf 119859250954395)) (node (lf 96718788214909369626001440) (lf 9371765743541136310324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 17248337958) (lf 1810649) (lf 1810649)) (node (lf 3293523) (lf 135253218738246) (lf 3293523) (lf 3293523))) (node (node (lf 32438747504683) (lf 7600842271570151194654) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 9372062984415078187066) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837104) (lf 1157536168196784198) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7600743184681767469072)) (node (node (lf 133053390700723) (lf 9297942731852075089960) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704738771155) (lf 10804625416) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243499579) (lf 909805195020582924) (lf 69827243499579) (lf 69827243499579)) (lf 7896026197850478526480))) (node (node (node (lf 114361021759633) (lf 7896107267041817853976) (lf 114361021759633) (lf 114361021759633)) (node (lf 138001260109995) (lf 7822338316140471222316) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 725164212468531222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 9224173760060007530518) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915351) (lf 7600896313666168111132) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 8855337975369133785142) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781927) (lf 17248993398) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 16779149434) (lf 3514795) (lf 3514795))) (node (node (lf 25841409253391) (lf 9297978755151535980574) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 9150666034429723279432) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576213) (lf 1157560357721391178) (lf 139104664576213) (lf 139104664576213)) (lf 8043483056850111528976)) (node (node (lf 65424633258007) (lf 8855256902879259574312) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 135250735710216) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227422780) (lf 16509747212) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1188972293469110281) (lf 6862900447727854010392) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 9076653869361651826838) (lf 7822338313941447966760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 17248911372) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099734106302) (lf 111060204470286) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117659959279767) (lf 7600770212876601507868) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107357) (lf 8855274920576303972398) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 1125988427595989014) (lf 16980353181) (lf 16980353181)) (node (lf 3391797) (lf 115459861659686) (lf 3391797) (lf 3391797))) (node (node (lf 270361) (lf 8043735265026314502172) (lf 270361) (lf 270361)) (node (lf 126458200178887) (lf 9150666024534118629430) (lf 126458200178887) (lf 126458200178887)) (node (lf 138554371571884) (lf 1125991177113255974) (lf 138554371571884) (lf 138554371571884)) (node (lf 3219847) (lf 1099009164518998090) (lf 3219847) (lf 3219847))) (node (node (lf 3288719405) (lf 8043735266125826129950) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 9298140911126400680014) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538359) (lf 141303754948726) (lf 136905775538359) (lf 136905775538359)) (lf 7822176171160722800656))) (node (node (node (lf 24740957921293) (lf 7895963151853741735960) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 9150548923247225389096) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 765700456868823054) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 11945787412) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 8855401021365870575662) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 129753177866266) (lf 14967038111) (lf 14967038111)) (node (lf 3260743) (lf 111062620389426) (lf 3260743) (lf 3260743))) (node (node (lf 126455515512999) (lf 7379454321087469649950) (lf 126455515512999) (lf 126455515512999)) (node (lf 1495245659191222346) (lf 8043744288718243676218) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 131407143362735) (lf 909824992068845618) (lf 131407143362735) (lf 131407143362735)) (lf 3506559)) (node (node (lf 16174686377) (lf 7895981175048344272936) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1933320) (lf 2039929) (lf 2039929)) (lf 7895990169053459496976))) (node (node (node (lf 927837191354318991) (lf 9371756720948718764056) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103916399648923) (lf 7379508371979579588652) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356811) (lf 1157560353694859278) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293463) (lf 97866601611286) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069845) (lf 7527082315773431414812) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 7896125296833490157620) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 13288128545) (lf 1777873) (lf 1777873)) (node (lf 3424597) (lf 130855440597066) (lf 3424597) (lf 3424597))) (node (node (lf 12483657899) (lf 8855220868584682405918) (lf 12483657899) (lf 12483657899)) (node (lf 61029271330887) (lf 9371873840927309676616) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577896691) (lf 141303083483206) (lf 16577896691) (lf 16577896691)) (lf 9297843639466133225488)) (node (node (lf 1387141674337476628) (lf 7527082322370501181480) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16443449557) (lf 88521021014024) (lf 16443449557) (lf 16443449557)) (node (lf 140204713140411) (lf 10334978060) (lf 140204713140411) (lf 140204713140411)) (lf 8043618164838932889616))) (node (node (node (lf 46732801187861) (lf 8855364980474223640600) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 9371900847131911159852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 747686058896179222) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 97866870046746) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 9150422815860589019164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1745101) (lf 8043699250522946633782) (lf 1745101) (lf 1745101)) (node (lf 925769) (lf 1157518573862993958) (lf 925769) (lf 925769)) (node (lf 3285391) (lf 16510779510) (lf 3285391) (lf 3285391))) (node (node (lf 97318524510375) (lf 7600896314765679738910) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 9372062992111659581512) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 1157555960211685458) (lf 136905641074869) (lf 136905641074869)) (lf 6198817656675055681552)) (node (node (lf 101717107957911) (lf 7822257249148155150376) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 10804690956) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067180221) (lf 1107976775717404684) (lf 139105067180221) (lf 139105067180221)) (lf 9372080975723843518480)))) (node (node (node (node (lf 221197) (lf 8043492068447412797464) (lf 221197) (lf 221197)) (node (lf 3825655833) (lf 7896134297435675148328) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 141303753916428) (lf 8120901705) (lf 8120901705)) (node (lf 2105473) (lf 16375726094) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 9297870667660967264284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 7600959373956556062766) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 747686059164614682) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 135251071254566) (lf 3391803) (lf 3391803))) (node (node (lf 1319065) (lf 9298122869240100470812) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 1157533967294447658) (lf 69826572574767) (lf 69826572574767)) (lf 3375485)) (node (node (lf 3288702993) (lf 9371909846634584522782) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 8855401042256591503444) (lf 14027432081) (lf 14027432081)) (node (lf 136905775440087) (lf 9529573384) (lf 136905775440087) (lf 136905775440087)) (lf 9371702673355143708688))) (node (node (node (lf 1171471) (lf 7379472332187444281368) (lf 1171471) (lf 1171471)) (node (lf 9150418326558640242840) (lf 9150566937645734903848) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 1157533965415399438) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 1933332) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 7822194192156302082076) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 8855419035764380090414) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 134151224377370) (lf 761937) (lf 761937)) (node (lf 3260747) (lf 16376021042) (lf 3260747) (lf 3260747))) (node (node (lf 2751782921) (lf 9150341752166807830558) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 9371909862027747311674) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317645164718) (lf 141303083319346) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 6198790635077291409424)) (node (node (lf 168229171789875) (lf 7379481348182792060968) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055538430163) (lf 9372063014101892137072) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153058410315284664) (lf 16778215432) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7379508356586416799760))) (node (node (node (lf 44531361898505) (lf 7896026202248525037592) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001394393243) (lf 9371756731943835041836) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 2105364) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 15838920726) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 9371756723147742019612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 8043744285419708792884) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 13557309514) (lf 1712289) (lf 1712289)) (node (lf 3473751) (lf 15839412306) (lf 3473751) (lf 3473751))) (node (node (lf 1351112876781576204) (lf 6863008537417445982238) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912858300615) (lf 8043744296414825070664) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846348531) (lf 141303620354118) (lf 16846348531) (lf 16846348531)) (lf 6420169578360718196752)) (node (node (lf 1098981675520925874) (lf 9371756729744811786280) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 91270269943816) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513306) (lf 11408850956) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 9150485859658302554128))) (node (node (node (lf 30238650343447) (lf 9371900836136794882072) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227823600260169882) (lf 9371927868729675431980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 891801246972297238) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 15838953498) (lf 3227943) (lf 3227943))) (node (node (lf 105014032031895) (lf 7600959364060951412764) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762757857351) (lf 9298086854736732602422) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 598057) (lf 1157533967026012198) (lf 598057) (lf 598057)) (node (lf 3482023) (lf 7748398214159633039398) (lf 3482023) (lf 3482023))) (node (node (lf 105015105904807) (lf 8855274911780210950174) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 9371909871923351961676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004367540) (lf 1157560358258262098) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7379409277394614468624)) (node (node (lf 105015642841255) (lf 9150422822457658785832) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164759) (lf 141297579147276) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872510601273245884) (lf 82472901722126) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 6641530511643681980440)))) (node (node (node (node (lf 352271) (lf 6346436649659320827928) (lf 352271) (lf 352271)) (node (lf 3825541145) (lf 9298086847040151207976) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 725162012908371982) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 9076545759876487626766) (lf 1056881) (lf 1056881))) (node (node (lf 118757994471574) (lf 7379454319987958022172) (lf 118757994471574) (lf 118757994471574)) (node (lf 4228341815) (lf 7822347324439237607470) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 801729254693158938) (lf 8523604047) (lf 8523604047)) (node (lf 3408193) (lf 111062083518506) (lf 3408193) (lf 3408193))) (node (node (lf 161631296618535) (lf 9298140883638609985564) (lf 161631296618535) (lf 161631296618535)) (node (lf 1486237360290627659) (lf 8043699252721969889338) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1648379043718479918) (lf 1157540564364312618) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3473789)) (node (node (lf 11879702701) (lf 9371927861033094037534) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 9372026969911710318676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 108856348934152) (lf 140204310192311) (lf 140204310192311)) (lf 7527046280379342618640))) (node (node (node (lf 43433863667727) (lf 6715398552731947221016) (lf 43433863667727) (lf 43433863667727)) (node (lf 67624193450011) (lf 9298239969427482083368) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 1157540562485264398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440913) (lf 945849385739436052) (lf 3440913) (lf 3440913))) (node (node (lf 120409073901723) (lf 9371720694350722990108) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 9150666020136072118318) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 1125988427864424474) (lf 1827033) (lf 1827033)) (node (lf 3457359) (lf 115462009143366) (lf 3457359) (lf 3457359))) (node (node (lf 12349415590) (lf 8043555122140730982430) (lf 12349415590) (lf 12349415590)) (node (lf 15906513101) (lf 9371927876426256826426) (lf 15906513101) (lf 15906513101)) (node (lf 13577380161132323012656) (lf 1107983375673507890) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6715299469142098378768)) (node (node (lf 133603213631667) (lf 7895990182247599030312) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1319041) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 129755660206088) (lf 2056315) (lf 2056315)) (lf 9371756716550672252944))) (node (node (node (lf 82209907429036952849055752) (lf 9371765728147973521432) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015911211163) (lf 9297978762848117375020) (lf 105015911211163) (lf 105015911211163)) (node (lf 8191345281055680184474) (lf 108862456250388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 137449020801046) (lf 3375389) (lf 3375389))) (node (node (lf 120958896832669) (lf 8043600157037493141532) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 16577847527) (lf 2105580) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 137453047332946) (lf 3408225) (lf 3408225))) (node (node (lf 129754184655018) (lf 7896026205547059920926) (lf 129754184655018) (lf 129754184655018)) (node (lf 114912858267791) (lf 9371909869724328706120) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 1157540566511796298) (lf 16846315699) (lf 16846315699)) (lf 7379400270195359711248)) (node (node (lf 1499191) (lf 7600878305864728363048) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 115459526115336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052310303523002) (lf 14093533196) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 8043708236831480463376))) (node (node (node (lf 1252030385236410391) (lf 9371909843336049639448) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 7822239238048180518958) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 945844442500841494) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 137449289236506) (lf 3260715) (lf 3260715))) (node (node (lf 122606218043535) (lf 9298059818845317169180) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 8855401025763917086774) (lf 118211393167559) (lf 118211393167559)) (node (lf 8120770601) (lf 129753513467942) (lf 8120770601) (lf 8120770601)) (node (lf 3309943) (lf 7453286339975785627690) (lf 3309943) (lf 3309943))) (node (node (lf 131403384971407) (lf 9150485867354883948574) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 7896161339924160348238) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 135255769227382) (lf 69827109511255) (lf 69827109511255)) (lf 8855148803294062952464)) (node (node (lf 105015642742935) (lf 7600959370658021179432) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 141298384551948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 84671925010446) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 40133852274697) (lf 6198817661073102192664) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 9150485872852442087464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 115459526115340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578889919) (lf 93468018163726) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 117658348617879) (lf 6641539521041959993372) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 141303619960854) (lf 14832803997) (lf 14832803997)) (node (lf 3277107) (lf 97867675353126) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 8855364982673246896156) (lf 1318945) (lf 1318945)) (node (lf 117661570236615) (lf 9150566945342316298294) (lf 117661570236615) (lf 117661570236615)) (node (lf 138554573168844) (lf 141303620091942) (lf 138554573168844) (lf 138554573168844)) (node (lf 3506553) (lf 1108019660161204266) (lf 3506553) (lf 3506553))) (node (node (lf 8781505959783715651726) (lf 8855364983772758523934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 9371909873022863589454) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 1108016361022341230) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7379454313390888255504))) (node (node (node (lf 1946296333) (lf 7527028270378879615000) (lf 1946296333) (lf 1946296333)) (node (lf 16711622839) (lf 9371900844932887904296) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 17248141326) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 891797393312530452) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 8043537106642709839900) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 9298086850338686091310) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1157536165243994138) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 135251339690026) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 6420223629252828135454) (lf 127005875314855) (lf 127005875314855)) (node (lf 14631403723) (lf 9298086856935755857978) (lf 14631403723) (lf 14631403723)) (node (lf 140203907735759) (lf 1157562554597195818) (lf 140203907735759) (lf 140203907735759)) (lf 3408255)) (node (node (lf 11879686289) (lf 7379472340983537303592) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 9372062999808240975958) (lf 185823505580115) (lf 185823505580115)) (node (lf 9150697582724241866934) (lf 13288128520) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6715398548333900709904))) (node (node (node (lf 95668115996815) (lf 7379508360984463310872) (lf 95668115996815) (lf 95668115996815)) (node (lf 94905178124558541550665754) (lf 7379481350381815316524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 134151224279054) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 84672461881366) (lf 3293461) (lf 3293461))) (node (node (lf 119859250970779) (lf 6715425576528734748700) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564861) (lf 8043618184630142189620) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 17248370730) (lf 1810641) (lf 1810641)) (node (lf 3342675) (lf 137452242026566) (lf 3342675) (lf 3342675))) (node (node (lf 1342104577880981547) (lf 7822203200455068467230) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197556295) (lf 8855365006862502707272) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464107209818288) (lf 945864784204152902) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7822104113566684741648)) (node (node (lf 1482805) (lf 9371729708147047514152) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 17247076360) (lf 14832804051) (lf 14832804051)) (node (lf 1702429936701104218) (lf 163852) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 9297978747454954586128))) (node (node (node (lf 29139004497941) (lf 8855337958876459368472) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 7896125292435443646508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 1157509776696098838) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 8781596017478249103382) (lf 3522845) (lf 3522845))) (node (node (lf 34636696870927) (lf 7822257242551085383708) (lf 34636696870927) (lf 34636696870927)) (node (lf 14295867593) (lf 9150485880549023481910) (lf 14295867593) (lf 14295867593)) (node (lf 15503777959) (lf 16778535034) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 16376512622) (lf 3539297) (lf 3539297))) (node (node (lf 61026049810471) (lf 9371765731446508404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439694991) (lf 9298239987019668127816) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576181) (lf 1157562556744679498) (lf 139104664576181) (lf 139104664576181)) (lf 8855139796094808195088)) (node (node (lf 65424633159703) (lf 9150404808059149271080) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 141303753916424) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438235534327868) (lf 16778215436) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 9371900831738748370960)))) (node (node (node (node (lf 1188989886728896521) (lf 7379409281792660979736) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 9076653868811560468630) (lf 7896125290236420390952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 130852689133580) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099733975230) (lf 115458251046926) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 7822131141761518780444) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9150422825756193669166) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1157562553255018518) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 15839051814) (lf 3424565) (lf 3424565))) (node (node (lf 270353) (lf 9371900838335818137628) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 9298239977124063477814) (lf 1646665) (lf 1646665)) (node (lf 1135039063399170220) (lf 1157562554328760358) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3244411) (lf 1108019662308687946) (lf 3244411) (lf 3244411))) (node (node (lf 3288719401) (lf 8043744273325080887326) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 9371927887421373104206) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672231) (lf 141304023384186) (lf 140204444672231) (lf 140204444672231)) (lf 7895963147455695224848))) (node (node (node (lf 42333143965709) (lf 8855193843688383250456) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 9298122875837170237480) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 801729253887852558) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 13288128532) (lf 3449251) (lf 3449251))) (node (node (lf 3959676955) (lf 6862963500321660567580) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 9150548926545760272430) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 141303083122714) (lf 17114587343) (lf 17114587343)) (node (lf 3293511) (lf 115460666966066) (lf 3293511) (lf 3293511))) (node (node (lf 126456052383911) (lf 7527028273677414498334) (lf 126456052383911) (lf 126456052383911)) (node (lf 12249052440094493458444) (lf 8855401027962940342330) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203773255855) (lf 1157536166854606898) (lf 140203773255855) (lf 140203773255855)) (lf 3539327)) (node (node (lf 16174686353) (lf 9371720700947792756776) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954121427) (lf 9298276025712291807322) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 15972810760) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043564121643404345360))) (node (node (node (lf 113261375897743) (lf 7379517368183718068248) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393267) (lf 7527082324569524437036) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245001371) (lf 1125988427059118094) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 108861718052886) (lf 3326231) (lf 3326231))) (node (node (lf 33537051025421) (lf 7822230220953321111580) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 9371864822732938641460) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 13288874054) (lf 2105561) (lf 2105561)) (node (lf 3490133) (lf 16376217674) (lf 3490133) (lf 3490133))) (node (node (lf 12483674283) (lf 9371729702649489375262) (lf 12483674283) (lf 12483674283)) (node (lf 61028197523471) (lf 7896161336625625464904) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846332147) (lf 1071965573770756166) (lf 16846332147) (lf 16846332147)) (lf 9371630615761105649680)) (node (node (lf 134702591025331) (lf 7600869298665473605672) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482325) (lf 141297579147272) (lf 16443482325) (lf 16443482325)) (node (lf 139105067032763) (lf 747682203089190924) (lf 139105067032763) (lf 139105067032763)) (lf 7527172381168909221904))) (node (node (node (lf 1243022086335823893) (lf 9371873814539030609944) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9224227824150620029082) (lf 8043744281021662281772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869853) (lf 1157516373765963798) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 108861986488346) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 9297996768450533867548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14228750536) (lf 7896134305132256542774) (lf 14228750536) (lf 14228750536)) (node (lf 925737) (lf 801732003941990438) (lf 925737) (lf 925737)) (node (lf 3342703) (lf 16779214970) (lf 3342703) (lf 3342703))) (node (node (lf 97318524510351) (lf 7822257243650597011486) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 7896161338824648720460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664330421) (lf 134154512769106) (lf 139104664330421) (lf 139104664330421)) (lf 6420178585559972954128)) (node (node (lf 101717107859607) (lf 7896044225443127574568) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 17247141900) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345131196) (lf 909820588183601164) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 5829873772398985314328)))) (node (node (node (node (lf 352269) (lf 8855148807692109463576) (lf 352269) (lf 352269)) (node (lf 3825639465) (lf 8043708250025619996712) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 137449758998540) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 135249460641806) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107210760) (lf 9371657643955939688476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 8855337970971087274030) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1157516374034399258) (lf 6376054863) (lf 6376054863)) (node (lf 3506491) (lf 137450094542886) (lf 3506491) (lf 3506491))) (node (node (lf 1319057) (lf 9371909845535072895004) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 8043681238323460374586) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 909820594022334506) (lf 62129856700463) (lf 62129856700463)) (lf 3391869)) (node (node (lf 3288670225) (lf 8855419026968287068190) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 9298122900026426048596) (lf 16174948553) (lf 16174948553)) (node (lf 136905775440055) (lf 747675606019325960) (lf 136905775440055) (lf 136905775440055)) (lf 6420241635954756255760))) (node (node (node (lf 25840603766799) (lf 7822194189957278826520) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 9298140890235679752232) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 909815644944941070) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 16509747220) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 7895981168451274506268) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9150566940944269787182) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 141303619993626) (lf 729169) (lf 729169)) (node (lf 3293515) (lf 135251876560946) (lf 3293515) (lf 3293515))) (node (node (lf 101166882300070) (lf 6420241643651337650206) (lf 101166882300070) (lf 101166882300070)) (node (lf 14832738507) (lf 8855419042361449857082) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788145326) (lf 1071954578654478386) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6346364587667236257808)) (node (node (lf 168229171806259) (lf 7527055300772736909352) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055538446547) (lf 9372081028500401651824) (lf 133055538446547) (lf 133055538446547)) (node (lf 9445854497302812229816) (lf 891803990382395400) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7527082309176361648144))) (node (node (node (lf 44531361882121) (lf 8855256894083166552088) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015911276715) (lf 7822239236948668891180) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003407855771) (lf 91270269943828) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473689) (lf 130851950936086) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 9371909858729212428340) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 13557047370) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391835) (lf 130855977467986) (lf 3391835) (lf 3391835))) (node (node (lf 130304007577771) (lf 7379517371482252951582) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967755) (lf 8855401035659521736776) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 1157560357452955718) (lf 16577880275) (lf 16577880275)) (lf 6641530507245635469328)) (node (node (lf 134152768102578) (lf 6863008542915004121128) (lf 134152768102578) (lf 134152768102578)) (node (lf 47834326425623) (lf 97867339808776) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663513274) (lf 11945787404) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 9371846788543219826704))) (node (node (node (lf 47830836387863) (lf 8043744270026546003992) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 6863008546213539004462) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1157533965952270358) (lf 8389369933) (lf 8389369933)) (node (lf 3260711) (lf 130852219371546) (lf 3260711) (lf 3260711))) (node (node (lf 122606218076311) (lf 7822320292945868685340) (lf 122606218076311) (lf 122606218076311)) (node (lf 179225630408775) (lf 7896161326730020814902) (lf 179225630408775) (lf 179225630408775)) (node (lf 8121098313) (lf 909818394999078950) (lf 8121098313) (lf 8121098313)) (node (lf 3211639) (lf 1062964971921096742) (lf 3211639) (lf 3211639))) (node (node (lf 96218744414351) (lf 9150422816960100646942) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 9371927886321861476428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513849524) (lf 1157562557281550418) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7822131135164449013776)) (node (node (lf 100617327796375) (lf 9297996775047603634216) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 1318924) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 6272568603073497448462) (lf 2089087) (lf 2089087)) (lf 6715317487938654404632)))) (node (node (node (node (lf 614415) (lf 6420223625954293252120) (lf 614415) (lf 614415)) (node (lf 8120639513) (lf 9371873823335123632168) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 1157507577135939598) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 765694402843820052) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454294) (lf 7527028272577902870556) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341807) (lf 7896134300734210031662) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 1157522971104264218) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 115460130095146) (lf 3440961) (lf 3440961))) (node (node (lf 161631833489447) (lf 9371927859933582409756) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416455883) (lf 7896134307331279798330) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648386740299874350) (lf 141303083253802) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506557)) (node (node (lf 11879702697) (lf 9372062969021915398174) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 10066509832) (lf 135805189939383) (lf 135805189939383)) (lf 7822194185559232315408))) (node (node (node (lf 96217938927759) (lf 7379481339386699038744) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439015923739) (lf 9372026945722454507560) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 129753177767950) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457297) (lf 1125997771565187092) (lf 3457297) (lf 3457297))) (node (node (lf 102265185861787) (lf 6715398554930970476572) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325167) (lf 9372062977818008420398) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 1157562553523453978) (lf 1827025) (lf 1827025)) (node (lf 3195219) (lf 15839313990) (lf 3195219) (lf 3195219))) (node (node (lf 101166882300070) (lf 9297933719155262193694) (lf 101166882300070) (lf 101166882300070)) (node (lf 15906611405) (lf 9150666026733141884986) (lf 15906611405) (lf 15906611405)) (node (lf 132507192107185) (lf 1157560356110778418) (lf 132507192107185) (lf 132507192107185)) (lf 6862873421732043227152)) (node (node (lf 102266796671155) (lf 8043564134837543878696) (lf 102266796671155) (lf 102266796671155)) (node (lf 12544200349672429731860) (lf 141300532297761) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827377979483) (lf 9529573388) (lf 69827377979483) (lf 69827377979483)) (lf 7379517363785671557136))) (node (node (node (lf 114910844559503) (lf 7379535382582227583000) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528610987) (lf 8043618180232095678508) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956933029675162) (lf 115457378631700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 7453250300183650320406) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 9150404801462079504412) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 8855274924974350483510) (lf 1450145) (lf 1450145)) (node (lf 16040911047) (lf 17248927854) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 15973843054) (lf 3440993) (lf 3440993))) (node (node (lf 129754989961386) (lf 8043600158137004769310) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967695) (lf 8855419050058031251528) (lf 131405666967695) (lf 131405666967695)) (node (lf 16309182643) (lf 141303083515978) (lf 16309182643) (lf 16309182643)) (lf 7600761199080276983824)) (node (node (lf 31339772796967) (lf 7822239234749645635624) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 130852689133576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1933324) (lf 2072701) (lf 2072701)) (lf 9371873810140984098832))) (node (node (node (lf 1252047979033067543) (lf 9298239960631389061144) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 1157540563022135318) (lf 16980353243) (lf 16980353243)) (node (lf 3391789) (lf 6272640667264605274138) (lf 3391789) (lf 3391789))) (node (node (lf 7010483411371519295630) (lf 7896125283639350624284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486189767) (lf 9150548930943806783542) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091597) (lf 141303083221030) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342711) (lf 7453376411968333201450) (lf 3342711) (lf 3342711))) (node (node (lf 105015105872015) (lf 8043699237328807100446) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 8043744299713359953998) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 141303754883190) (lf 69827109511223) (lf 69827109511223)) (lf 6346436645261274316816)) (node (node (lf 135802505322663) (lf 7822320299542938452008) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 93469293232140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 7305604285601620901902) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 40134926016521) (lf 6420178589958019465240) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925142) (lf 9298059825442386935848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 141301337702412) (lf 1777753) (lf 1777753)) (node (lf 140204578824415) (lf 97866064740366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 963870386419859607) (lf 6715326497336932417564) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 7896044228741662457902) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1107974029086474262) (lf 16980353229) (lf 16980353229)) (node (lf 3309875) (lf 108862791794726) (lf 3309875) (lf 3309875))) (node (node (lf 270367) (lf 9298086840443081441308) (lf 270367) (lf 270367)) (node (lf 126457663258823) (lf 9298140897932261146678) (lf 126457663258823) (lf 126457663258823)) (node (lf 138554573168812) (lf 1107976778603741222) (lf 138554573168812) (lf 138554573168812)) (node (lf 3539321) (lf 1126034058670719018) (lf 3539321) (lf 3539321))) (node (node (lf 8781505959783715618958) (lf 9371873817837565493278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 8855419053356566134862) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 1157560360137310318) (lf 140204444672243) (lf 140204444672243)) (lf 7527028265980833103888))) (node (node (node (lf 5167521805) (lf 7600815246673852039192) (lf 5167521805) (lf 5167521805)) (node (lf 12416622761) (lf 8043744278822639026216) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 747686058359308302) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 11140382740) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 9297915703657241051164) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 9371873826633658515502) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 945844442769276954) (lf 14967038159) (lf 14967038159)) (node (lf 3211591) (lf 137450362978346) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 6715371534432717832222) (lf 127005875364007) (lf 127005875364007)) (node (lf 14631420107) (lf 9371873833230728282170) (lf 14631420107) (lf 14631420107)) (node (lf 132507191861423) (lf 891810593559330866) (lf 132507191861423) (lf 132507191861423)) (lf 3441023)) (node (node (lf 16174686381) (lf 7527046293573482151976) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 9372081014206750490710) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372063017957162926262) (lf 13556596744) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7379481334988652527632))) (node (node (node (lf 113260302041231) (lf 7527082313574408159256) (lf 113260302041231) (lf 113260302041231)) (node (lf 94905178124558541550600218) (lf 7600842279266732589100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356819) (lf 141303619895310) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211543) (lf 91269531746326) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 6862999529118679597084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 7822320306140008218676) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 11946696754) (lf 2105565) (lf 2105565)) (node (lf 3375445) (lf 115462277578826) (lf 3375445) (lf 3375445))) (node (node (lf 102816082665643) (lf 7895990176750040891422) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 9150512912042392404040) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731607728) (lf 1157540566243360838) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7895891089861657165840)) (node (node (lf 33538661834773) (lf 6715425583125804515368) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206611) (lf 17247141896) (lf 134705007206611) (lf 134705007206611)) (node (lf 1702428837122097210) (lf 10066509836) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7822257235954015617040))) (node (node (node (lf 46731190542357) (lf 9298059816646293913624) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 8043699245025388494892) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869909) (lf 10805755926) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 91269800181786) (lf 3359007) (lf 3359007))) (node (node (lf 52228882915343) (lf 8043618171436002656284) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679561) (lf 7822338321638029361206) (lf 1679561) (lf 1679561)) (node (lf 1108016365720617126) (lf 17249026170) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244399) (lf 135255903092846) (lf 3244399) (lf 3244399))) (node (node (lf 61026049810447) (lf 7379535385880762466334) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 9372026963314640552008) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 141303083581522) (lf 139104933028053) (lf 139104933028053)) (lf 9297861653864642740240)) (node (node (lf 93696104730989123407757334) (lf 7379535391378320605224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 137449758998536) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245805) (lf 765703198936973324) (lf 139105067245805) (lf 139105067245805)) (lf 9298122862643030704144)))) (node (node (node (node (lf 1188989886728962057) (lf 7600770210677578252312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1515577) (lf 8043699242826365239336) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 141303216979980) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099197104318) (lf 15838855182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13745439023113) (lf 7895918118056491204636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 9297996778346138517550) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 10805788698) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 130853024677926) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 8043744272225569259548) (lf 1319071) (lf 1319071)) (node (lf 4899528713) (lf 9372026953419035902006) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1157522972178006058) (lf 1957999) (lf 1957999)) (node (lf 3277179) (lf 1126034060818202698) (lf 3277179) (lf 3277179))) (node (node (lf 3288719377) (lf 8855401012569777553438) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 9150666037728258162766) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1157562559697469558) (lf 140204444672215) (lf 140204444672215)) (lf 9150341744470226436112))) (node (node (node (lf 42334217707533) (lf 9371702677753190219800) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 9371909852132142661672) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 1157522970298957838) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 13556596756) (lf 3482023) (lf 3482023))) (node (node (lf 6107160603) (lf 7379472334386467536924) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 9298122879135705120814) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 1071945232335880218) (lf 14966972575) (lf 14966972575)) (node (lf 3342663) (lf 15839150130) (lf 3342663) (lf 3342663))) (node (node (lf 126456052433063) (lf 7822176178857304195102) (lf 126456052433063) (lf 126456052433063)) (node (lf 1495245659191222284) (lf 9150548933142830039098) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1144046262788341966) (lf 1157540564901183538) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 5756068777307456864272)) (node (node (lf 1466419) (lf 6641611585233067819048) (lf 1466419) (lf 1466419)) (node (lf 119861130461395) (lf 9372063002007264231514) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775554777) (lf 1998856) (lf 136905775554777) (lf 136905775554777)) (lf 8855220860888101011472))) (node (node (node (lf 1187857) (lf 7600878297068635340824) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 7822230229749414133804) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356763) (lf 1157562552718147598) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375385) (lf 111060741341206) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 7896017197248293535772) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 8043735278220454035508) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 17248600134) (lf 1777825) (lf 1777825)) (node (lf 3539285) (lf 135253487173706) (lf 3539285) (lf 3539285))) (node (node (lf 1417261) (lf 6862999530218191224862) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 8855392028460266979400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662547) (lf 1157555959406379078) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216)) (node (node (lf 134702859460787) (lf 7822230227550390878248) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 270344) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 909811792090447884) (lf 140204578660539) (lf 140204578660539)) (lf 7822320286348798918672))) (node (node (node (lf 1243039680132481045) (lf 7896161310237346398232) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9224227824150619963546) (lf 9298122878036193493036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 801729254424723478) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 111061009776666) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614550765582) (lf 9371783744745506291740) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 8855364996966898057270) (lf 1630279) (lf 1630279)) (node (lf 991305) (lf 1157522971909570598) (lf 991305) (lf 991305)) (node (lf 3375473) (lf 137455463252086) (lf 3375473) (lf 3375473))) (node (node (lf 97318524477583) (lf 7896044219945569435678) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 9371900864724097204300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 141303620452434) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6715326490739862650896)) (node (node (lf 135802102669479) (lf 8043618178033072422952) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 88520752545804) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 1126010965704917004) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6198808653873847435288)))) (node (node (node (node (lf 614413) (lf 9297870665461944008728) (lf 614413) (lf 614413)) (node (lf 3825639449) (lf 8855364989270316662824) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 141304022384652) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 137448483930126) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 6346436651858344083484) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 9150485876150976970798) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 765700457674129434) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 97867943788586) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 8855419025868775440412) (lf 1368103) (lf 1368103)) (node (lf 118761216090310) (lf 8855337977568157040698) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826438094895) (lf 1157536166317735978) (lf 69826438094895) (lf 69826438094895)) (lf 3416479)) (node (node (lf 7583703081) (lf 9150566932148176764958) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 9371909876321398472788) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 1071934784021839880) (lf 136905775308983) (lf 136905775308983)) (lf 6641602564839673528336))) (node (node (node (lf 43432789811215) (lf 7895981166252251250712) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232307) (lf 9371927866530652176424) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072694811) (lf 1157536164438687758) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293449) (lf 16778215444) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 9298140893534214635566) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 1107974029354909722) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 137450899849266) (lf 3391821) (lf 3391821))) (node (node (lf 101166882300070) (lf 6862963501421172195358) (lf 101166882300070) (lf 101166882300070)) (node (lf 15906480331) (lf 9150566947541339553850) (lf 15906480331) (lf 15906480331)) (node (lf 1144045712428351662) (lf 1157555958064201778) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 6420151563962208682000)) (node (node (lf 102816619602099) (lf 7600842277067709333544) (lf 102816619602099) (lf 102816619602099)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 1071947978161569800) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7822230214356251344912))) (node (node (node (lf 82209907429036952849072140) (lf 9150404799263056248856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015911276699) (lf 7896026213243641315372) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407790235) (lf 141298384551956) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 16375791638) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 7527091322972686172188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 9371927873127721943092) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 17248632906) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 16376283218) (lf 3318163) (lf 3318163))) (node (node (lf 130304812884139) (lf 7600878300367170224158) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858300559) (lf 9150548940839411433544) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 1157562556476244038) (lf 16577880243) (lf 16577880243)) (lf 6715317483540607893520)) (node (node (lf 134153036538034) (lf 7379517376979811090472) (lf 134153036538034) (lf 134153036538034)) (node (lf 65426781003799) (lf 108862456250376) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663316666) (lf 13288128524) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7822347307946563190800))) (node (node (node (lf 47832447000599) (lf 8855401009271242670104) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 7379517380278345973806) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 909815645481811990) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 16375824410) (lf 3309863) (lf 3309863))) (node (node (lf 122606218076303) (lf 7896107269240841109532) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167279687) (lf 9371900852629469298742) (lf 179226167279687) (lf 179226167279687)) (node (lf 8121098281) (lf 1157536166049300518) (lf 8121098281) (lf 8121098281)) (node (lf 3252619) (lf 8781596026274342125606) (lf 3252619) (lf 3252619))) (node (node (lf 131403384971431) (lf 9297996769550045495326) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 9372026965513663807564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982617780) (lf 141303218012270) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7895918111459421437968)) (node (node (lf 135801968418983) (lf 9371783751342576058408) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 2105356) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243729007) (lf 7453160223793056235534) (lf 69827243729007) (lf 69827243729007)) (lf 6862891440528599253016)))) (node (node (node (node (lf 352283) (lf 6641584554839210524696) (lf 352283) (lf 352283)) (node (lf 12416639157) (lf 7896161319033439420456) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 725164211931660302) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 909809593067159572) (lf 2105597) (lf 2105597))) (node (node (lf 118759605141657) (lf 7600815248872875294748) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341791) (lf 8043708253324154880046) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 891801247240732698) (lf 14967070935) (lf 14967070935)) (node (lf 3473729) (lf 15839084586) (lf 3473729) (lf 3473729))) (node (node (lf 161631833538599) (lf 9372026939125384740892) (lf 161631833538599) (lf 161631833538599)) (node (lf 119860593524939) (lf 8043708259921224646714) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735783) (lf 1071950180607967274) (lf 140203907735783) (lf 140203907735783)) (lf 3539325)) (node (node (lf 11879702673) (lf 6420241649148895789096) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 9298140915524447191126) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 10334978056) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7895981161854204739600))) (node (node (node (lf 113810124972175) (lf 7600842268271616311320) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924949035) (lf 9298275998224501112872) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139091) (lf 141303083024398) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490065) (lf 945866977925742612) (lf 3490065) (lf 3490065))) (node (node (lf 119857371906203) (lf 7600842270470639566876) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325151) (lf 6863008549512073887796) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 11140382753) (lf 2105567) (lf 2105567)) (node (lf 3227987) (lf 130855172161606) (lf 3227987) (lf 3227987))) (node (node (lf 12349472937) (lf 6715398556030482104350) (lf 12349472937) (lf 12349472937)) (node (lf 1062970472298815690) (lf 9298239979323086733370) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057660081) (lf 1157562555134066738) (lf 132507057660081) (lf 132507057660081)) (lf 7379382255796850196496)) (node (node (lf 133053122248883) (lf 8855220874082240544808) (lf 133053122248883) (lf 133053122248883)) (node (lf 1531274456747122708) (lf 141303753916449) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827377979451) (lf 747675606019325964) (lf 69827377979451) (lf 69827377979451)) (lf 7527091316375616405520))) (node (node (node (lf 936845490254913678) (lf 8043618169236979400728) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001528610971) (lf 9371783753541599313964) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029609626) (lf 17248911380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 7748398205363540017174) (lf 3440925) (lf 3440925))) (node (node (lf 17044242358287) (lf 9297978754052024352796) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 9150422830154240180278) (lf 2105521) (lf 2105521)) (node (lf 16040911015) (lf 1999009) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 1999084) (lf 3473761) (lf 3473761))) (node (node (lf 129754989985965) (lf 8855256897381701435422) (lf 129754989985965) (lf 129754989985965)) (node (lf 122609439695047) (lf 9150566955237920948296) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224480056519836713138) (lf 1157555959674814538) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7822122127965194256400)) (node (node (lf 30239992635415) (lf 7896026211044618059816) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 16375881736) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438235534573660) (lf 15972810764) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 7896161305839299887120))) (node (node (node (lf 1252047979033116695) (lf 9372026936926361485336) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 8855256906177794457646) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 129753177833494) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7453232287984164061210) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627843104918) (lf 8043699236229295472668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023060679) (lf 9298122883533751631926) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 1071947981584711718) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408249) (lf 1098989371161919530) (lf 3408249) (lf 3408249))) (node (node (lf 131403384938639) (lf 7822347315643144585246) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 8855401038958056620110) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 137454792482938) (lf 66528440148023) (lf 66528440148023)) (lf 6420223621556246741008)) (node (node (lf 135802505322647) (lf 7896107275837910876200) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 97867339808780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711701987074490430) (lf 7453178238191565750286) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 40134926082057) (lf 6715326495137909162008) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076626847213796245654) (lf 9371846801737359360040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 15839010828) (lf 5973401685) (lf 5973401685)) (node (lf 140204578824383) (lf 108861181181966) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 117659959230615) (lf 6862900449926877265948) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107373) (lf 8043618181331607306286) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1157560354231730198) (lf 14832738461) (lf 14832738461)) (node (lf 3326259) (lf 111061815083046) (lf 3326259) (lf 3326259))) (node (node (lf 270365) (lf 7896161312436369653788) (lf 270365) (lf 270365)) (node (lf 126458200129735) (lf 9371927874227233570870) (lf 126458200129735) (lf 126458200129735)) (node (lf 131957301805228) (lf 1157560355305472038) (lf 131957301805228) (lf 131957301805228)) (node (lf 3187075) (lf 134156257935434) (lf 3187075) (lf 3187075))) (node (node (lf 1450033) (lf 7896161313535881281566) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 9150566958536455831630) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 1157562559160598638) (lf 136905775538391) (lf 136905775538391)) (lf 7600815242275805528080))) (node (node (node (lf 5167620109) (lf 7822176175558769311768) (lf 5167620109) (lf 5167620109)) (node (lf 12416622745) (lf 8855401018067335692328) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 1157516373229092878) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 11408850964) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 9371702679952213475356) (lf 3959660571) (lf 3959660571)) (node (lf 8523341871) (lf 7896161322331974303790) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1157540563290570778) (lf 17114587351) (lf 17114587351)) (node (lf 3227975) (lf 108863597101106) (lf 3227975) (lf 3227975))) (node (node (lf 100067236446375) (lf 6862945487022662680606) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 1157533967831318578) (lf 140203773452495) (lf 140203773452495)) (lf 3473791)) (node (node (lf 11879653521) (lf 7822194198753371848744) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 9150666044325327929434) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372058511608756486326) (lf 14093533192) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7822203192758487072784))) (node (node (node (lf 113261375783055) (lf 8043591147639215128600) (lf 113261375783055) (lf 113261375783055)) (node (lf 103916399648939) (lf 6715425585324827770924) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 1107974028549603342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 93468555034646) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025429) (lf 7379508363183486566428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 7822338320538517733428) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 17248436274) (lf 1810593) (lf 1810593)) (node (lf 3391829) (lf 15839346762) (lf 3391829) (lf 3391829))) (node (node (lf 11678351531) (lf 8043564129339985739806) (lf 11678351531) (lf 11678351531)) (node (lf 61028197556239) (lf 9298086864632337252424) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011597390000) (lf 129755660951622) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 8043465042451602014224)) (node (node (lf 11363464596172608782356) (lf 7379508369780556333096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16443416787) (lf 88520752545800) (lf 16443416787) (lf 16443416787)) (node (lf 1702429936633724986) (lf 765694402843820044) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7896044212248988041232))) (node (node (node (lf 46732801155093) (lf 7896134288639582126104) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010609527555859234970) (lf 7896161321232462676012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869901) (lf 17248206870) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 93468823470106) (lf 3408159) (lf 3408159))) (node (node (lf 52231030431771) (lf 8855274910680699322396) (lf 52231030431771) (lf 52231030431771)) (node (lf 1745097) (lf 7896125297933001785398) (lf 1745097) (lf 1745097)) (node (lf 991345) (lf 765703206922960934) (lf 991345) (lf 991345)) (node (lf 3260783) (lf 137454926381166) (lf 3260783) (lf 3260783))) (node (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 9298276015816687157320) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 1071972170840522834) (lf 139104933028021) (lf 139104933028021)) (lf 9371648630159615164432)) (node (node (lf 101717107957927) (lf 7600896320263237877800) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 88520215609356) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245757) (lf 909818389160312844) (lf 139105067245757) (lf 139105067245757)) (lf 9372026932528314974224)))) (node (node (node (node (lf 122893) (lf 7822131139562495524888) (lf 122893) (lf 122893)) (node (lf 3825655861) (lf 9371864816135868874792) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 135250735710220) (lf 5973385241) (lf 5973385241)) (node (lf 9445881518900173848766) (lf 130851414065166) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 31337759301641) (lf 8043492070646436053020) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 9371783754641110941742) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 17248239642) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 16375922726) (lf 3359035) (lf 3359035))) (node (node (lf 1319069) (lf 8855401011470265925660) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 9298276005921082507318) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 891806195512819754) (lf 69826572574799) (lf 69826572574799)) (lf 3342715)) (node (node (lf 3288703017) (lf 9298122870339612098590) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 9372062995410194464846) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 98312) (lf 140204444672183) (lf 140204444672183)) (lf 9297915697060171284496))) (node (node (node (lf 42334217805837) (lf 6641602569237720039448) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 8855419032465845207080) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 891801246435426318) (lf 67626341195803) (lf 67626341195803)) (node (lf 3514795) (lf 14093533204) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9371909855430677545006) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 1157555956453589018) (lf 17114587295) (lf 17114587295)) (node (lf 3457353) (lf 130853829984306) (lf 3457353) (lf 3457353))) (node (node (lf 1384489) (lf 7895963155152276619294) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 9298122885732774887482) (lf 14027432139) (lf 14027432139)) (node (lf 1144046262788341934) (lf 129754318774322) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 5829855753602429288464)) (node (node (lf 168228903354419) (lf 6862972514117985091624) (lf 168228903354419) (lf 168228903354419)) (node (lf 133055269994707) (lf 9298276037806919712880) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153058410315284696) (lf 16509747208) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 9371729694952907980816))) (node (node (node (lf 9346855575561) (lf 7822239225953552613400) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 7896017206044386557996) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 1318932) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408153) (lf 115458787917846) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569883) (lf 8043591149838238384156) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548465) (lf 9371900851529957670964) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 13556596769) (lf 2105553) (lf 2105553)) (node (lf 3424599) (lf 137452510462026) (lf 3424599) (lf 3424599))) (node (node (lf 11068316686594672508940) (lf 8043591150937750011934) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100949364644900102929432590) (lf 9298113886230101524552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 134153707462726) (lf 16443662515) (lf 16443662515)) (lf 6198808649475800924176)) (node (node (lf 103366442524850) (lf 7896017203845363302440) (lf 103366442524850) (lf 103366442524850)) (node (lf 52232641470487) (lf 1318920) (lf 52232641470487) (lf 52232641470487)) (node (lf 138005018534075) (lf 11140382732) (lf 138005018534075) (lf 138005018534075)) (lf 7896107262643771342864))) (node (node (node (lf 1237015) (lf 8855392002071987912728) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 9371909854331165917228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 1157522970835828758) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 115459056353306) (lf 3211559) (lf 3211559))) (node (node (lf 87421577519247) (lf 7527172387765978988572) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9150512902146787754038) (lf 47834058006599) (lf 47834058006599)) (node (lf 991273) (lf 891803996489564198) (lf 991273) (lf 991273)) (node (lf 3457393) (lf 7453250308979743342630) (lf 3457393) (lf 3457393))) (node (node (lf 131403519221903) (lf 8043618172535514284062) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 8043744298613848326220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135043461982863540) (lf 1108000967859552338) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6862900443329807499280)) (node (node (lf 135802102669463) (lf 8855274917277769089064) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 88521021014028) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 9529622542) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 6346382606463792283672)))) (node (node (node (node (lf 221199) (lf 9371657641756916432920) (lf 221199) (lf 221199)) (node (lf 8120639541) (lf 9150512894450206359592) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 88520215658510) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 7748380186566983991310) (lf 1056889) (lf 1056889))) (node (node (lf 119309428007063) (lf 6641584557038233780252) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 1157518573057687578) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 108863060230186) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 9150566931048665137180) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 1648386740367253582) (lf 945849391041364010) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3441021)) (node (node (lf 7583703057) (lf 9298140884738121613342) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 9298239993616737894484) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 163848) (lf 135805995245751) (lf 135805995245751)) (lf 7379472327789397770256))) (node (node (node (lf 43433863553039) (lf 8043555118842196099096) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232283) (lf 9150666016837537234984) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 945844441963970574) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326217) (lf 891806189405683732) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 9297933718055750565916) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9371927869829187059758) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 1157560354500165658) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 111063962566726) (lf 3457357) (lf 3457357))) (node (node (lf 11812544678) (lf 7600833264370896437278) (lf 11812544678) (lf 11812544678)) (node (lf 130306960629963) (lf 9298140900131284402234) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 141303620190258) (lf 1974385) (lf 1974385)) (lf 6641512492847125954576)) (node (node (lf 133602945179827) (lf 7822203205952626606120) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369429) (lf 10805583892) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 1125997771565187080) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7896017190651223769104))) (node (node (node (lf 82209907429036952849072136) (lf 9297978751853001097240) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610995) (lf 8043600165833586163756) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029675210) (lf 97867339808788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 135249997512726) (lf 3522841) (lf 3522841))) (node (node (lf 990895282853224602) (lf 7896026204447548293148) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 7896044233139708969014) (lf 1515681) (lf 1515681)) (node (lf 1982694) (lf 17248698450) (lf 1982694) (lf 1982694)) (node (lf 3375457) (lf 135254024044626) (lf 3375457) (lf 3375457))) (node (node (lf 103365905588394) (lf 7822239229252087496734) (lf 103365905588394) (lf 103365905588394)) (node (lf 131405666967751) (lf 9298122893429356281928) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 945866983227408458) (lf 16846315731) (lf 16846315731)) (lf 6862891436130552741904)) (node (node (lf 134153036562613) (lf 7527091329569755938856) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 111061479538696) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048782010) (lf 13556596748) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 7896134284241535614992))) (node (node (node (lf 47832447049751) (lf 9298122867041077215256) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 7600878309163263246382) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 1157536164975558678) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 135250265948186) (lf 3326247) (lf 3326247))) (node (node (lf 105014031999119) (lf 8855337961075482624028) (lf 105014031999119) (lf 105014031999119)) (node (lf 179226167328839) (lf 8043744286519220420662) (lf 179226167328839) (lf 179226167328839)) (node (lf 7583899689) (lf 1157540564095877158) (lf 7583899689) (lf 7583899689)) (node (lf 3277175) (lf 134156257640486) (lf 3277175) (lf 3277175))) (node (node (lf 105015105904783) (lf 9371783745845017919518) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 9372062994310682837068) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 17248977132) (lf 2023543) (lf 2023543)) (lf 8043492064049366286352)) (node (node (lf 135801968418967) (lf 7527172394363048755240) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 91270269943820) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975227999) (lf 7748308128972945932302) (lf 69826975227999) (lf 69826975227999)) (lf 7379400274593406222360)))) (node (node (node (node (lf 614427) (lf 6715371531134182948888) (lf 614427) (lf 614427)) (node (lf 12416639145) (lf 8043735271623384268840) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 1157509776159227918) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 945838390622994452) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 7822176177757792567324) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8855364992568851546158) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1157533966220705818) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 130853293113386) (lf 3506497) (lf 3506497))) (node (node (lf 100617059377319) (lf 9372062967922403770396) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860593524939) (lf 8855364999165921312826) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058063) (lf 1157555957527330858) (lf 132507192058063) (lf 132507192058063)) (lf 3359103)) (node (node (lf 16174686383) (lf 6641602578033813061672) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 9371927891819419615318) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372063017957968363702) (lf 11408850952) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9371720687753653223440))) (node (node (node (lf 113811198713999) (lf 7895990173451506008088) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949019) (lf 9372062974519473537064) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439131) (lf 1071945231530573838) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522833) (lf 1126015363751493652) (lf 3522833) (lf 3522833))) (node (node (lf 981886983952629915) (lf 7895990175650529263644) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 7527091336166825705524) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 11141390374) (lf 1826977) (lf 1826977)) (node (lf 3277139) (lf 16376184902) (lf 3277139) (lf 3277139))) (node (node (lf 1400875) (lf 6862972508620426952734) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 909835987185123398) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 7526956208386795044880)) (node (node (lf 133053390684339) (lf 9150368779262130241576) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564368595) (lf 137449759055994) (lf 14564368595) (lf 14564368595)) (node (lf 68727731871803) (lf 765690004797243404) (lf 68727731871803) (lf 68727731871803)) (lf 7822239221555506102288))) (node (node (node (lf 936845490254913678) (lf 7822320290746845429784) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 102816351084699) (lf 9371846803936382615596) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 137449758998548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473693) (lf 1098971777633435670) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870935) (lf 7527109337371195686940) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 9297996782744185028662) (lf 2105505) (lf 2105505)) (node (lf 16577781959) (lf 2105588) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 16510713974) (lf 3490145) (lf 3490145))) (node (node (lf 1433647) (lf 9150404802561591132190) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 9371927884122838220872) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 141303620386890) (lf 139104933028083) (lf 139104933028083)) (lf 7895909104260166680592)) (node (node (lf 65424633258023) (lf 8043600163634562908200) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 17248976904) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711438235534573628) (lf 1998860) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 8855391997673941401616))) (node (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9150404811357684154414) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 141303083089942) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1098971777901871130) (lf 3506477) (lf 3506477))) (node (node (lf 8191210140627843104910) (lf 9371864809538799108124) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023109831) (lf 9371909859828724056118) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057627309) (lf 1157555957258895398) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424633) (lf 134156257673258) (lf 3424633) (lf 3424633))) (node (node (lf 7010555477762724118670) (lf 7896134291938117009438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 9150548944137946316878) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 141304023318650) (lf 69826975031351) (lf 69826975031351)) (lf 6641584550441164013584)) (node (node (lf 135801968320663) (lf 8043681228427855724584) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 108862456250380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578889967) (lf 8781343811501069385742) (lf 140204578889967) (lf 140204578889967)) (lf 8855139800492854706200))))))
set_option maxRecDepth 524288 in
private def p28070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c7e2c2df05ba01827e1c0d901793f0630e861b0ba2114c3114f6b8cee3dac17a4fbf83ba3cfa7dec6210c3a140a45bc1a1027922ae455827904ea22da455c8ab050223aa7d3cfa701a9169625e861b0b493eee16584bd01fd3ed620c8fb49f4712d47d183bc9f6f12d47db85f89f7312d47be8fb79f3e1b5a7dac38705f20c527d9c19b023e04ea7d8c037006a2012628c54b09ad151e3108546989f314462782e09f5f0c6c1b6483d901a00cc41e46998d320b027d6c07710993eae18d833c9f433e8416045a58a5e0dca2d0c5a109aa16927d4c555037d1b8e31886e28dff18ac37f4fa7896a196c38a86d88cf71c5433d4fa5821e121c06b4fa38db21b1e38a86c68dbf18bc36f84b4841f083c2bf82c11efa3e8634b8f9f8e421c7a7cec31b08b1191638486449f373b642198ece8d131c543444f9983920b0434487150d313e5e21285b499cb095c0f8855903812fd65fa8bf305c1338e6718ce505c13e56088809b09960b82345c0d503921974380868a9f27154426b4f9189c6135a7c7c28d03420b8262acc5318aa0b827c6c10d0222200a7c5cce719d20b827c4c3a517e32fc4322409b8222026a07dc10d055e03ea7c3cbf10cdd3e1626d84d69f07184c24a85fc9f03136426b468f8e421a3a7bfc26102953df630985fc9ef71c5432d46bd8d7a1c2e37a870a9ef3155426b4f778ce6191e37486469eb310d47b44f4585ba0b4c0ae4d15899e0b7c16e805c93cb188430f89f113ca13cc4f746258aa63d12311c6250ab2188c26b4bcb97960bca583c6d50d55188e3118c8e8c4f19dc1d286270d85188e31285590c3a186c2e982610c46007400f8d148c473ddc58384db09b2189430e861b0ab2174c13085d10856132c25e844f07f23d647bc8f7b07a20e9435d86230cde1a9408c82f51edf188430f8f6e9ef700746904f798c42186c0af8533067e0d947b48d2102c231227acc61d0c3618942ac85d1089e174c1308f589eef2c1c26d8ccc9ee7189c33b4f6d8cee0bdc7b5c6270d59189658381150c42187c30e861b098a12f4312855109b217442e98f450a5a16742cf842b0466116419f83cd03b20d7c7b581b31e9a1a046a286230d4a0bda7b5cd2d1eae349a312c2cb160e188430e861b05a63dac312852d0a6613540af85d30466099c0a285051e7e077c6bd4f4182622f8a79fcf41023918967b582cb160e188430e861b05a618942ea85d10466099c26a852f02be05e479f8f3d83be3cf45ef4bcb8d561b5433a4625867e3dac08a82cb05b2080c58386210c3a2f2c227836506be0c6c2818d490c4a3cfe65b801718911896310861d0c36077c7b686230d0206cc11985d309aa152c297815f023a19d431286ab05ee0f446b64bcb867e3dac08a82cb05b2080c583861d0c36131425e84590aae174c11984d709b62f2c64f801f1a812f2e7b98cb703be3cfc179830d17953cfe79f86a49ee73dcc00f8d609eeb140c6bd4f7397be077c34086231edb19bc352811b05e62c26310861f09ee13e45844f6b960e187430d8d3b193634dc2a585d11eda3dac00f8d2a9ed70cfc215844f06be3dac6964f7199660bda7b6cb070c3a186c69b854b0ba210ac30f856d1a76188426584bd0a5a14cc26d815f1a4e3db42278d2d07f20f441d286bb0c4619bc352811905ea3dbe27b84f917413db626284bd078e11627b5cd271ed30f447abc2f71e6f0e94659c6a517e31c2435d4b078c3a186c5f885d50ba2152c2a885570ab235b41198b070d8218943428d371b122f7e0ef81b2960f2c1c69b81df1b112c1e6c082cb022a0b641018d89160e0e947ab8d5f086632ca583c2d3022a131416f8bdf06460c9406b8b071e6e32ca583c61f0c362c0c2bc8b069e6f188430f82dd05960e7479b85791612236c28880a514fe257c02081849e6f186c1748af497bf323c08a82d905ba04ec6af8bdf086604c44ef4bf197e23cdc26b854b0ab234da7b3c55909ad3d6600e8d189e6f187430d84d50ba63cdc130862105ba0b4c0ab85051956098400e8cc29e730f446a84f3797e234dc26a8f3897e32fc4215861f0c3a186c0d68f5909aa174c1198f651e6e35b2576c5150a222bb27b2c4d50c3e18747b283a3076a15b466f4b0d89ce2c327b2c4d50c3e187430d86bb0d82188c31286a50d0a06cc0d881d903be070c2b78d8909be16846a883cd1ec70bd41868bde9ec3077c7afc3d11e993d2e0d88f4b07453d7636a86c08d7f1ba435f4f5997e2135c2a58f589eb7188430f861b16222c242878aee9eb3131425e84591eaf188430e8f4f1aed3d562878aea9ea7188430e8f4e9ea3188430e8d751e9f0cd42814f4d874a06cc7a5c6c10daa1a127a4c16702393d1e6c283431aa53d1630f861b05b20b2c2ce859f07e208025f8c44f17e13d0e08d8f418cde3cfe311868103653cf608e8f190d013cee0ee8c8697e32fc466a4f398c3e187479bc2d905a63cd60e7856e97e3007c00a8bf08d071ba43414f33803a32ba798c57f15753cbe2be8b8e9e5b188430f861b147e28dc28889be9e57132c16f82d907de3ca604e80869e4f0f1c2b64f258c4619bc08c4f238e121a92790ccaf1aba10cc6b44f1f971614445c24f1d8b3a07dc1fd4f1b87de0eca78cc7090cdd3c5e1a182f69e2b188430d81750a5d3c4e30f861d0c361684788c1b50add3c3e6b4816319ed) (q (ReplayFast.packedGroup 6 0x2d22820c61d14563dbc5ab503f9a9a320469a83d7047a078456b503d8c3e186c7f58b8ea0772e0c2888b7c9e633cc481d857b0af229ea81dc61b0c3e3cc4586857d155d40e6077804aa06f18a455d84f51fc2270a81ac2e9076140ce6c281631a0d40c67b6811ca05f012c05c8bae962318a426a861f0c362aec5528343186213d458889c2a05b13cc514502b83be34b2814c4d5099612f41d980c301de1002813cd891fb635c25cecb9d0b7a2e7a5d7c4d505be131416c82d30596070410480ef175d40967ed8d5e975f036405d4b63975e28e427c8b62a047133c2658314a04333ec6bd81df1a612b7e30e8b0d15b216ec56f501f87a234b2520c5c10b7e290280ec4d505b20b2c0e080c301de082280dc61f0c3618a427584e7147d40667ed8d7697132c8c5c585bd1711405e0108cd4a02b0b7416c82d30596338a591c61d0c362c7459285bb16452ade0ab85049293186c5208ab70b7e2a3a3d6c50f0f5a00d44a45013899e12f480683708a2714542898628a02332bc21b8d86a01f32bc1208d868f57403c3bb80390f55403e01a8037128d260e310861b130a260c2888940a01b133c25e900909b60db2805ca91169214445a150098c42186c16e82cb0a6614b426e817ea00b041c032821901293fb60018191005240027dec29318b93ebe250860e9e6329fc7988aaa9f2b030c1d984a90201325e1c28fae871b0e3423c84d2890f121c62ec10f01b130262aa83b297f30a0c2f04beb883212941c384d2976b138c26d8184865b0df41964bb1820e09fc01480d497333dac08d4b7582e6052a335c66b1761290630e861b0c3e2ed431482dd05b204f427a8a4091db01942388ff6914f11441fc463d8dc218f202ac197070601523f3c4751fda2e642f1450b914e186c26784c505be0b7416980d911da2dd428580610fcd24761f780828a17188430e850a91db187c30e82d905a6247447648a785ba0b4c4538156978b0ed42b64bc388ea0a0c2f180d117331c6c330c6e10cc12d962a484d6914f229c16984c505be036430f861d05b222e45b284e309ae153c4764b6585ba0b641658b650a9e097c26b80bb0382052c26f84db041203bc0c24b658c3e187416c82d311db073c1748574914f187c30e82dd05b20b4c16588ed173209ac2a784d709c615b409a8bc50c76131416982df01ae18a430f861b16ca229a5d9c50519f52e662a584d70c52188c2a5861f1732131416982df01ae186c16e82d90596138c5888bf918aa03144534b999732188c2a58f9119252e665cc8fbd19552e6616582d311da09ac48ec54f0c3e1874174856c91db131416982df01ae186c5cc8bc317662fac26a814b181231746478893923a246c47680af1125317616f8fbb00820b94182491d923a25dc0528b389813131416982df01ae188430e850316ca187430d8921123623b42df8d7e97d72e6430f861d029215b45e2c2e911712f0e30e861b0a96174a5d9c4c5097a3f6c22d4b9985a60b740ab863b19b108ee5cc823b047e0904686423b9a4608ec69e4bb18c3a186c2ea466b8c3a186c26284bd08ba11642ab85d28c6318c43354b99992e32ec11e8c9a96cb32ac60480c518b9229e48f84f5114d27d6314861f0c362d0427a89f4923b02a4051899891730b74169887d9f7a05723f3c7e70ece00bc3cf47e7805600b445c46298c42186c26282df05a618a406c891c8e270b4c26282df01b118a630d8621099e0b7c16e82d905a60b2c314806f00c23e543f3887d0e262dd40158bc3011a2faa285c50b181128ee16c82cb04021384102462b8c561b241de47138c42186c17282e916ca2e645d88bc48c53187430d862117660a0c23a8611147618a438985e2978b186c31084cf05ba0b7c03087e709960b6404e8bc5000621f25d8c6210c36132c16f82d900ca027443e4a3b8c361884083861f1762133c16f82dd0c9e401443e84150436024c03087e700023fe451d50078a9215b2802c4cb05be0b6404e4217842e041c20a806301213fde0848ff69fb7187c30e8fda8d370b04049869b0ca31c0432850038d360b02800c109012a0164365c6510e0218e2317c62f0d953ffe0b28cfe8d1b1c8434646558dc219527feccf11a22058c6a64ffb952e2a941778aae9fdb0a0c06a4feb8c42186c7f584f31fd93fae310861b1fd62d927fcc2dd05b204f231dc6210c3a1412316c62d0c75199639086649fb33f643644ff7812a196c06a4ff58b063fce3408ff18e121bca63fcc7f1a620b6416582051af607845864fef8c3e186c16c82cb0402080c2a484df07ee16726b2c11b0ce61a0c0d74d499a9235941e88d7a9fdb13e451d4feb89ea281a79dcd3b1e76341a5bbc185029518fe318863e96eb186c30f8b770c422dd416e82d909ea04f4507468b820e1a2a0e4c1c90d12193a7f4c1df1619196e32d87150c9d1bbe31686ee9fcf138c7f2c13d02553f8e310861d09c614146bd81e319f51abe37886ae9fc30b7416c81349fbf10dc6ac4fdd8e2a1c4a7edc54d1e4d3f6638087168caf18c432b4b1185ba0b6426b84e302692c3630d861f162218845864fd784be06ea7eac2d30596188c1354fc18aae3f027e9c55904c607027e8cd1b1aea058c67d4fcf9aaa0d0c6c34fcd847a3d327e5c26301751c1e26d83088cdb03bc05e400b8232002c319c66d0e0e18ca7e4c0451f8f) (ReplayFast.packedGroup 6 0x35346c28d6913c20f445168a298af628a47b78b54978b0b7c26584c5097a0b4c1fc840108a203bc7e14ba385ba0b64584c13d024d26be45384e109c62b6c4e990170c36133c26584bd05ba0b2c6268c41030631241b98c310bea0c942288c3907f20f4479885131705229e4a48adb13a6405c30f861b05ba0b2c0c088a709be26bc6268c41184e31240b185f50c52139c55d49af89be0d848178324914f0b7416589d303022b6c4a49017114e308c7f09023135e07640fb859b164a2c2466d8ccd1372188430d8b2d16560cfc1778ffb0a1e2a4a596cc6b07a633da595c11d0cea19dc36a86950d561bac179851909e613dc79649b98c42187c4dc4b09a0463f847fe904b1e1e336c0b1851318d60f4c17b8a2d20821a942dd8ab78e121aec1d249af89aa187c30d84cb097a16844d783fb08a22a2e81a8322938313d427b8a949377187430d89c3138216ec4dd49bd957226f427c8a92914f0b7416589d303022b6c80b82df099e0b64453820915162ab6077806100852a2e30d84cf099612f46268c41184e31241b98c3102c617d4192845118720fe41e88aae914f0b7416589d303022b6c80b86210c3a186c26584bd1516229c4d7840116122adc7988d53190e2c946b883d3155e2aa4556850f0b763d5a592c4d508a20eca55bc4bd0996100426a861f0c3a186c8198ffd0a26058c2fa8c6b156e0f5c17b8b830d4a0c6c38483b30d763c3c6818bc507412c2625e84cb0802188430e8d4d19fe361464083d703c62c3457c8afd0b762bdc2288d69074a1aec38486a50cde0bd427b811a914f133c26584bd1882309c624837302c63cc445383249517132c25e8c4d209636347988401135f03bc82e494995b6274c80b82df099e0b7416c82cb1292138c26f8181040626bc5848a8585960b641018c41184e312461689eb8bea3fa24d7c4df09c6132c25e8c4d209636341b08f31064a40e422883fc92930b4c165826915b6274c80b861b05b226bc2709019129204941029047188231246168b250bea08f45474949a02e274c56d82d3059609a44d7901909c2132c25e8a8b1746252465583f915122a1409089eb0bea27d4516823d203e349a4f5c4cb097a0fe4310861f1aa634ec6b88c87047a0f4c59689eb09ea2caa542c4cb097a0fe47988f751aa635c464383d31509252616e82cb030625246244ba3a02e274c56d82d3059609a44d790191516138431084cb097a2c9465583f915122e8c2fa85111aa634ec6b88c87047a0f4c5954ba389c2188430e8f4f18fd2c9626784bd06e630b411e8b1e9517138426584bd188240fc65583f9151303bc0444a2d8c3e186c3148ba309ea28b24d7d01713a60b4c165826905ba060480c86210c3e2c947ba8a8b151213d47f089ae9eeb08f4310861d1e9e34c24a4c4cb097a17d479888a712913d4607780c2995711448144adb93a6405c16982cb04da3f4456d8f5120d232ac12084d50c42187c7ba81c1024a048c5458a8909ea26ba7bac4e11ee932ae310861d1e9e32aa834c4e109c6135430f84cb097a35346c2900f204607040f98123080232044fa89e507ae2aac27a8b2c9ea32b6c7e884e105a60b2c13689d30c3608ec7a88f3320c617d4547812113e9418e00e8cb69ea33f442708adb04760b4c165826d202e3d447bacb1f0c42187483185f50a222cf42dd8b3306363dd2831c61f0c3618a42738b409ea3274c7a89016a07f361426584bd080240fa56dd019202d2aae310861f099612f459d857b0af22b6c59581f3080126e655589b909ea2aa24f7c6210c3e2cec2bd8adb024613bc4f750198c4218747a78d7e9fa30b4c165826d13a6188430f82dd05b2060480c8fd10482323a7e8cb2515162a2427a8135135d2c964e99017156e0cd47e84b1f8a26188430d8b1f0a222c9280cc01d19752c261b08ae380c2011a570c4d503812ade310861d0a063f42539c2cb05b2080c310861d0c362a3c5468a730b762a1c18d85032041274e66184dd09b2405c6118365064a274c55b8baf01723f224f0c6210c3e27845848ae109ea2b8a55bc365064a131425e845b0c42187416e82d3156e40624e9c365064a137426d84d905a60b2c134906308a2411c4e98c6b1a16341c6788ced03c241a24e9c4dd09b2136c16582d9040631bc4e9906b1aaa08f4693506b89b210ac310861b0a66057c313906989b2136c26584bd07f2137416582d90406187458689d3047a16f469d8d2d07a22bf2313cd8d1a7a35cc0ef83d10c4e0472831c4dd0596136416c820305a609a411d89d320c6419e00e8c92a0cb06c40e1856f1a05274e26e86210c3e2b6c56e84f51fc2274a831c4db09b213747f0902313ca04c45f181df198d31be79d81df03c631ba830cd8d1e7a34f24f1c4e914052786310861f13c2278c27989d4a0bf136c8115017a02e417a81ed023207a2a4282fc6210c3a0b741698ab71a35417616f84cb05b2416e04e8080a0b32be482bc9dd09ea2bea82acd611a82186c26584bd207231dc20083d7155d414e26784cb097a0b64165836b207210041048f30a07b40f42888a15171a13e45a150519e263602827ca15142e13cc4fc4a3f8c3e186c7f58a3ea09b2b6c2738adca097361c0b18d0aa09317d428d504781de1314169904598ba02ea798c61f0c363cc2548c6210c3e2a8454f84f31521410e5c7862909e6))) (q (q (ReplayFast.packedGroup 6 0x52c1b2825f098a12f422e8fe1187a187c51f8d310b76278c4d74d318c3e319e64789e389ce13ac4f14c3d9976007c6b14b9d89f22e325b4cf1f153928ee30e861b173a2ca2389cf5318790bc63798c231eea28ec5b482f119e2349c6a2871301de319a389cd451aaa349c310861f098a12f416982cb04d6116c6638c9e85e328ec5b486210c3e187430d82f101de3c942d081d90e263f1c05d8043046605140af850519f63cfc6984f2581de1364310861d079a2ab40af8713017605142828fc7008a0cfc696ccfb202e35d2633c713017602f4119842b1ec90bc651d84d90c42187c30d84c5097a0b4c165826b08b6052c0af8c6703b216841e690151a5a33fc6768cf7192610d411f83a516662cd459c86bb09e6143c38486a505e134b67928d3519363fa46964f259e4a405c19f8343064a35646518fe9886a3fa280bc2f70d4e1aac37a86d50dca19d428c84eb02313c96310861f195e35a411f8435074a2ccc59a86bb09ea3c92647c6210c3e2d6c5d384f9145d319e16982cb04d6052c0af84bd098a116c310861f18ce323c6768cf71926331e21a823f166633062738b34991f135430f861d023a19d436a86c1191e326c696843507460ed42b68d36991f3cfc11f8c8e98cf0b4c165826b0296057c26a861f0c3a342c69e901702392da630f861b099612f45b44a3b8c3e186c6338cf11a4e330451d8fe1204616844f083f103ba31ca660cd551a4e0b4c165826b2076327a633c61f0c3640947f09023147616841f889e118ce33025d9c145176526f6310861f1379319e66381dd18cd28ee26c84cf097a166c51d8b2501de0dac7e4502589b2187c30d82d3059609ac0a5815f204a16840ec9029182a40fc8118fe1023a19d436a86ab147e274c28784e905e5305665d8011182940a616982cb04d6361c69a903b195d409616982cb04d6166c1f890252052342c81fcced2076324a814c2cb05a609ac8148cc703ba318c81dc23f2067187c7f0902313ca274c27b902f89ea2c5a814cd3d03ba322a812c2d3059609ac310861f204a342c6768c93047e4132812c3cd0296057c08e86750daa1aac17a830b1fc227827bacf7509c9407e16582d9040618746c38cff1b0a34d46b481df07a22c3457e85bd203316ec7a650178cde1c2434081af038615bc6c549eb85960b641018d4d1aaa354c67889eb1a4d3ff635385f50dea1b9428d4feb9b1a341c69d8feb196d3fee0ef8feb847e3cfa7e8cd8507ae32027bac2cb18461bcc169817902963fac1354c7f98fe3f446a94c7f9eea31fa7f5c2cb05b2080c7f09023184e2ab616f84cf05ba2ab27f4c3a50d761c24352866f05ee0bd428984f102313d1e2158431064a30d2514c62114513cee2888b8c96c7188430d903b153528a679f8aed1619229e0af8f3e8de7330c37988a7145213845b14a2985ba0b2c45384e109b2060426f861b09aa187437985d30ba2187c26784cb097a0b4c133845508a60dac514903916d328ec1fd85a09453008461a48a78de6229c5148b689e672bac2bd8b7e9743188430f8ba10af62be2514c4e3099612f479d83f90c36135430e85d304c6137430f90231e663d1c7f48125024228fc4f0857f14513fa62718ba303e6048c7e18f751fa335141ea8c729f8728fc4dc851117893dd61e883d718f52f163108bc49e8f186c26a861d0ba6098c8314f3b8c36135430e85d1089e00848124b0985be12f416e82d90596012c07e81f316113cb61d38c6f8ada36025b4c8a709c6137430d84d50c3a1bcc2e8842b0ba608cc26784bd05a60b2c13384550172114c1b58fc9099612f41fc84cf06d6187c30d8c49188230c46168c3518720d0c1e88b7f17062c462bd8f4c914f186c26a861d0de617442e988a716222da46378b638c36135430e8b630ba53c3e26a82df097a0b2c02580fd07de346e1d782e7060531be16e82cb03020b64169820304ce02e40258fe105f60bfc5448c2795b627825b4c61b09aa18742e985d108562c445b48b6305ba0b2c0c08621099e12f416c82d30406099c22a836b20722b6c5868aed20a629dc7a38d6096d308cc16c82cb19fe36143118fc104c635a41018d3503be3d341e683d515123202588c61b09aa18742e98b1116c7098c311906696773f6c6814b1189b6186c26a861d0ba2174c26584bd05b20b4c165820304ce02e422990231fc20fe44f0808915b731bc6358f3b03c233b2453c61b09aa187437985d10856174c11982dd05b20b2c0bf8c271892188c7e0845504c630e461a9013201a080c6168c4103be3d340b18b110af23d6a379d0170de6229a4e9ca3f0c42187c4d785bd13ca2cec27c8b14935f188430f861d16c52526310861d022e144451c85bb145d229e310861d1e9e346a379c9d3202e132c25e8adb1292229c27184e1135e07640f9812308022c9481190190de63cb451f85bb0bea2da48204c7f9ae20f4c64346f3897a132c2008d4d1b0a35a451f83d1208216ec1d286bb0e121a9437982f509da16025e2ca271ede2d4a4d7c8a709c2138c56d89d3202e26bc8118ba302422f145928a89203231fc787842b1e5b3cb451f85f516d335c464383d31aa528fe30f861b0c523fac51f84f716d13cb63108a2d0bea354c6b883a50d761c2435282f705ea143c7b78a269e1f0b7c26282d3064a01047e14cab8b8e1af41d24c7f8c3e) (ReplayFast.packedGroup 6 0x77c4f08f5b05fa15e47aa8af89517137c16582d90406136c67f8d3503be2eba50bcfe109be0b2c16c820309b6131425e8457142e2ddc6c28d0715162a2407782ff1f912dde50b8ae1098a12f422b84df05960b6410184db1292342c6c38d3d03be2a2c4f082fd151125262fa894895c3137c16582d9040628fc58682fd15122b6a4a4ccff1a6a35a46ae81df1291285e26284bd08ae137c30f82d3059609ac50b8d8d1a7632dc5b08677047e2cd427a89ec942f0b4c165826b098a12f422b84df05b2080c50b8d0b197635cc6b18d3d0866077c4ef4a1789be0b2c16c820316c2285c5708a34964b0bc426f86f309aa131425e82d905962c945af8b7708ba2ea45d38c4d1a163f841b08321175a3cac64581e3175f0b944f04ba9964a131425e86f305e22ddc22e8b5f09be135416c82cb18920d841908bad05be12f41658f2b01fa3f225d3cba905ba0b642fa813520352dde26d82dd0596097c5d38b7697531bcc1788b2516be137c26d84d5098a12f416c82cb18822e9c22e836106422ea45d6c20907de2eb25d4c2f109aa3cac5d482fd175b0ba41d74ba789be097c5d74b5f89be136c26284bd05ba0b2c22d825f02962ebc0c24b2585e2137c26d86f309aa0b641658ba7164a0ecc17e83ef041207047f08bad1a1636345af8c8a975b0bc426a83b305fa0fbc5d484df05b20b2c10482ff0de62eb46248c871e1e27840a28fe2975b17d451f4ba985e2137c16c82cb0412136c67f8d8519023f845afc1e313c12c9637982f109b6137c5d3861f0c362c9419282fb06c231346208c491872307c2fa84350c522eb42798b5e964b0b7416c82d30596338c37982f109b6137c5d38b2519c12e9e16e82cb04be052c80e8184964b2c945b085f51fc228d25b0cb471fbe329a5a3c4350862328a592c2f1160b136c66d49df8c42187c5818b0109ea277a51ac61f0c3618a45d684f514692b86310861f0afe15ec5cd8ba714620bf427b8b5c950b2a146264adf95be290450b4a8b85960b641018adb161a12f426583fd0c3e2a2c6c68d7319160f545d08afb09ea3f844ee4a8b961a18842fa8d3b1ae235842188a17160208cc2888f3e942f18745868adf0b7a2c124a4cb0d0c3e18742188b05160616f42bc8f4c8cef188430e8629175216f459942f18de6135430f861d0c360bc42e985d104660984132842b0c4633b46498677089e33dc83286b389aa187c30e86850daa1b041d183b50ada340a33bc01f19e90bc666686f305e2308c61e894904be2b842cd81f703b2052c0af90231fc2052426c86771a16361c645811d142e19d41e986d51ae61acc5928c091ac610ac7e78a8a8cef1bcc1788c23187a252412f8ae10b3619dc6334a8b86320c9c45c467784be2b842cd90231fc2052c26c861d099e12f451f8d2d2066274c2de850f13c60dac02086770185278e50c84f7168d25264a48ccc9377135454549af8c3e26ea4a4c9491829146617b85190dca1a9a4a4c2f10de6308c4a48c3d05be131425e82cb135e117463b89e30b360fc41d38ae101fa2d8430f84d50c3a15b46bb4b618c42187428185050636051402549e38c3e186c16f84bd059616840fb80fd1a5a19de33b86eb9ea633ea33bd0231fc2186c30f85a103b218846ba815f023a19dc34a86eb13c614641778a0109de2d824f1c61f13c535d60a388b90636012a696d0231fc2188430e8a3f142e41047e185bd176640ca63bc6f305e2308c4d78c3d1292136426a861f0c3a3cb4633cc230de60bc461e84d909aa41448118fe10c3e2d664f189d29657187c4f18bc4935f252426a83b1135e0ba419149af929230f4604859b15c20f348118fe109b2188430e8b2b02be05142828d7519f6405c51f850f135e323a595c4cf187a136425e836b05960b7c4a48c0907e203f402549498c3e131425e845b129235546a28c9f086a3f848118c66929312f4262845b187a252460a4a17947e187c30d85a1178a0764288850f206125268118fe109b2188430e84cb097a285c1e6859b07f62b844a4815f028a14145958d2d147e2d641a1850f1ab2328c21a8c8e96b332bc00f8d5c96570b7c26582d9064a010482d49498c3e2cac4a489bb937627044de4949947e27842888949191e33dc21a8c92965732bc0088c0c944b0b7c26784bd05ba0dac5714a17a0463f8426c861f0c3616840ec81f7142e0c9419f8a25029628ec0af8b2d165e40cc4e98a4109e63fa2512c61b0c3e16840fb81d909b228945968ffd1656057c597811d0cee1a543758b3189d21462595cb2b1662323c2888a3e966328fc28889af8b7626ba512c61b0c3e16840ec84d90c4218745988a251f86057c0a28505206233ea512cd69195e10d47b78a24942f0b2c25e82df01fa133c1b58b59165a3ff4805815f18ee047433b86950dd6187c597851909e613dc50b500b899e12f41b5804a96f7188430d900a96b32cc48208a3f1ede16ec5124b518c3a186c5c08b830b762dea598c61d0c362d645a885bb16ad2cbe5e5811c9477187430d8a3b14822cc42dd8b2e98ef0d0c6ac83d318ed3ff66b483d319011bd67fe82f68dcb1bd43724b698c42186c6c28d611ae20d0c2188b689ecb3d947e78d62a04b323c5ae8fe989ee28c27baccf71eb2324a7b2cd8d1ae632ec6b18f2588663da2698cb0d0a1e2be261ec4e50c42186c0bc905f0a66)) (q (ReplayFast.packedGroup 6 0x15ec80c45fd81d213545928c15099612f407484e107f2133c178803109ba0dcc310861d098a097c22d8325144a1c7c2fe81450a0a352443e8d7e8bfb132c25e83f90c3a186c2fe8aa515462a742dd89bc8e3f12f4262845b09960fe4310861f0c36057c2fe89bd16c22e1c5c28b8b0af214446c245fd96c621f46c340e981d20bc401882cb05ba13640c290231fc218440748fe120460bc426c85fd02ce336a308c61f137d17f601882cb05ba061425e84cf06e6188430f8cff15362dec51f8195073f14445ce41958c42187c82740e989ca0e7c16582d90406132c25e83f905e200c426a861d0c360b74074817f201a40240ca85d30f5226f4491823502c23cc4539823d1a7508d66138d2083b7188430f9058832b135430e861b05a60b2c134826708aa1742074c50d073e0b2c16c820309aa187430d86110f52248c074814b0ba614a44de90231fc228fc4f089d30afe12541518bbd1aa634ec2fe81db0e3e1c8434b89e305de279c11a85bd0582065450249e78c3e40bc4f249e393a6187c30e89e30b7a27064f384f5164126f66aa8baf1b1903a63d48923073e03a41328fd4924730b468340e98f5229ec0378a310a1a0e7c16582d90406188430e861105a609ac04f90231fc228fc4f0857f092a0a8c5de8d8d0bfa1ca4370866901d2248c4d7c1451879248e30f89bd135e270405c89228f53408c3d44a7b94620e7c16582d90406132c25e83f905e200c416f8adb020231fc178803105be133c16e8a7b12b214a4575803500ba1f02518c2f10062188430d84cf097a057c299814713ff2ddc1b649df8c3e27fa3d4cfe1099612f41fc8b2a873f0e7c26c89df1fc228c43d44a9b99e20d2c67f4a31999a0bc41a58cda8f530bc4633803105960b740c284bd099e0dcc509405f80620b7c26782dd1536251401a805f0f51277e178803105960b741cf84d9030a12f42678373098a30540a5825f08b60c945128a310b363f844ef8a1294630bc41cf84d9097a133c0188373098a305416582dd030a052c12f845b064a289426a861f0c3616847898a3103ee2a7c54e8b611b152a7e54f8d4d02ce33c254fcb2d02ce3ff2512cc1b144a3532509c6210c3e2a7c55084f51369277e25e84c508b6133c01883730c42186c4ef8cf119fe33dc685834b168e3c7a4efc4bd099e00c41b981671a9a3c846ae89df068a045c5094a31897a133c01883730c3e186c2d081f71462306c5b14a3185be00c47dd8caf1e42320406e898a873f0e7c51884e505e2341c690816105ba0b2c018817f0c3e417c7f089bf937a27044df84f3136128c61cf8d5305e200c426784c5097a0b741658c151b1a28c41b981850296097c22d832516d128c61cf8c151b1a341c30f905f1fc22d6460a8d8d1ae2187c26284bd04be116c65b8f41086a27fe6478a3109e627fa578c25f038121f630e861b098a12f45c18b8116a216f422d825f16350e7e26584bd07f20bc401882dd059621f40bf8af118ce318c79881d9097a133c178803106e61354310861f0c3a186c54d8aa9155e143c67f8d4d1ad204741a286751aba1b5419286c108560e7c1da8c6e98cf319c0b081671a3d319e7ff8ce898c7188430e8c23187b14146a44c2d99e20f4467b4c279a320f446884c2385ba0b4c0ab4c1b868e0d2c6a04c1589aa187430d8c0984c2174a5aac1e318f63d646314b5399e2078c639487d85ba0bc401882cb10fa0614578c4cb097a0fe482f8b5316aa2bc251ec5bd14792bc616e82d9026a2bc25a9c2dd05b204d45a98b5599ae0f446664b538c42187c5a98b5509ea27f25e2cc5d01812ebe1e88d72975b342c0f18c8a975335341e88d6895e3187c5e28f6f20592a564bc8a9500661f4243ec87d028d28961a28d5c90fb12f417880310c42186c26786f385ba0b4c272853315e20db2178c4d50c3a186c379887d0ba617441328a25183e0bc4227801f18690bc6379887d0c36135430e85d304c22894616826505e2138462484e318620b7c7dd85d1085608cc26584bd07f230e41e88f4d03b207840448c1a944b186c26a861d10fa174417884e309ba1bcc0b98ba9089e28925d4c2f10c36135430e887d0ba61bcc2e884bd04ca131422c817316ee051a5d3cd851a9a34d47af8d6896ef0b741698af19ea6057243ec87d05a60b2c37982f1184605cc0a5826b09c20b645788b09955a0812578c2f118461bcc0b98ba290fb308c17884e309ba1bcc26784bd05ba0b4c0b981470296097c584836b15e20c6c43e4af1899e0bc426e84bd09c61bcc0b9814b04be2c241b589bb05e21bcc26a84c5097a2bc422d825f164b052c09281c095e30bc427084e3099612f41fc84dd0c36133c5788c4d186231041b98c4918723d1c2fa83d1173d2bc617884bd0de60b7c16581730296097c5d181f301fa3f1c02142f18de6135430e861b05e2174c2e8826104ca188c50b8b3b0d6710ac3598cf6942f33b411984d50c3e187483242f185e2137c26d84d5098a12f416c82cb164a080c5428fe1142e2b841d783b305ce0c0c578836115121172578c2cb05b2080c6134ae189be0b2c16c820305fa0fbc6134a179fc2137c16582d90406136c310861d098a12f450b8361064a0c8422d8ae116ee36346c28d071a762e9c56d8a290b7a2c2c2878af0974f03bc7e44b7789be0b2c16c82030c422a2c2fa8d0b1a7a) (ReplayFast.packedGroup 6 0x14341cd84d50c3e131425e8b2b076615e422e83171a2a1e34177837908120d341ec86b90de21b423c6c979006a1f420cac621032a1e3427c84f516851e36310861f171a13dc5a245fd947e132c25e82d905961004104878d165503a602f82f10062188430f861b05be03a42fe84db09be341c6c281670c220bec50983471ac2048468a8fbb0f5a26ba498c121144a284a2fec7a900be17f459d47d78262046a2fec0e90bfa0bc40b3805f1fb636022fec05f0736136481340e981d217f43eb857705b20b2c104805f07de051c26a89311a351f5e3eb8f309263136c1788031099e12f45bb83708243114419240e98aee052c178803105be0b6416585fd09b624c410189e319fe144c07489bf0242099417e8fbb1926260c06e808918d503a626d8cff05f6252c07449e38aee0b2c16c820309b6017c17884d502ce2b8469a83af03be0b9c4f049318bfa136c2bb82f1182a24c467f8d0b137e17d417d8a3e926317f41788167160922e602f84d50c3a186c37bc44f0ba11ba637486f68e1b1ba438645fd8bfa051a3d7cc9711711e362bf89e08de70b9c1d746b3926200cc3c645fd85e2133c01884bd0c42186c2bb86f283b704c45cc405f83b6017c2718fe083b71ebc2fe82f100be138c26d86b318ce00c416582dd030a137c0ed861114260d1c6b089c385ca0c820edc7af0bfa0bc402f84e309b61acc63381db00620b2c16e81850c3e186c4dc89af0c42187c2bc850f157126e630f861b154a15e455049af8c522aec27a89c28f5f0bc402f84e309b61acc633803105960b740c282fb0c211ace02f84e305ba0b6409a82f10062017c27182cb05ba136c0c2814b09aa187430d89b90f5e17441328fd50d651ebe02f84df0596138c16c89b9040626bc3d782f100620b7426d8185029608cc0ed83cd05be132c4df8f311a0e34ec79f8f2915b526fe30f861b0a26059c6838d0b0bea18a45c784f5143526e64d787af05e200c402f84e305960b7426d81850296137c26284bd182a097c22d83251372059c50983471ac635842fa8b61146926e66838cf719ea342c21885f5146926be02f87af05e200c427182cb05ba136c0c2814b03b60f3426f82d91b0a33fc6b483d5190226bc1018d351faa077c1328b0d1b0e022454580b9064225224d7c05f09b6076c26f8d851ad20f5464082f10062138c16582dd030a052c1e684d50c3e187416f825f1f7602247888d808f5f017c27182dd05b20bec09a87ae8d671acc50b47af85e200c402f84e305960b7426d818503b6137c3d7894b02ce18424a5c2d90596341c51f857f0bea27846858f7f04051ebe178803100be138c16582dd09b606140a581db09be187c16c8d851ad228fc2bc857f13c2080c60a825f0f5e361c65784352049076e02f84e305ba0b6409a81da846b115431141db85e2017c27184db03b6319c01882cb05ba061411a87d785fa184211ac2f10062138c16582dd09b606144dc41db80be138c16e82d9026a08d4178803100be138c16582dd09b606140ed82fd0bfa144c30847af80be138c60a8b5e8bfb2c1402f41db846a0bc4018805f09c60b2c16e84db030a188430d81db0a262aa42878aae83b708d4178803100be138c16582dd09b6061426f82d91b0a33fc4dc80390bfa080c69a81df03b517f602f84db1ad20bc401884e305960b740c2814b05be131425e8c1504be361c22d8fbb195e0e7e21a898a846b017c27182dd05b204d4178803100be138c16582dd09b606140748a7305fa2c14090cb7b0c42187c0908a3e81d30bec17f8b2a80bf0bc401884cb097a0b7416580e909ba13841fc805f03060e7c11a877502ca17f41a58d531e62048c3d4d0230c2117f617880e909ba13841cf877500be08d40b282dd059600c40c184bd099e0dcc265831515210e7e17880e909ba12f401884cb09c20fe416e82cb00be060c1cf812317450e7e25e84cf05e200c426e8373137e138426e86210c3e186c5be8b8316fe2d8c6c2857b09ea2bac0918a1080bf132c25e80e909c20fe4178803109aa188430e861b05be13142fe85d30ba2099422c8fbb00be26bc07484dd09c2132c25e83f90c36135430e85fd0ba6099426285d108b20b7c17880311f76017c3ba86211a2a0e7c28987ad0f5e00d44a5439f897a0bc401880e909ba186c26a861d0bfa174c13284c50ba2116427084cb07f20b7c7dd805f18fe1dd41cf812301110e7e25e84cf05e200c426e83730c42187c81e4121832a0e7c548405f897a133c178803109ba0dcc190805f02421ea2390cd851a6a0784640405f85e200c402f8d150e4225fc01987d68bfb12f426782f1006203a426e837309c217f40a5812114f626f43ba902313a628fc28789e294f703a42fe814b0242132c25e84e107f2408c5954a738c42187c5be8b7f09ea2842518cf33170517f625e80e909c2133c178803109ba0dcc310861d0bfa408c3ba89af0c42187c5d18123147e1844289851116f62e740ca4775975236122fec4cb097a03a427083f9099e0bc401884dd06e6188430e85fd024a04840a285050eea26fe51283210f530b9459547758c3e186c5c18b7f15d615ec6bd45fd8bfa0b4c165826b0466132c25e80e909c20fe426782f1006213741b9871f144a0c9468a80b900be1c8601b80390ee91c7e30f861d0c362e0c5bf8b8116c6361469a8d691b0e)))) (q (q (ReplayFast.packedGroup 6 0x17c78a861b0c4214b4297857b097a05e4267836d0a5218941cf86b28da30f4481546b380be186c310852f028a3c5416582d90af6080c29684bd02f21ebc56f45298af6017c30d86210a5e05e4267852d097a0db44de85288c4b188430e85050af635242cec05f0c361884297815f0a5a0cfc78a9021206115fe56d8c7f206115ee02f861b0c4214b4297817902fe097c0a484cf097a27fa0bfc17f099e186c02f86210a5a12f4297817906da3c5430f861d0af618942bf8ced19ee1acc2a8859f0b3a17442e981d9079a1b0621582331e991ace02f862519da33dc649861f0c3a131425e82d3059609ac685845b047e10d41918677166a13cc5898d0305c6401a2bfc61b00be1884296852f099e12f40bc836d02fe3f545bb81488af7186c02f86210a5a0cfc78a857b19e2341c2be857f0c23152c681457f9926342c7ac8cf70a9a340a2bec05f09ad15ee0bf805f0c361884297815f0c4615ec6a98d551a4e3fec64f457b80be3c5430d86210a5a14bc0af817902fe133c25e836d0c4615ec1cf8fea8af7017c78a861b0c4214bc0bf84cf0a5a12f40bc836d05960b6410182df1f761314169852901ae3f54311861f0c3a15ec586857915ba257c58788db0b7a028c65d457b9faa187c30d81df0afe15f464d891f1682028c4cd452980be186c310852f02be14b419f8f1520620e7e7a9902082ff017c0bf834d8ab6135a11dc3d705ed05fe02f861f0c36132c25e817f0aaa3c742cf417f80be3c5430d86210a5a0cfc29782df02f23eec1788529097a131422d817f1ae2363465b84351a0e133c26582dd05b204ec18a8be30262277a0bfc15f0476132c25e83f9011205fc1a68cf082ff07640af805f023a19d436a86ab0d8205fc26b854f1e7235b211dc4cb097a0fe4262845b18fe08ec6b88d8d190e32dc06e839e8a5330c460f8c39189a3d6462442f18c3a186c2ac8c08847731fc16c82cb0412132c25e83fb05e208ec1a6cf751a150bc664f8c7316a603744ac423ba0622d545d6417f85ee35146aa8c9f086a0e9202fcff900bd04964c280330fb503a630f861b01d23cbc58640e98af215fc577405f85e200c416e82cb01d2049426e818300be0d34308405f824a138c25e84cf05e200c426e837300be05fc090834d0af505fe16982cb02fe03a42948269024a138c25e84cf05e200c426e837309c2187c16f8fbb04762c7c4fa8d8513de270401c897309ea249a0bfc12509c612f426782f1006213741b9834d02fe22e42bdca25032905fe092834d05ba03a416582f1006213740c18611024a017c1a684e3097a133c178803109ba0dcc27080e905be0b4c1658a3f032a289401c817f0a2604848078d851f7609b455589e509ee2592294c05f09aa187430d82d30596174c2e8845304cd05fe688834b1a3d049616e82cb01d20bc4018817f00be135409284db18ce15ea092c05f05ba0b2c07482f1006205fc26784bd024a14a41b98c67126114a629482dd059603a4178803102fe13646908d0702c21ea2092c2dd059603a4178803102fe049463387a8824b03a41788031201a22e409245298aee0b7416580e905e200c40bf805f09aa14a48048c6709ca15ee30882fd0de514a616e82cb01d20bc4018817f202614a426d82fb18ce1842294c8b9024a017c1ecc4511375049616e82cb01d20bc4018817f05be0b4c7dd826d204618441ec8d1502490f6669181611a150496308861f13a6049427984f70d6504964e98a3f0c3e18743d68a9481d303a427184bd099e0bc401884dd06e613841a681251aa636141a58194824b03a402f834d09c612f426782f1006213741b984e105be132c16c8a3f032a28940908fbb07b204944f0857f1656416c20043d985be0bc4018805f01d2138c25e84cf09ba0dcc0ca8a2502423eec31086111a2a00dc01c87790ee213dc3b4434d89c6408a074c05f05e200c416e82d3059603a40c2852909b60d34678857b19da0f640ca834519ea22e40908d0b04d6324c4e9823f13ca13dc4f3457b85e200c416582dd01d206141a684db19e214a402f861f0c3a0b7c60a905f1a1628fc0ca834519ea04847dd857b13a634543c684f709e61b423c6c9d3147e187c30e878c8af7188430e8bb2869b0bc401882cb05ba03a40c284d9069a15ea3c6c78d0f5b279c27a85bd140915ee02f839b204d0d36178803105960b74074818509b20b641a6820300be3f0426d85290c3e187416f82d307b228fc0ca89e10af6077c69e8d27068a34ac090826b1f76274c68a878d09ee1b4651e89f087b30bc401882cb05ba03a482f8184869b017c178803105960b74074818509b6136429484d5098a0b64169834d04be04840e08209204606541ec8b2b00fe41121ecca3f00be3f04178861f0af20f645ac8d5487b3187c30e834505de358c58b85bd16cd0d3626a834d037e017c16c82d31fb6075a1a6c34d079a0bc401882cb05ba03a40c2852900be417c0ca84db02be1354310861f0c3a051428283d9064a0e9c2b686d103b2047433a86d50d563d8c6a846d18c3e135430e856d05b20b4c2fec1d703790f6617884d50c3e18741ec81b50ade357c1a28d5087b3017c2628fc1097a117451f82f10c3e27842bd8d5b068a355464f843720490d36178803105960b7407481850a52017c7e0905f147e065424c84d909b617f403782df1f76) (q (ReplayFast.packedGroup 6 0x33fc6838cf51a160d0c178820301d20fe4313c55709ad03a6074861f0c3628c206cc17f099e12f416982cb0b72036435586eb0c4e1c26384826b029605240b9837306420cd47a247218c3e186c82146eb8af61baa355c6ab01b215ec0bf84cf097a0dac59d85a50e261c842fa86d08e43187c30d84cf099618a45c784f3062a2d22389ca25068630d2355c0d90b7215ec0bf805f099e12f416982cb19fe189c355870904d6052c0b98373064a1c4c38fc3a909ad1c4e2bd817f19fe036431386ab0b720b4c165870904d6052c0b984bd099e0dcc1908d1505be03fc6208d35195e08fc3898fd10112047c17289e513a6065427b878c8e2725b458d80350f8d1c260bf84cf097a048435283728d5705fc69a85b90c3e131425e82d305963574355845d04d632bc808823f198219da355c17f1aba133c25e836b0cce006c620466780be0b64165866f0d660812313c0d90ab615f22d2c2df099e049616e817315c50366313817f099e12f42d286670d5603640a5817306e60c8417287090bea0f4451f8c39023e0d2c07440d981b2189c33386ab18fe169426584bd07f216e40bf84cf05a60b2c13586a506e60c941908d1505ca02e404481250e1331240078c10824b186c2fa83d1147e30e408f834b024a26e2355c0d90c4e199c2d284cb097a0fe40bf84cf0d5628ec0a5842b02e60dcc384861b17060d2c38946ab899612f41fc85b902fe133c16982cb046609ac3528373064a10ac35587098bea35c4624834b1ead1aae30d8b83069632ac61c46a580be0b641658173161219ba2d2c62701b2132c25e83f90b7215ec0bf861f0c36133c26282dd05b20b4c165836b08ae1a943558c7f0b4a09ac35986d10bea0f443148d5906862e3c27a813d14351b466b0801b18911ace0b990388d57133c0bf84bd06d616e416982cb16a228ec5128513068609ac61a8d6102e617d482a46a5898a12f42dc845709960fe44918cf506862d42313c0d9099612f41fc85b90af605fc67f8d691a6a36143ba86270d4a052c0b98c41001e3032352c17f1a6a133c25e82d905a60b2c119826b0d4a07641028f4d08560c941b9817315591a96119817f1a6a017c26784bd0cde0dcc192842b01723d3404487208c4f35a42dc861f0c36131425e84571aba28ec218823317362c445cf40d980be135c313866701b2132c25e83f90b7205fc02f84cf0a9e1a440a5817306e61a9463f81f31ff204aa352c5b9188a0d2c43e469182fe017c26784c5097a097c0dc845b064a0dcc337c1730259036626584bd07f216e40bf805f05be133c262836b08ae19bc63f81f3025a02240b980d91f7519be26284bd0b72115c30d8b5114760d0c12f8d6116c217d45cf4667899612f41fc857b05ba0b6468389230bea04d4516462782fe336a312c17309ae06e4096457b873e15ea2d2c4c5097a16e422b84cf02fe0dac2d28a25068634ac61a8f51098a12f42dc84570c362d846518677047e143c59c45a5964629042d2462385ca06522d2c61d0c362e222bdc57b0aff017c26b854d19bd036616f84c505a6097c06c80c08af7132c25e83f902fe045409f861d05ba0b64165857f0af6080c2d2809f0296057c0c2803115122b6c63f8b0d023a2b5c57e8675053e16f413c86d5048a192434887150cce188c6a68d53177631cc2fb80eb00f9188e08a8adb023a19d436a86ab05960b6410184cb097a0fe430f8c7f15f6188457c84f305e9169608a82cb05b2080c26584bd07f205fc26282d30c46116c4f5814b02be169469e8f651976363483089bd0c4e0c8c0ef80a91f4a235a2d2c4bd098a188c22d811505960b6410186210c3e28ec56f86d1196e35c46638d3a8aff132c25e83f9022a05fc31082dd05b20b2c2bd82031faa09944f5901f0b4a057c0c28a8915b631fc698857e8b4b04540bf8fd504ca132c25e83f913d6407c16582d9040608cc31285a5064a02e4337851306963cc45428d3b15122b6c514466f822a27ac26584bd07f2407c2d282cb05b2080c38f808918fd169608a82cb05b2080c26584bd07f2017c31084cf067e16945448adb18fe15fc586851115f1189608a84cb097a0fe44f5901f05960b6410184cf06d6189469e8d8d03be28a2312c4c5097a115c08a901f05960b641018b6912923cc458685130da21c7a2bdc05f09ae153c66f45299e461a020bfc17f073f017c26b854919bd08d613285d482ff017c30d86211e2a08d4296833f02fe33b459d836d99e2187430d8cf712460bdc35287090d021aec1d283a108560db40d8823314821754685436d876a187c30e81c30aea340a0bfc05f0c36188429781791e2a08d40bf84cf0a5a12f41b6833f05be0b2c178825f1a160e7c2ad845103820ecc7ca807f01850e7e67884cb097a0fe467b892305ee28ec352842b156d08d6267861b00be188429684bd0a5e05e41b6817f046a3c5416582d90af6080c0af839f1aa6355469381df023a19bc38486810a5116761198f3e8a53077c58686210c3e18745ef85bd1616139c587439f85a6131429484cf0c36017c310852d097a14bc0bc836d02fe08d41cf8451028a2f12294c4cf0c36017c310852d097a14bc0bc836d02fe08d41cf845109ae15342bd8d8b0c421874282805f1e2a16746c482cb05b2080c30f861d20422c342bc8b030b762c3a11ac61d0c36099411a85d4873f) (ReplayFast.packedGroup 6 0x362c50b84f30aaa153c2fa8d8889e7065402f84f31fde165c1838a258c3a1884172850289e7285c0ca86210c3e289451f8a3b09e528fe0ca861d0c42140c02f82e5060d28ee50b861d0c42140c0ca84c5097a0fdc1f78a2d147a17d451d83351ac2115c2188ab4947b342c6c681df1a7928ee30e86210a06187c26284bd0b760cd422b8ab309ce2ac2512ca17032a187c30d8a250a92168451d8d37190607746814a3b8c42187c279ca7f14fa143c53b82f909e629d2512c61d099612f456d8a81144a17d479883fd14633f6c6c54a2595b6363469d8d070b7a3cfa429c85300e625722cbc597144a0fbc2ae4a2d9ae217d46b94a2984be052a512c4cb097a0b6416582050ab60ff250bca1119b5284e02f87268a2718dc35641959422144c26784bd1ea60dac26582dd05b2284c6208a25062a04f40ca4a13899e284425e8f5306d63f1402345139ea6133c50884bd06d6132c289831514251c9e7fc81288a27133c50884bd1ea60dac310861f09d213b455c851317191ade35b87269427188430d8b7b0a262a4c2878a969423017c310861b0a5d14ae295860e93ff11dc22e49f1857203fa4f7c55708a60ec24f5c04b13cf01144f2c19d00c1278e28a858293c3020420e809c93bf3f7434c49d388a61f1a4e0c1e1036526fe07e804a937b0a340cc82e09373136c18249af980a300c170499b8a9615ac2eb4985871e151a4c1c3f9010525e637486729297020420e83f8929306ac1cb854692630f540f1807c924f0f4417a4923854e247e7d085fa91db0c2c1e6830691b70f1c1d848b9868608ea43ec55707620ebc1ee87e686af0d5c3d4483d8bae174c15b8622841717642e8828b0be1081e10582c5040d1bde0af86f68fcf10f422284d28fb7175c2f882c30c1d1f461e383ae8f8f155c1d947af8d0606ca3d6c1e302391ea618883048f1b0e2c1b547798c8a01f2334c66905811b6637486d88eeb0cfc37b46938cd21a4a3b8c233017513e62c084f902351ca62ac8f848e430c3417a471581de010a12ec21f04090946128825c8e2706bc03383a084bb0974170470989120a5c62e470187a20f5472546f78be614d2378c17d02511bae0f981c08dc7136c62846e18dbe1ca236ec55904c606fa36dc5390dde12d236cc583074a17cc21585d8841f0a8c10746d7820e3e9a36ac3811fd91b4e08387e68d1709f434546d1881e23b2367c10717851b267d8883c8d73103c8024629974218a2196c46d06591a8e30a8bf88d2b08947c740d3820e034a068c10701a1035608380d48bf3184c2fc45fb8c2617ea2d5c6170b55177e30a85de80b3042c02c409582120252048c1090121024e08480928bc718542f145dd8c2a17722f0c6150bc114e630c85388cc71a8c33146698dc219a2343c6950d0d192e34a864a8c6f1a5431b46498daa1922321c6d50c8518d636a86348d6f1bc435c46b58de21ada33ec6f10cf91aae38086ce8d4b1c0436446a18e2a1b4a34fc7150d6912d636e84b48d3b1b6c25a46978db212d2348c6d709690b0634f82c08ccf1a7416040eb820a03aa02bc10b00ad03b608280ec8c47186c7d746118c3e3e5a02ac10b00a90186089806080bb044c02e40d7821e035a080c10d020103f608680fc8a8b18842a245438c42150a2a0c6210a8114fe310853e813b044404e4099822202622f8c61d0be116de30f85b68c1f186c30745b58c3e16d22d9c61f0b6516c630f85b08b5f187c2d740ff821a03fa306c61b0c19182e30d860a8c13186c30445ef8c3a17ba2f6c61d0bd917ae30e85ea8b9f0a4c7d245a589ba3c522bdc2c1096a1b8c350439f8d2e0b021bac2c10d461a821b7c0ef00890db626d8369061104961e88124869b0dd425d836e85e3153426b40d981b2333211ac173009505fe2a984d6824b10c47ab40e9864a02e402540d9873e187430d812501d203642ab86f681b303a411a812501b215ec0bf84cf097a0b4c16587091a150b7e1a58f6881d305fc09282f1064a0d3406c836d0b4a1154308805f01d20d2c6288c4481d305fc09282f106420c94215834d01b20db42d284550c2212f416582df01fe132c1fc80e91ae23d5c63f857d0b9e052c044811f0c4503a619082e501d118466578017188116963338d8686db03642bd836d1a150d36178823501b215ec1a685a506db15ec02f861109ad0d361a68d0a85e308d425e84cf02fe0dcc19f82f1069a1bac2be434d82e6052c16982cb0d4a09aa178c2350af60db4676423580be0d342bd80d905e2342c0bf8d87024a133c25e823506e6199e626834b0ccd08d6178805f02e6052c34884d6824b03642bd817f00be133c25e836b0d5604942d28627046903a607486210c3e0654390811f16c62a442bc8f3a846b358c00d8c4c824b08d42bd80d90d56133c0bf84bd06d6132c1fc81250e26199c3b8826502961dd407486d08eeb132c267811f062a06523b8c0d9099e05fc25e836b0af61aac11a81250e26199c30d861d098a11642e886eb8a96337a333c4cb097a0fe4310861f1b1a26f40748b7f16c62df427a811f14210496267817f097a0dac16f8124846b15ec06c86ab02fe017c6c3862702fe3614178861d0c362ea46b48667188228947ab842b046a3c82333c4cf02fe12f41b5805f02e619bc333814b03b23c841198ba68d57133c0bf84bd06d6017c26582d90596))) (q (q (ReplayFast.packedGroup 6 0x44c08684d1167a2d140078b4916a20c543e588ef168600925a3c82100e624a2477cb5908a20c345e447cb968e350a012c113021e00943e5802311dd2d661868bd8967b2cf459d8113021a005c0088be716a22a040088bf717fe133416b810d021e134416d8bc102760c54098830d113202844944b55822604340224b53822604340bc836500912d46089810d06c201125a4cc3708a230725a3c45119392cf659d8b3d003a004c5a2c2d705a20b6c16489af08a22fba59ecb3b167a345a5a1c31b00892cf62288c9500222fea59dcb3b167a30cc0078c00967b2cec00a801b17cd2cee089810d16722cec0bc8042967712fc089810d09a22cec1b5804496772ce416b8113021a043c16882db0592010c545815f1686005400f8bf7135e2fbc48e8bed01762a341198b3c96732cec59c4b4382be04340878d5719e6247463a8c010022328405d8a8d04663efc694491d821a044448e4b419682344c00e8ca09683007c0108c94967f07746774b3d9f7e2ff259dc0210026300259ccbfb002a344a596c113021a010a595c65120052c9632d80d49647153c0de4b21867e011258fc10d022224a403888208f77044c08889d5109600043dd4b1b85920b6c16b82d117e90096089810f004a009c3ac4b17844204aa588c225043a04aa587c17302f6099a586c0ef1ea22c2e05d86cb88fa31720adc1bd050a07020acc159059e056a201c21b082a024c365805687ff100c25c83fe8d3b0dfc236869c9613087c7d94b05883e105c1834b0386c20c82580c19f0a4a2acc53946f189ba1bc257ec4e11f252bbe1b2832095db07e40964aeb87a60e82571c47b0bdd2b861c5806095bf17bc2b94adb890a2b6a56ec4a10b9a182a548c2b315212b6e4fa85ef05160522255c4ab056e182a56bc19f0a8d2aee1908325060a0c241c6c49d07192ae625489f0956f132c2f04ab589063172559c3930a892ac626e817d02592abe21883a48a5712ac2954aad84560202555c4e302592aa6046800c952f05cc26e8a9716e92a960a58287028d2a8e0d5805c871b10641c6424f82aa093c0a44aa186660c4c1384a9f89c6052c54bc129028e0aac10f8a969537052c54b814680ff0ad403f84a902012a5e0d0828704dd2a560938a918556052a547cc91018a314a16cc10d02220b62546c10d021e097c05d4a8b822604345404a8584c2116a540c173008529fe1e98f5694fb09a405d4a7b8ab60eba53ac4850bd914961c48525033e1512539c4e3060929062848505071e151251fc07d05ee192c3564a3d882e28ee2528270946f15640df4a35855e128c05c80fc946715640de4a3180c206740a34a2f883616d2516c417074e0ff2512c3f10aa60eba50bc22d0b6d166625382b70b32182a509c14b028e0a1c0d1815c94230cd419049f5852a14042f749f3885208bc04e49bd885210742d049778852026a4aecc510be1196e32d8090927310a42db4935903a2734032889691d7113c19148858aa23e0243ec47908fe0ec202fc05f13791f9e02f887c8d2b017c3f3425180be09421c6c05f0719134e02f8bea85c3017c34a427180be134a137c05f05c1075613782c304e1074e0ea82cd03a521fe2a2853f033e1ebe0a981468e4f017c0a38129025a054c10f82e08cf310ac19f83248cef0b744cb466b814a23aa31dca8d151e16ec543462186c20c9230fc49b05523eda30ec2a90bf5186e24d82a90af5169644680710ff515fe44280730fe513ce22980bc89db21fc49c80a9126913a61328148899f0f5c0f18b98898b24944ee8073103d12f611987ae87530fdc10142dd966e028c48c42d983e60202169c5f519550b2e2288322832b16ec4bb41458006400202fc05f19b103660ef903080bf3d4c66a805f0042330a02fc05f09e6188430f82dd05b2169409a84f109da13a451b405f8596036402f84f30616065418384cf0c363d4c25e83710c4218742628ff909ae14140a282d3202a15fc1d4845685a70654310861d0a0a05147a982d30cd5186e279830b00be0c1206cc0d9059515f67bc826889e73d4c0ca861f0c3a186c26284bd09e619dc1cd857d0042337c2a5863b0ba617442b6856f046605142158459076a070c1318f4b1a190b4e06c819500be13141698a25060a317402080ba8afb15f480a46778afa19dc5188d728cef13cc33b8d6d032a187430d854b0c76174c0a280211a3119de02f862689e715f47a98d6309e6357a314c55b038115fe2bf86288afb28942be462993ea290451a457f8c42187c30e857f148216ec59e8b3f09ea27ca2bfc61d0cee15fc27a8a330b7a27b22bfc61f0c3a2eac2de8b348afb15fc2be85b91ea6131425e84570c5210c466b46298c42187c5ae84e716b515f67a98cd48a171c3433c44f380be3142265cfdd0d2d06560ca857c859718743108c230a0906560ca8cdf0a9e284c7f785490a9a152c1658a170c4218742818a11066a142c26284bd08ae188430e84cb0a2228b43938b0b160213cc2dd83fd1b1a322c1ea86288e4f144431082dd05b228f42fa8d071ac2045c2188135145d13ce28882a70c42187426784bd16162bb45808371091e11a42dd80310bba358c38884330cca32ec07580ef12b90b2e02f87270c3e186c81b84f30c420b642ac82cb0aa2080c2a5861f1a6e362468181df14fe139c53e459784ca052a279c4f30a9e) (ReplayFast.packedGroup 6 0x178410c8211042a27b456c8ac3011e163c59988930706126c50b811110ba043c472810d12de040c2b48567164e0b74238840f156d150e053810d12de015c08782d109a2131c16d86190c2618545df8b3311260b742a1851d12b9178605387050c7e1a34088885d021e239408987c9021a25bc02b84cd05ae040c16086990caa3f7437089ed00021ae459385e10b6d1b8605387050c7e1a3408987c900ae023c370838316651c16086896f021e0aa415088930b1e2b6231fc10f014e2394086896f05a2131c13e8283158618fc16e46e18222217408788e5021a25bc266810305821a6432a8fdd142e17845938471081e01942bd80e1012117862b282dd08ea1782346c1130f92065c0478b328b1b133416b858d0b690a66086810f05320a7c4ad858f112518fe2b385f08b67133416b85b48b1f133416b858f0b6908e62ac85d6814f029c0f282d702260434081810f05a2131c16d888f0ec20a7411c89190be216cc2b38565119e2424139821500ce103c5db8193027a228a0c9c00103262cac04a45b3821e16ca11cc10f047216ce48b810f05b613442a384e7122908e62ed8057047217546be42398bb6133425f82d7059208e430585b30a96175a11cc5db021a043c44781e500ae04442c2858f0b1a236404280710bae322202bc4bf059216e402b860b0c1a136411c858509ad08e602b84c705a216e42f7810d021e08e431f80af015216fc448463f8b7212fc164860b0aee1834089810f0d2218fc34680a50eae0e0c1bd88e70a46238231fc665082a086c26382d10b7217bc3358615085e10b4081863e8d2304340878973014a23a2335c10d021e19aa346c113021a1dbc1c1837b12e2148c4b44665821a043c08887f5014a202231fc6df0e0616aa11cc5b9097e0b2402b860b0aee131c16885ef0226043408184d105b604442a3868d047225bc3e48b3710ba2cd459986150506086c20a81970cca18fc32b837501c6037c334c055018a024211cc113021a040c11b823903ca028c4ca89970eee19a44c9468d8226040c087811111ca246448b87610ffa245411b82390cd3185410d8415032e0dd4332c7050b5518ee48b80a313290dc60518475132d0796086810f0222204405187fc80af131c16885b90bde044c086810f09a20b6c4498b8b0b761f2402b81e5032e143a0f2c10f11ca131c16885b90bde2cdc23a8283021a25bc24d82a90c26040c26882db03ca0dd43958f7d0aee0dc4287c54716650dc6081811110ba044c3e484cd05ae0e0c2bd84150b6a2cd20f2c10d12de126c154811110ba044c3e48613099a0b5c08182110436085456c8b351586023c59983830b6a2dfc2bb8595164e3df459484070dc1023e26882db0a8d015e26382d10b7217bc086810f11262e2c2dd88e5166e11d4141896f09360aa4088885d02261f2430984bf0206134416d850d0a862ccc28881970706143c31d8b1d0cd207941b5837100621a3425a86910af618b43328057011e03b2346c40b08262ca417c8b128cd3044442e81130f9204344b7810305b60b240c08183006219a456c811f13da000410c80570c5a199a0f2c4c705a216e42f78b8b0b76134416d850d0a862ccc28781130f92065c28885f5021a25bc08788e5166e11d4141849b0552044442e861302060b245c68185022a2e3c4f6811f15b201c4108839f0d1a07925c7c19704320dd438e85e2971b143408987c909a20b6c2a18b33032e043c472828302222174086896f020600c45a881730cd22b646a38d7919f23cfc8188d2f00e607dc63e466980e2084433480ec9717043408785c10b7a19da2ddc10d021e16ec335c66b12e92e2610e8208970f2c141384b85833205725c0c173025102d605a847d01ad2dfe11485690b6d2df60d1806087970f241e5827096f70cd41914b7782f2052a383c707071a26e25b4c307070e0c225b3c28d039d2d7e14a819902ad2d76191838506492d0e2a585e50bad2cee28f8af98712151251ec25f029121f6257860a8f9705dc0b5826e8d7b06fc10e81c08d270e142ab887d0aae1f1c51e83b0848b0e8c35e85c481d7284424f8322804f0a74122869301d50096263810f021a12fc012839b004e116422b8b3904ca02ea013cb43004e0cfc012842b0f963d5c1e98c648f9704340888083079a3d5a013c0270f960b5c16882db05922fd40078c208f97044c0868b5115022d723dec1b909ad009e5a1831b16be009c5ff801116ba32745468b4306362d7c0138d251676044c086810f017608cc021810d0222057c79f81d903ba0204638402796860c6c581835f004e30fc0078c0a804f2d0c18d8b0305b60b241af8185004a0b5c089810d021e04442158af9029608cc5b08a8d0f962d9c5f383a9183208040ee8f4d0afe009c01187bc87530b5c08682c9022202041d4808296cf0434088800f02ce3cfc79e81d903ba303c5f683f701092d865b0800f16c7005c5f74b6197ce004460e4b5f99de2c0c612800f17ed2d76687801317fd2d0e5aa8321066a30ec1908335001e301a57ccb4317f600645f3498d821a044457c898d00e221d25adc10d02222bfc4c8807110f12d661ea8f4c96930f34041497f821a0444406807512fd2d161e883d319092d0e009800f18512cf6086811103fe020259dcbff001e30ba477c3d303ba3d323e5cbfd001e30aa012cb3b099a)) (q (ReplayFast.packedGroup 6 0x33745a180cb11260aa420a80551666126c27e84ff0b1e2c6423a85e306fe132a015c11f00a6023c2a1861700ae33745a180bf02260434081810f09a20b6c0f280a304ee086c3bb80cb11260a7c27385bd0056163c5c583710d461c4438e85451f3e0dd4286818d0bf6251c24c8525130100ae05f808f0206015c0298543023e09dc0f2821b022604340518777021e33745a180cb11260a7c27385bd0c2e13ec27e897b09da00ac0c88c130cce090433e814e823f014c047854300ae02fc08788e5023e09d413c88b5123213f427385bc823f047c086810f011e223c05f805719ba2d0c06588930936239414e80530a8604443fe821b082a044c3b086170206071c0c88197046e22d42de858f09fe177c47e8fdd06fe11cc34b41c78c2e040c26882db073e3e7c2fd84e70a1a0a6208fc10d021e02fc02b8cdd1686023c065889311ca014c2a184d105b608fc5c581c7023e139c14cc5450b7908de08781130ec2239405f80570322065c45a84fd0b79071e088810f0ffa153c2b085631212233c0338c56823f023c08780530a860b5c16d84d709ba13bc09d88a2819712fc16480ca811f015c66e8b43017e12fc086810f0592023c0e385c11126032e30680e70c15023e02b8cdd1686047c086810f011e221c24881130eae02fc33280530d22105430b8103086e10b406588df06fe1a5c34f8328819702fc216810d021e023c443849102261d5c33280530d22105430b80570206032c37e87031fba1b7c1c188e709f613fc33588ab0bc5032e04780bf0cca014c348821b082a015c66e8b43097e043408782c90b5615dc273860b11ce224c27d85ba811f02fc33280530d22105430b80570226043408180a508d61dbc047866b038e10dc217823712ce13ec065423786fe00ac34b869f0655071e02b8cdd1686047e16b82d105b60b24671408f821a044c05f80a50ede11ac33280530d22086c20a861700ae33745a184bf0206043c26882db05920a0c2f187110e2e1c6c2738f9f0dfe25c42d585450aee14343058893011e123c2fd86df054e0dec49f852512d1014e02b8cdd168602fc086810f023e071c3328237014a14ac44980530b760a642f0896a853304342b4894d00c6317a029c10d021e02fc02b8b43038e08dc052852b1126123c30981130ede11ac33281030aca159c4b5894d081e019410a8052846f02fc0e3866500ae2d0c089810d0206043c3ab88870a5612444498613046e15942b388e3118a1194207821500ce014e62f843507761b343638be90cae1a5c0298094846f043408788870552124426682d70cd616ec23482370bb9071e02b8b43017e133416b810d021e02a4057852b11261704247829f038e224413c85df046f1c447cf85f90aee16d20e3c10d0222043c3f585650ace222c441806718bd047e26682d70b6a02fc08f85b30b7a18640f2805719ba2d0c089810d0206043c11b80a304ee1ddc14c81970a56224c30e8b8b047e15942b38989129e019410a81c68c3b043408780bf00ae2d0c051852b11260a6413b857703ca040c30e858f06e2178c388871d1f3e0dd42fc8211092a256c2ca898a8c3b04342b289890bc3019462f423799ba02fc08f85b30b7a186402b8b4305ae044c08782d105b60b243b0819719c6043408780bf00ae2d0c2958893111e0a740f28103046e2e2c11f85650ace2424467821500ce071e34c8689038d16ce2d98cdc8b7b043408789150146264a2d9c5bd0b6516fe5f28be10bea2f6a2dec4d105b613ae2a48f810a89047e086810f017e015c66e8b430a56224c275811e8a5712fc164860b0b162d92275c10f11ca0b5c16882db059215942b38b27158601a4627411f85ae13342c785b5021e239423a82830bc61c447cf871d021a25bc24d8bb9017e1c1408987c90222217416b810309a20b6c2bb8f7d0a1a1514599819709d614441ba89ed150e084409a811f0a55150e05f85431669163e05f810d021e19da2c6c4f10235150e086810f0c7514ae05f810d021e2b644a880a511a5143e08681110105100e27084d685bb175c2ea85510a550a862a688da832b057c0a54193822604344c087d900662a72073c4d916c903961b2832481c715547c040e1832e14e206fc19707061b6a06cc5f50b0502fe086810f017e3232066c2190325029e1e880d8811f023c2df85bd1331023e0ca896e80af015c086810f017e32a202bc0570162023a02bc4d105b6151c08680a7011e015c34880cb89ce25c202bc0cb021a029c047810f019a037c02b848d091e25b42c688928197043405384d105b6186406540df821a029c0478665081e104c4b582e712c9033608681130ede134416d83830195015e047810d021e029c443846b02061b7c34b871b0d8e015a065c54712e1015e047810d021e029c443846b0cca015c086810f110e0b4426386a312ea17c42b2896b00ca0ef2053c0ad011f029c26882db011e143a064c49b0c39023e08880a710ba023c59a84150436150c08788e502261f24086896f05ae040c16d81970706032402a80c701964004000813d13d90326088885d02261f24086896f01c6037c15282a108062a1c56c8001161227b202ac0e10706065c2bd82c10192033431e865500aa037404840e1832e039c07280e1058218f432a8668811f150c053811110ba043c08987c9021a25bc02b84cd0c7e) (ReplayFast.packedGroup 6 0x2c660d1815696272c4c7d481bf041213540944b1384020814270812896132c245ba80b104be0812584c2010412097c5148fa900be052255ac64500f12a1e1478c5c8d9f0a3c55a43c5878a2a1a267c131061a133a33bc21d0ced04660b181188cf3087436786791efd13e67f88f191e460f440ef84f9124d171e82485f50b8d2b7656c8e791cde10c47364ad99f3610dc21a8ec495871c041e98ec08c4b18945ba4ab7970e0dca54fc25302e2052a54ac55b076128b623f8a2c8dcf11e422e45c78b8e1c34373463f953e0632113c1e70c7e089c54a4aad80ca150a551c62917120792149c29301752a8619f8a10844f07a41138080953f116c54ec47906410ad605d82b5038120260218809008d2a5e2ad81bc952b13540de4a8b83e6049a543c54d076129ce21285ae94b7152c2b9856d084a08a42da406d811a01b251dc5070a060a54518c4810bd928b620b866493eb11dc20b849d04e127b610e82230add08be214822f0b6926660b081651de924c60cc893092e3003c6e8420f892a083a46fc4db11bd037e30c80de8ac7184c2b1452b8c2a14aa351c4e10d451a3626e868c8b77137c2dd4469951611a2498c0c30572061248ac42b0466036c06147578856030a370c17509ba04a212ec66f17022dd405882ab04b917462a58f90850f2a2c48a41ed850e099a0bdc5e50ba102c62708173151607b40bd40ad87a6077437080b1015a1d5a055c3d512e21a144e080ab01623e22055c0ab126105ee5c0817302f62a6a4cbc361061126562f2850893270e8465982f492df152c4b746e187a61b841d249898ae615b40e185a9035e3fcc2c041fb839202520bdc1fb02f604b24c0c431068629fa474c3d105a506c6341870d036223a42e244038a92100a4bdc1e116b125de2f285028b8717d42e1497587aa25d20aac155049a05224bac1e311b1188e26a85e51686174c52082c70c45236e46d81488da71b4c2e3497384662f7a4b8c3d512e10af615e860e92e319247ae8931015a0e9248cc5e512322d0a4b7c5e50ae525b606e8167127925ae0ef8f4891b310c406c88d9074925a6046807a92cf004c6e048ab83ba08f4455458f8592131c168826b0b1d259619b8441064525761f283028caf195c395495b8dd203624a8c0151b95253e00d80151b7918c674885491d1d03b67be80ed0c621caa4a6c42b064515ae5a883610ad62c0a4a3c441063d24fe0f1811a92732c4402f49198ba2245e158860e922b05cc24849098ae615b447ec229145d23a62ed81c30ae5239e26f8f9291cb007c00e8ef886cf0d9c1ac827091c7115419148e18026373246fc36902fa1bc43b7804691b7051c11988a691b33d7437c488796a2221a469c36116a22aea462c1dd1e911f2633a86850f920472455c1631e7d06560ca811c912728d4025438d863629cc1c6832a911f078406c488b87c60c1a443cb0306c229cc2b5832a91070c340468131001921f6098811890bb0abc07e47578eae06ca408ce210022370a3ecc0dd0fb1202625680fc85270a4c0a447fd87ae078451f47d987ae01f23e8c45506491f260ca81b28ef3076451f4777825a087c094476f834e1bf228dc15f0be6146a3abc7790d011c3e7b883a083db07b409647078d5a1b0c2f1470587a63cdc34846ff82e6033a37ec129025a087c09e46e18d763d3432280ab00f91b6e0f08ff48dab07fc09546d38d0e1c3a04cc41d01311b3e13081488d8f12dc261836a8d4707d4337469d87a60bda349c2b901f91a461e982f48d1b05d4096407f80fe02ea344c3250642127423c845a8ad3130c1b94105820a15a233cc2b300bd19a600087b0816f02dc3344677855609ba335c2c3059e0b341028fe48cd30a2406b46678b960a2c2f64665864a2d7451d463f83d62ab4095463d9bfa37fc1a18dfa8c770ae4080462b82ea2a9230fc35f064a1c1c190461d83ea06f230dc199030911fe23b847f0645185e21085ae8bc70bdc33c83a48bc309840f245df889e23ac34983248b7b097c0df45bb87ee0c1a0cac233032916ce11f84351e99163e22d802a8ad70e3419245698c26186a107c613041d037e08580de819b042c0664563820a187a2b0c3111541150e20986d48a570a0c36944ef8a9a1f42075c33501d513b60b88a9489cf2df45184491953e2aaa239c397154511ae30a86ce818f159c06340e18706038209cc55b076504de09c82d5026d11a654b8ab088c31274516445f84be030a217c4750d45015e1588056885b0a4c243437188422dfa195c4e306110ca615e887c853b138c1834299845e24e213cc22f12ed09d61588adc846f12144fa41e58ab606fa0e3c4831f79065e16382d50401064612387ca831b118425b845e823f0a1c163825302ad040e3728670819f13840ff812c8197153c2b840c7852208a405fc5ed098216da047c47b0bd9015e2e684a10c1901560bc804880a711d42f1402b817e015c089810d0206043c0888cdd1686014c04785430c2e047c015896f10ba1f2406584151126126c02a827f04fa033c063828314b62b0c59b856b0a022c9c58c862b0d390156047810d005625bc08780bf00ae33745a180cb11260aa402985430222217410d81130f92047c30b810300aa296c0c880290cce19f40a84055811e00ac08180bf021a25bc08987c9023e044442e80530a86185c10d810f00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x16761af8184882b105414e84e303a306e426684bf1f26074220acbcf03721674342841518c9167605182db05923dfc3948184882b2eac5c481b905ae0b24100859d198a06e416b82c904022e2420a81e111ce34122cec1130222167220ac113021a077420a89250f0200d44ec4685814630822cec7bb0f02000c40f44f383ba16745c741d18c4e0ff2051c0a316a2074220ac1b905ae044c08682c9022206b40ee8201103e24943c080730006277417c87ba83a32fcc00a8cd0814706e463281d10e060c340518b8d03a2044c0868a8105ae0b6c09d841509e62e240868111168d13ce08981110f9e218400089fc882b2e340dc82d705921054100859b1ecd105616b82db027610545c48b1e814707443818113021a2a040dc84cd097e100427986750d0a1be43aa80a30ed22eb467581e11a091da6089810d15020b5c16481b904121fca051c7550226043454082d7059206e410485b90fe6044c0868a8105ae0b240dc8209006204fc08787690466052c5bb815f023a33ac6828cfd07ae160c0d7895911ae17dc13980a3004d1da616b82c9037208243b481b31a711da6089811107ae27043e0885119d6000408d47558226043454081b9190a31a43aa811d02be3dfc0a5897318d91d560dc8113021a2a0416b82c904121fcc3b444f38226043454081d1160e13cc3aa8b2105ed1fce2ac826103811d5616b82c9037208243aa873b0ed20f5c5d08d048ed306e46428c6903be31b239dc2610c5113ce5838113021a2a0416b82c903720824279811302221f04428800305e913ce5838113021a2a0416b82c903720824087875509e61d1c39d8b2105e51d560dc8b45175e31e23a3c1b918c20f5c65a473b821a043c088873b0fe60284403473b8226043408780030eaa02843b64703804a00ac1328c9d00222ffa16cc02500550746086810f03a213cc5e482d904c21c0c01542d9821a043c0e884f317920b64381c44f003e2f5a16cc1b9178e044c0868a8117a22f4c0ee802b0466229c02141d183722f1c089810d15022f445ec8025005608cc130826517a62f240ee81b30d0e007c5eb8b5117aa0f4c38341b983720b645e041b983720b640e88a8d00222f2216cc1b903a22a346468703021a04444bf891d0e760b643b487470006028440147698226043c088874f00061fb216cc1d105b22eaa3a3c97f123a1cec08681d105b20b5c08982db014204ec3b4473b8e0606e40e88a8d097e044c086810f098e044400280070e5a1cbc05280a30e8e2a1439d497f8e060c34665470383a206e45468b6112fe1c0c0e881b9151a2ffc64e8c59018a074416c8703174d25fe086811103a20204041891d16aa0bfc5a887bd171d1c0e381801116351df61da8a7a8e0707440dc8a8d179204340888b490e0606e40e88a8d05b2076c6484703821a04445db46c19ed604721b5c4bf022604342688b55008605e41b541b983722ce232ac9b10efa000c40d42e992fe2e8a0dcc0250d82043408880831752133425f8323064a06e41af83f905d22a520dcc025005604343608325022202040dc80830caa12fc268837305fe135a360c0250056043408782d1059202f41334655804a00ac089810d021e0b4416d82c9008601141b2818105b202f458745ab8226043453b41d183a23312287c8a90fde019c4584415899a0b5c26882db062a04ec3dd43a9985e33bc25f8113021a134416d82c91a9606141b9816714ed074610d83a903a206b416b810d05920444287808107e2080a1d4c1d1123a06b416882c907520094015826b0646155c81a43a9966e2d8210dc10d021e009405e42179f26163a0e8c3a905da133426883150752260c3608b3d0aee06b4680806f099a0b5c08782d105b604442db8bdd02760c3409888991042280c20a821b0b561c0c32a821703a2271a4c1c3a905da29f44c14bb382ba051a53ec549021a044404080830b36135a360c3a905da260a1d4c10d022202041d48cdd14fa06b4086811103b2260c04183cd0b361b024c1c4cd097e043408889828753337453e81ad021a04441d4808101060f340ec84e3035a1b06086810f176602ec36080bc94fb29f46a14bb783b202025d9cc510b1d29f60898bb3035a0b5c08682d105b60b246b585d1135e29f4540800f186d29f62c7810d021e0b441648a7c8b1f12fc2c74bb3835a0ea25c7c4bf021a043c2638b8f00552ea6086811117512ebe1e983d71add2eb60ee81e31a712eae16b82db02752ea60fb8080974f133416b8113021e134416d811102760c545ea87590fee000444c4ba382c234725d0c1dd1a712e7e03a807710092e6e25f82d1098e0b245cd4a7794ee1e8c01a893c973b30a400e8c1c973709b422e802a971f02ec22c497f85ae0b4416d82c912fd2e3626684d1062925fe0b281671f151eae06e810d12fe25520c9c113021a1eac0c94b8b984a005c6484b89826232fa5c3c0070e852dfe55184df1ef12d6605d845a966f12fc089810d09a2010c022817d06d52cd62448c5c9667130c18a412389aa048c0de441d883a026a2f8c5eb0be210f42408a94965716d45178421075d2ca6095819b02592c9e2f58ae3078a17ba20ec41d08460eba30ec5550c392c760d38060946f0acc15682c50586075c0e7854f038103f604380fc8b93172430546a1849628da21cc6970d4210e21a7c2ef069d) (q (ReplayFast.packedGroup 6 0x9ba0bfc32f064104ee012830313ea0c92087c02506ba0d7c1388481021d044e012833505d60c4c18880eb0c3e2dec138847b021f140c28481a5156504361b08a1081eb184c1519002815b03d44f540ab81de2a24051c08300ab088404e404f89c23de2015c2e714f5009610d804f004a00ac64e801f1a7d00ae20a84bf098e028c012845d015a13340dc804f08020b24168802b04d604e41198b9b022604345d780ab197232d46508ca508620494169833f195a01540bf40ab897e131c051802508ba02b426681b9009e100416482d1005609ac09c8415175e005c08780aa8223169446b410f804a013c05180170ed20dac5cd40ab85920b4405184bf098e009422e802b04d62e6c05684cd0372013c200841505ae044c086810f022221cc4c5890d00e22bdc10481b515022b440318c16804b02b40128cb50022303a012c04f004a02ac6a380a3015a13340dc84bf009e10042638b7b09de116a055c04f1a9e009605580a3015a13340dc84bf009e100416882c9004a0044015826b0b3604e460140ab822612fc16480ad0146182c26681b9009e100420a82d7021a32e464e8bef0e8e2d840098c9515022d4c10487bb1959028e1d480a2809f013c1688511059202ac133802b05b6055c16b81cf037202b41028415099a12fc089810d0b6a060c26a84e309b604ec0c083fd08c20bfc021844f0ae216ac2c78c430e062eb44b6418385ae0b6c09e82d10a220b240558267005606e40568205099a12fc095857903061c7c1fe404f859202ac05684bf09a20b6c3058b9b009e136c1af82d90a5902ae16481b9015a0b5c2888205097e0b4426382db015609ac015845d029605245c28a111fce1672055c2d705b602ac09e812b0af207440c1c4f5098904ee16d80ad05ae138c09d80ab0325013e28884bf059202b43058b51022606e416b8205082a0b6c0c18aab173a09041748bad0f462a0c279804f0b7d144605681b9099a12fc16b82db0ed60ff428881330e5215e427ac4f508291446288876b05ae0b6c271813d02561a143de86f28e5312fc0dc84cd07fa0b5c16d82c9041204cc262857997122f3a288c4bf03721334056876b07fa0b5c16d876d0f8204cc3948192898b10540868111098913d627a807700ea3e3227ac415021a04444148071125d064e16b82c90372082425f82db0c1e06043e387cf03261fd43f985110f01064e26682d70b6a415c26682d70b6a0b2425f860f021a064c49e896312be14442bc8d828327133416b85b5082a0444039819309ea207a3e7c415021a04443e7885313191f1e26882db0a891e0620a810d02221f1c3c047f3882a1fcc67e47f5882a04340888b5b00ee01d440b4703981632b467e8703187d1fce0f18d828f9f10540868111131a01dc03a88128f8f10540868111173d1f063b5876d0f5715647c8476d85a20b2413686f28ed71dac2ad80ad099a12fc16b82d1098e16d43b681d709de0f1c26b83b10ada0bfc22e8a1115c51db62ad80ad03720b5c164876c8ed7156c05681b905ae0b44164876b152a0f1c0eb876d952e3e44104476b8ab602b426b84cd05ae156c2da81b905a20b242718b7f0412172c54b8f2703ad163e089810d05b60b240c080490f823092056c0ad0b1e028e5f78b610026028c64a458f815a0ea600e801116c2028c5fd40ad815a3de41d486f309be163c16482d104da12fc263845b0ed62dec654458f897e131c22d80110b1e1db42cd8bfe8edb0b24168826d0ed70dac0bf459b882a0f4c1928c13067e10d47ab458f85ae0b4416d82c9135d0ea6056855505ae0b440128a9502720f1c1d4859b0bf90ea67bc80ac84830b24168826d082a0b5c08782db02222fdc62a8bd1151e090404687f482ff05fc00b801f186505fe650801b183902b605685531f0205fa16cca110a8d05fe164817f05b62d8416c818116590b6616882c9014609ac16c42178aa61db2056c1b905ae0b240bf8201082a133425f84d105b6163c3e788850302085c17683fb165a2e741b985ab0f560d2c6b38cfd015a34ca10bc7cf0f8e085c5a88d0f003a327210bc17f042e06e416b82c9040210546928b3f07511c0e16d82c903021054089810d021e0374174876b110200a449945ab85b60b240c081b905ae080420a8c1d1922326438181dd0b55085e26f82168f9f1f1c2c78551059205fc25f82d109a20b6c26b8f810146137c1b9818514222eca3e3cb41004a0b24168802b04d6028c5b0417f89c205fc10b47c1882a0b5c08682d105b60b246798c911f1633f41a380dd02ca25023ddc5f516b51e064a28071107d1db626f84d68ed330cc21b8c4a8eab10ac53f459d85b60b245a8859c8483339c64882411a111c0e64a816319591bce01584bf021a043c2638b5889e72d8c5f344158372319217dc06310bd064e42a807315f502ae20a84d505fa1bcc27982db0592138c05184db030a165c26f81b905ae1a14100841505fa0bec3aa8325171602ac0c9870319611d5625f84c713861162279c4df099a0b5c2da84d50d0a0b4479a82db0592138c05184db030a052c2cb81b905ae1a14100841505fa0bec26f85cb064a1f1c5c580ab03261c0c6308cad1932059c279470383721c0c63c843318e91c0e089810d175a1eac06e85ab006e1db2055c1b9183230ac60e8c47015630da342c0a305b60b247bf8bb51ecd) (ReplayFast.packedGroup 6 0x4240488a6f1166293c5338a6b14aa184c151827d0cee103c2478f7d1f720334391872b06ee1e747bd8375014a062c01d4091881602a452888a9148e040433b8090815302a445888b50a1e24da054c40b04fa19dc71780a914a6034c53440a981520e7452b40a9881601d4068865b0c9a027c7cf826b020229c40548a5c81ab267c4d589a11352225440c89a70cca101c069c1010123195c068402f8bd613ec27e808f0bda118c2608481091200fc10682c5096e15dc069809113a2225c4e789c5139a24d440e861304fe00bc24a840700ea17e2048c0911146228444f82bf0fd9024613d850d005e03d403480d50cb2197432f8f9f0ca21ad41968091103e20a4416810185463e0a048c40f012201bc2ef810106da0c544fe80d113a903d60838a1f13b628745118827091e0a8c03a840b0c26018c2588fb881a717ac27d84fd011e17b42318481091200fc106850d031e03d430980d304f6053c083802f02a219fc33d86610d320354151806900c6213a0a7c4c1096e1c0c089812b06da11cc1078087005a190456e876081a715dc06988cf119a232c3f888c3091e101c1ce82a300ea3df435583da81a7184c10682c50aee041c13f802f029e034c06a809f04d60a7c145837500ca1cac566848f1ef90a2e42380a91081053e309820d058a197c330867d0582053c14f813f051503d607a8ad5159e2b4c46888491582101c1ce848d04fe00bc032807518b617e625886d681eb063c07a891b1216244c40082bf873a019c71740f584f600bc0a8867f0cc20354034806310e100fe01f8b7111fe2b2c5b9893916d900fe106850d01ea0c8c01f420f9b5a04c46e740f5949622bc5308a650cca24dc531403f857e00fc46488fb0ff2235413d85f8807f041c13f803f15922afc563884501ea101c032865101a100fe13f81070c26083c5738b6b16de0a8c0348ad9007d083e083820f15d22b9449cc069126f0e7471742bf857e063c50589c913ae2834504889b104601d40348407073a196c71e84371c7d02fe16782d5017d17ae2a382cf0bd51a2e014868a8abf24dc2d8855f09ad24de16a854709f6135c2af8a730b5e10841754467926e119c2368a1e926f28342328a08853f0a7c1518abc8bf3042410742a9855217e2499c28f090d214e33b8852923b156c0f9891d037924be1ac83110605168e197819280af18a42d185a109b2015a492c49f0946012a0bdc54b02f52476470862882ff0d440bf490d81d60b6c1aa8a1091c32ca40968b110b1d229e1f7805514f5222e1d983b110e70fa41e1819290ab0ccc197835d05a2137c445819290a715c44f9850e905f13542b84813870e0e5402248078aa2135c26f83148c770d541904041895a010431d4803878e153481a82ea851319b47a8828918b90e861e883a08feb127422e47f38722141a3f3c021003a23823e7c4a30f9e116c0c6804115391f3e25189f08f8315643e040d1842201d404840a5814a03421c6c28507191f2e24f838503251f1e1fa835d0605126e26c849a8f8309843c0c1bf0f020702294c23b0a5227023dec55307620ebc21d83df03251eee228832f06660efc0c980bd0f4712b409040bd818602f4144848687fb11444dd833305ca0c1c1ee83fc8f0308740a581491522017a0dbc1b5036e20f2095c4e302551db60ef87d68e4b0cd457746ab8d561c92289c5130019144602185110095190605e864101811dae4f7845309d209940e380c08ed309945bb44158272105454a474784760f5c35486e9111d1ca60dd81b9029115f60f98aaa896706fc35e805e896312cc2588b2485170a2c2be465b80ca11c432d80d08a5f06a42758a16893717fc29740ed893600e428a80ec83ab09ac0ea82ad028d1c9e1e182eb075a130c26082f90e051c4e2818b5f0a0d1c0e18a82ea8de710640c946db8942115a34dc3810826000c10a8063200105665c2859702b1014e14180528d2b12641bc86de8d1b041c23a84cb085d1a160d48ab28cf310347d146778cca20bc0328a4c8ccb01a403188328c830abc080461f87222df22efc5df0c3e20a403b881e8c3f01c403989dc8bbf24bc401807512490d3e249834e8b930ac42e4405d842a01722dfc2a30bf116ae1c28faa828b019c0a2459d80e6024a0a2c381042a05122cdce1713323bc22c7c285055a060a2bcc1750296137434682ab04dd15861df819285bb1f442cb845504ca0b72296c1e307ae01ea288c38b163913d607b80ef0082052c552826a89e71b6c4e044d38c26102c08482a900e61a6a268c1311c49133621888ee80bb019c04a403f85821984068403d800a016201dc05d007600f401f8932807724dc01d8a44898f138c1958b69093e064a211c4d5075d0156041808908460152262c0ef010501b6036808d156a190225fc0210026379a254c4a3095204e2149c1dd023a3ddc03e424d849a0a4a248c6810d761c4a14bc489052e035a012c025161111860128938882b009451643fd804a19921e5c0250cf10ea601289f4871b009433b436b804a2ada1b3c02507190d7e012836685d300942ef42e1804a187a16dc02507950646012819085b300943e542d7804a2a6a168c0250ac10b260128aba84e30094248426f804a1c9a02fc02500bd094601287e68483009434a421b804a09420e8c02509a506e601282e0832700941384183804a))) (q (q (ReplayFast.packedGroup 6 0x25bc01e82cf050a15142e9851d09ad00f64b7854b0bca15b4282814109ae152c2f2856d0b5a106c2128429080a265423c8505071e25bc11485b901aa174c05b803d03062cec1c6858f0a8a0abc28680c917262e545338aa7169621b44838b7915e6261c141818908ea0412064c1010192041c488891311ea1fec45988bf1202235c4468281031204161bc82110209041e083806510c221e443b88670c26177434a871a807b061c0d4819f035600bc080803d16ae29b443b8a2b0fca244410c8007005209fc0328ff6807b18542ee87170e321c74352862d077600f43fd88b3114222fc084828104320dd41538912807b019443088350e8a20a40148381007900be5c9802f172a299c50e8aa710da241c30a828104320a9c4ef842e828308a42a5817b16860ac414281830a76135c2c585b50972246209ac22916ae201c308410188e211bc48840c987761b143178f9f0e3617744c780c9174903d62a282c710fe099a06ac5e50a0a09d428e862281a7162c26b40d19116111c0c9405783ee0fc454b855b027229ec1b88056819b1cec1e585e0818f097c51484b3029102fe0e581cd030502d622989ef0dba098c4cd40b3894603f2054c6d313810296469817f16f603ac508811305c211dc1b5409582f2051c30f804680c7077c08d405d808a1a4c023405990b201dc40b403f87021a5a01dc07300ea255a017c10b020e1d72016c6010c0a16d416a8544800700bc01d814f02a2083c00181510076053c09a822f09aa0b1c0c382cf05aa06940cf81ab145e16d42d884b9080a00b406a803f166a0164052805d0cd2210a02ec21300ba20c439e87f700d211c4345405d8426000403387d30f4a1e5c30982a704f63e6202cc05d0e7a1ec402c879680bb01740318ac51086231c10c827f00521b42031cd9700c623cc03387f680c701a417d405d9062292452f8a4310a622b430982a704fa033201fc03b05aa16d425c8405098205441178135145e000c0a7803f000a08346d4403f858e03540d281ab005a067c1678187007e0864003805d00b21ee43da87a10f6e1254153806300ca2cd43a940638c260254031864d0f663e7c054405d8f361e543c9879d0f3e019c02e8613092a0a9c3268f9f00c61e64054c4fb0a7e17bc28680f480c70df4236867880b3086413d80590f4e07ec031875d052e051c6cf81410f8a172405987e30ee6134c3ee405980ce072402e403f8356067c0d282cf030e0b1c3a287370e861ccc39a821304f600fc286851d0a761d2c2f78495054e16e4145403f8a7e183c27d874b0e7e184c24a82a706fa11b42bd402d8216042439e8bcd061a04c4664829d1979000e0a881010076053c09a822f015208b416a81ab145e16d426084b90006042c0848730800706ac0cf81a505aa0b3c0c382c703160164001832706fa00fc0c7853b0c1e031c05a89d1133e184c24a802d01a502d605a80be818f1cc406384950f2102d601680b4817f11b41be89ab1032184c24a80670cf102d6236837d028a0cb4416869f0c26125434b403f935220a44e780d10f15000e1638187059e0b540d2819f0356016400189a91052282c4e78215090e00fa001c1ab033e06941678187058e062c0c784fb0a7627244d98823134a1e14307821500ce09ec1c08003141e150c05f84d31136119c05a892a831f14fc2f7850d0a3a147c26d85b9031e0a7c4d689cb13a20a943bf429f8b720afc0c7818b053e26ac4ce877b054e000c2fd865700b90afe0c78825105a206c39882a586f200dc153834f0d6e17ea14fc27b042a019c14f8a1b0f220bbc0018db8853f063c2dc828b054e19544da82ef1b310a2e309891e80b3062c41389b7139a269c50e821504f6016450484fb0a7e17bc286851d0a3e16e4511818f0c26248a02cc78900060e044e68215134e00b434d8059113e18e414b8651012616740378075125a276c0598b12845b00ec0a78151041f151c106c4fb05d5063e24984951435062e2068413104d054601d84250c220b542a284db062904060d4854509ba0402054c03b026a08bc41089c70212085405489f709f6261456b853f030e0b3c0d289b10a1a147428f89a3140e27e413d8613054e0e7c7cf84850bde126407ac5b90bf502a601d822f1042053c4fd840f021204d423680f50a8e151459d84fd0a3a1484054414f8aca185a09ac2290ace16c2080c22d026902a64d189f9140e26c44e3882109320ddc30982a70312085405440f5858e061c16a81a5033e06ac0d48a2f0b6a18444d889a313fa12e42028429138e1e0c410821504f6042c1bf80bf140e035628e860e817f184c15384950af500ee26c84df0a8a14fc27d803b017e16b42b2870281a711b420684b50d6a0cb2068c02d0289031e20781090efe1e143c8878300ce11b41be86131f4502a613d857a8077136429f84fb0a8a0b542f2803a814b02945c387cc814b0014000885e8123029403880370a2a02446ca813112590296511811715e90246152851501da365409885de80e31f8c3b987430f7e0a9c03880ec807f20a44fe878b155a2282017c55f1f26157c26b85490aaa154c2c385850b1217ac27d802f059a00ee2db8421084a0baa017c0bf0a8a14342f584fd09f60a6406385770bda023c23184c10902122450b85b7058a083401f802f01aa00ec3f78835106620dc33b89368077) (ReplayFast.packedGroup 6 0x13dc5c88daf0e02369a002c049018a01d40028d90805f1794281802912de152c26b856d006623f402c8229006e16d420284b90982296c11785d71e9e00ba000c0510c2a014c00080d30e7901464328065169d000638b87190ca21bbc0708863169a000435c403f807e01443c18a0513fa28044fc847501910146028809107021854029868d0e321bbc0708a2709262852028c78b0f0e03d43c7403f913a22643a7889f11422294249837902160142017c42d14f606b401e828d0b72116404f8fd30b2e0adc0db81b90306143426e8b19030e0824037803f00ee042c049889d1132227c450802f1149024e048846b0506014c38887190d1e1bbc04980e100ca20aa049c9e9136e0a6c1214091944228ac50c8a3908e2032203bc74f0e621e243c7806501a900fe05b803f021201dc049861901a61d6c3ac87650eba1d7c249809081a701943ee87d50fc21f34249811681271d8c03287de80ef086400080930c9a193c329868f1fba1abc37780e100ee0e0418780d312060bbc48740d3885e01945cb4077962a2a4c03b88f6807f00fc06240c98926037a062c7450e5a1d0439e80f50e9100fe062887510f61ffc437886910c61854237842f09263f7401f40c5870614e4376868f09ee216c41d87f700ef0a6c13b824280b300dc2f2803312de152c2b688fd0452140c01480590bae0c6c0628a7b09ae01dc293883d1fa503164b78029051a152c2f281070ad9016601b854b0bca15b44b78229006616d425c82b10c1e149c26b40378a9625bc2f2856d045200a401988fd0b6a130425c85d302f6016401b82c702a607b453d8f4f08b102461bc80b280e307844c440598bca152c2e9896f00520a342b6822904c6073a01cc603006b174c12b81ce806725bc2a585e50ada00a414682290a0616b401a80330306180c01bc02912de0a342a585e50ada08a40c185d304b6055a01ac331066e064c224860102f500ce01481990936068c0d08153058e152c2f2856d0b5a100c2bb850312de0cec19c81930c02174c0bd844d0f9600b425185cf03da06d47bc808902ca137c02480c9006a00cc02c803b006e219c7d6880c806f062c0328b78806701d4038806511121d6c01988bc806b012401b803900b201d40388065110200d43a84039809200ec01c807500ca01c201cc63d018a36ea01bc049006e016404885de806f01d40388039006e01943a640918076012406980ed0122019403a8d9081db364c6da834b1b65034e024808d026201d470040c981da177c05bc4d11b2d02ce20380518c2a11bc02840778bae174c25084590982130c23c85b50a0617fc039c1a50a89014634b8fdd0bb900fe0858409007d00f615d805e805f185423785dd09260de4265402d88f212740c94029932a00b40bd847912de17942a585d3007a14141c7856d045216e462880b30b6a1f2c0c9857709d614bc26f85930b22122c22684a30892061c0cf81ab009201cc13080b702ca0224014802f00b201d40388109076e0ee403280d30c2a177438887170e363e7c32886df00a21d34154876680a301441bd809304322272038c07100ee25f40198a9880ef00d401b894280e31f5403887a680eb1b243a0872f00721cd202ccdf5004237ca017c02f076e0ee401d806500b221e443b88670e8a184c03a405980b2184c06480770ac61ce41bd884c81931cbc40a880d00eb0dec346403b822215fc03b80750fd500a62dc80ed005e00a408883d31c46007471b4029845216d42bb838f0b7200ec203840d081e04d441a8745005214aa01dc19309160322017c02f0076203c03b884e81db386c0108e1c81ab11bc1de8fd90bb9034e48289211122230446e82a301d90326064810108e211bc448807711b903261de86c50d9a18bc7cf86630e36177406480d301aa2ec449085bf11b903563f485bf0f85034e52c80771275032653687e517622442059c54b0bca12e44ca802d02f611e42e9803d073601cc131833508b101ce2a585e50ada00b44b781450ba500b64ca85e50a0a0e3c2a5856d12de00b423c84a1032616b406a84d6805b26542f28505071e08a42a58b43050a0ac40c1853b005a034c48c403d8a9600f426b402d897200b201ec5e50a9615b401e85d70ba6162c06a403d92de0a142a585e50ada141401e83cd132a0e3c11485b9028211e42e680b7029e29ec0da826304c2095c0c1853b0352067c0d58165016602140c480490192393c1e685df00e601dc03a85b5100a100c08240c9879a02cc53d854b0bca15b42dc81510afe01cc0c9848b089203240c58059109e1ce442688570c260dec203868c8317019401d4073880a1094039418988f2127c7ce4165885209e404484a30325054653d80b3009202146fb8e1f1cc639740b2883914f2019445d414f92de152c2f2856d028b0a14083c229039d01ce039807700ea203440587eb01ea2052039c57f020e125c03980591096213442b8613022f0de4346410792aa254c4b080f589260de430a868c807b26542f28505071e152c2b6896f0452050423c803d0f9609040c9844d0942128c24e84490ba60a1405b8c510b6a15dc201888509d614bc2c98187033e06ac07a80490b720984044809b005e03240838065122622fc48088d7111a0a9c2d280ec820f20fc4288829020b045c2cd40c99c72008471e403d932a1794282838f0a96)) (q (ReplayFast.packedGroup 6 0x382c0b3834b052a369a01ac3a907560e241c287d111c600d422a81a906660a2419f83b3002637741c78dc48767004c6e94385870a0e241cbc0131b910e261cb83851cce39c41c283ab07520e246ce43ab870a0eac6e488e3066a376a1d5c01307550ea61d983a900d20ede0098dd487530ea447183351bb6004c1d9c385075601a473581891d2d0eae1cb83a9870a0e7e6fc839d801e37221cbc8e3066a062474e438f82c607741e9903085bb0cd474e418988aa238c132859709d2062416e82bb0ba90e361b2809515dd0e1600e838506ea0d3c0088d8f1bb60e2619a8b7b14222bbc31d833f10fe0a547a7815f0b96052a1c2c37500d20e0e0088dd48703137c469437f86a2074a1bec1c712990dee70382e11c1d0de66ea82e11bb90dde74b82e11d3d0dd600880171b750dc60088dd886af2bbc19a8ed086a33d7458383d10bc50d3e0088dd0868b007474b433d8696059c14a8d9e8677381c00c8e9684230cfc2158f6880d31884224821106c22c0c03482d106050cde0ec87d6865b2434000432982f2051a16bc2d71cd50c7673984d91ced0b5e2718e6484bb135435f86d883f339c41078e7483cb059c82441b7832206dc0f2412d825a04f20f5cb8104ba19bc0b981eb03f20b5a188c0211ccd0c3e1ea8aae861309bc12e4307950205cc3b78b8084df05cc5768aa504dd0c0616d856c829f154c26084b908ba053a17dc3c7100613bc175849d0dcd0bd673680151b910bbe1a1812485830f1c27782a104861fd2105c20b09dd07b62fa81ec836308cc0d842bf8a9e135a15ec0811572021a15bc95b0d5108d611a80d882f733940bd41058aaa041215ac3d305510ac61ea81e312d23ddc49f41b780be052a0c8c19104a606da157c8830c661f5a154c08d01210a9e046852c84170fb41f483dd078e090c1058192854b10f41e242a3867e1d5208dc11b0cea18d43248aa911da25a203ac49d00e90a7e24e86f285370f741af429783ba3db408d4295861a2f2c43e429189ba0bc2146c2cf03090a2e2a987bd08860ec2142c38914210a0e1e384ef03a20baa12dcf4f16f6096c283415186aa054212dc295011d042612d810885032be4508854084ff108c09440ff8ab603fa13ec41f083229ea13dc43b0e4e0c7a102c055095a128c102425b877e087e18982ea821305fc12d810906ba087a051c0a3011108a626a82750b6a0b341148ade84eb135441782750ad9069e0d3839100c109e62ad8780815317d40544277877e042213ac2910bdd099e0b38f3c82bb0b5c0a38aa5058e0572130c26107d20f740e3835105f221cc175426187d20f740e3825b82fe042418e42438a9a242423d82a0846b1be4324896884170c4417583850f5100ce10580330fb501a60bf862106c22c0c2b5849d08aa01a4117403b87e600ea0f6c16303d908c65c2814a845f017403089e5058e26fa0e3c3330b4501460e38050845b044c0bf83a916f508ae281851f09ad087e393819284330bac1c38320842b119421c421393ce40e2108cb0308f21882034c3610f8e0cbc108830280cf0ed40e1806900ce15c42b989f30e121fb2108c3e50325083e1e38000841b155c0c9824107d60eca102cf1b07de135418441bb81de3d4405d81bb051e1b2a07fc4e3075e03fc1d941fb874a2fc44b44109888604220f6c1e30f5a25e42c140f995de03941b284792072012c07c845a83a7077c3e4405f82d605dc02f858f0291073e254885c838306fc0e08aa3043a0b0c0eb41c9888610ec2b08a7a83730f343be41b7848e1ebc0c141b582be1aa425e814a82f702fc0bd41ab8be20a4435041a984c61b744718455126603020cfc59909560c220c7ca9503ca1b3c060418b868a0492080c1010379062614a85011709061e10f8225152d04d6163813481bf037c0de417b8d4228cc0b2c1e70305030e19480bb018611f436d415186c6064a0a7c3c107be0eaa0a2c11116ea0cfc119852882830c4c1ee8306823304c408c413b83ba07847484135834e2022096c22b162d045e09687770dfa0b1c102407d87aa078403e4111864a08d451a8b7482170b54166815d03aa0522084c43b0325041e1f18300820b18740fa810191c20702001c393000501ee03d8f77023903fe23b8b05098d03f61b0813a815b12ec05640f580de2b0a076c62b0af1038612a82b481bf089445b40d588f216aa069c4db06ad03261b489b8818b11e43e540b388f6199a049c4af0579024618681310a261c82003cf23000e0bd203bc01d004239f203ac41b0325001e78c864500f6001c08d406583ba1f2202cc391067900e60e9803880a71294253853480a31c24284403f872e1fca01ec419072a064a01dc3e3032500e609b8230806b0d943e8402985760ab42e94001805225bc146854b0bca15b41148001034a060c01c8607006900e6014800112de0a342a585e50ada08a40d281830a8a132401c85b4806f128c15780b901fd00ce2538916805f175c25085d2800b06dc41e82ab040500062f2896f00520a342a5856d0452073c02c896f0a9617942b68229005200dc01e80330b6a101425c8a5b11fa08bc281828d0b7229ec26b842d005e0ac40da826304c206e430780fd1632143426e84db007e02dc00280010fee1d6447b88f111ea23e447981090706124c0594005810a001400380510076366a028c00700ca) (ReplayFast.packedGroup 6 0xa2a015c20300563b4c1c280351da23b5419a80eb16f6243431d845b05d6130418a402b840600ac10bceb100ae3ab2106ce73041700446ee402b8056035a0e7c0111bc5035e7388e7500af284419a83c709de3ed4175402b8ab600ac0088dc500ae028627284d6805704dc00e801100560c346c7402b80de00444088d8f04a2374415480a1079a00aa050c279082a091c0e7843b1252028406b8898840b0d2c0b3829484073a0c0de8dcf0392004c74041c9818e153c74741c182a20c7a0dece650022373a0adc03911b1055e1e6823305a505060f080ff87aa08d2026c04d06dd034e016839280c30a1c1f1403f81de144201cc3cd016900ce132859709d200bc5c2824d0bce0ef2016c02d07de0eb40198361132e2c0c18184d505c60eba019c02d07de13bc7658033005a0c5c01c8205005a00e401f83ac807300e408a806101a30c5c1f54061875a00b410b83ef01de1314544822104060b1c159804b00860d64030403f81de229a01cc02d07de00fc01c841e816b131454482211522080a01fc02d07de13bc74783ad005a0fbc271814101560c4201cc287075900ce1d6802d07de155c106402d842e00e40e4802d088e0bd403b8039039200b422383ea805b00e41d681c90ab600fc01680b5048208a41ee80d101a6130c1ac840b037a092412a85ed03820b540ab80fe805b00fc01c81c90ab600b40ad821b09b6082c0de81cf04ae092c0e082d502ae060401980b301ff2904783402d80720eb42ad84e301fe05041e583e9005900fe01c83ad0ab608bc0ad84db062202d411481bd049209540e082d502ae060412083dd05fe0344023803f00423bfa120c55b075a29ec49783bf01a100ce26d855b075a2a5409c83c308260fa417f8241006509460988d8e843700e4114821a848300fc024420b875a0f1c15284ef04a20a6c1f482fd00ba0e44175415b8072156c1d6814104160f2c0de80d1111609040ad422f80720eb42ad84e301fe05041e583e901a200b64458413005a0bac17c822e85cf008400a8de4855b12fc777426183c608d210dc55b02b606f2084c4071d51014600a8de0807300e4084805104523b2c0cfc0151bbd042601c82291db901461d6836102420ab201cc0390ed6098402880a99cda01de0088dd680a309843b583ea807300e40cf8eb08073067c72a81090152067c03b83ad00720db41e682e109b60da402880211e1501460108f0d047a0142084c19f02123a3a0cfc437007102a61d5803880ef00e421b8ea080a3077427986f71e7d00e6084805100ee00e41148eb080ef014403b819f066101de74a80518212014403b83fd007208a40548ee31caa22ac0108ece8153042403b803904523a8203bc0771d3e067c04cc0211d9101de03b819f0fcd01de0cf80770452397c7818efd1cfe02a4782407780ee0eb403483111df901de1078e9c80a3042403b803904523a3a01cc3ad040e155c4e9845313de0f741f48099082640d415083c305ce16bc1af803900660144060821b0a7a016c1cc4077821210840cf8076884339ec0cf801f1ddd0cc601088e51cd90ab619086210662110c1174261875a0d842278324833f0eb41b086210642110c02e8391045d042608484e3075a0da4558862702fa067c29a410984c20ab4271820b0212008478442ad89c6082c78042618842138c1058109075a143408b866b02da2c040ab82611d3a008478342618e2629d4282410984c20aac084428d8bea13ca0eac14702920ab414681d4875b0eb41308109066a13bc76e43ad885e0eb421784231d9615dc1144423885e3b2c1078ec68453082c1e384ef04860f741f482fd0326108c11441c982fe09840e48138875b085c76642ab853a0cac1ae82d084db114420a41d7879a0eb20e0c2090bf9056e0ad82ab04120b3413641bd8ab607020adc1bd02b6075c162826c88931dac00f81f8888f156c063443d80323a8221cc01b1c0910de2a68f84885f006c216c0151b7510a65528bb2884b005400d80211b7d108e19c82ea840b0fbc53d855b1e3608144ff442189c6189a20fc4ef1d1d102625b840884b70cd451d420587de0812121c3c70485066e19a825a826b066c09a4219865e08621cac39509cd104e1df8872881f114405e4311803e0c42206c3350a1109ee199827a87fb0ff4165438789c21b52087c387021d001610e8004815308fc21b80a8818f2bc406382b31451034e06980d0881703fc1ee84e30ab61ea4068c0d1087e222a204c43f152a120c32043c5887e0f121fbc3f70b76131421380aa880f00546e944059ba61f046e84393802a3762064c4db06d203240bc8531008e051c1c98b7c87e70a540af859707d50fc65bb83ed84ca0fae00f82f487c7006c70543db86863da21e5c3590f5107160e2802680130234004420d875e155c78d843d07de24bc10643c184ca2c321dec0930ba5029e1a180a6851f19b42418288842703bc109426384c61b740778b0d051e3f2a1ddc01d002237aa11cc0db0ead06ae1328597126213a2017c5e50a9609942cb802f0ba6183c2a585e5005102d622980b50dba3f4c1318239043a075c2f481aa841b0efc10643b980aa0eba1d5c4db0c4d06567b9868703290ea61eb81e3147d0e3e7c3893e832b077c0ca8bde8713129417f8372806b0ba401a8dd9002600d474d80351bb206240088e6e870b)))) (q (q (q (ReplayFast.packedGroup 6 0x741cb414d9b4e05346d841bb802637120cec0ef12962a220c0c0ef00960dbc0ce818104aa0acc0dd42f98326204c17580c5872203141b742f7803e39ca16ecf230e4109861eb8260857f0efc13f83a7015509e61778e14844f07cc0778a89044e2782001c27900060aa674c829f802a374213fc28909861b1c10942798042000c040427780323822134c0151bb505366d282ef1b5d023e6eb82ef1bc1000e0478edb0006015c7714003811e000c76d8ed304223b942018ee2811f023c0a683b31d29053613c8003029a065c120c33511d5065e02b833514222dec0cd828504ee0bac7da86850a4a09fa0a6c14d04f2000c74d82111d46100c750414d829a09e419a819712ee26541428072832f065c11ec0131bb1065e13c80030806004c6f18de1047a0f4415482d282c70f444f182f6829b004c6ef402b83c208d2001c02b0482000c01580131b9d000e01580350006050e0098de280070afc14f805705da00d408c82ed062e000401588ab047a0afc14f833502c600d40478a1116f603ac19f842b0b8e050c29b8285050201cc28c82db06e60b1c167840d079a0bac134860d161a000c72b81970b41050e19a8f4f0a0e176c0a685c50a16050a15fc25700550a7e015829f1dba3a3c176803502320ad65bd819b08820a141408073059e17b4206429f9dba0cd4165801d1ce900ae7408e9f053e3a6c74e8dd11d4200ac0088e6680570cd45088b7b01d600ac19f83550856110416d8a7f1eae064c1758e47079a109c26242a988562dea14fce9d00ae3a82136c317048f0bb4000422b80aa0baa0f2c34b02ce1bd20d2c34b03c9023e17681ad062e023c00040b3882a0ba4136843b01660aa206bc2031ced023e0d2808f01ae08ac1088e9b003a39ba115c08f04550696123804f1dda3b7c19a8ee9132a05ec0d28976848f023c06b804f0b72046476f408f81ae06a40278247011e3b641088ee0811f06a406b808f0a9e09e45bd8a1108560cfc14f830d05e61a9c372870b056a084476942b58bea145c2e185370bb63d3a14fcdab1b4e17d41e88a7f1956366c11986ea84f3095c74e408f9dba2dec0cd8281034a0b3c047840c848f3a8c0098de081af04e412380d684930f5c11a4247803a0d3a115ce71003a3a7209cc3d908a2070448e8a950272063c20487bb0492317418f84a50c81085e19a83210a3e066a08cc33516f603ac22d84c1098611fc38140b3866a0c84141803783360a1443f40018232000475b8ea71d763afc19a854f1baa2bbc703850d00320ddc06380111cd5000608c80b31d5200dc7638ea91d96038c7668001061a3692000cec51d520f442a7892713261aa41da86bf00020e9456e80c701173a64040c0131bad00de2ad8e871d8e3e047658ecd054213bc1078da5079a0b041868131099e02445cc8e4d01160764040862901de00da059c0b3042e3ac40738ead1d660cd4577822b1c09085e059821701c6091c1258aef066a095c1c68e9c84af004c6ed424b84223832123ce13045f2bbc19a8ede842f075c10b822b8422003c6ed421196f60844508421781c61434774854f057e031c18e8203802237820ebc01912e102ce05982171d550586228812105960cfc3dd81d705ed02ce0598e891d1e3a2c20f80e3066a090c1418a10816702cc1018161003200746fc8aef066a39c2059c161071a092c0598221801e3762059c415087609e4123855b006a038c05983c709de242410c829f15c60cd417540b381663b7419a822b1421080e0b082031c060b745774203802e399a0b0c26d1b4e09b41018e9b006a08840af81611c1603e472784cf01c63b5a101c26d045d0466101800b009a3adc7548ec90152046474c80c70453153c76541199b4a0c3408c82050cea382458389270e421a4476683cd04523932106c4f509ce010a026c04d04ae0832145c00f1bb9095e02682030016095c735834507363aec735803505160cd40758b7b0c76116c43f82b48517005c7034257809a080c12b816305c6284419f829505150b8e00e8e7084af080c02682570015047e0a3814b1426047c404425784ae0a2c17c833f05c50be650882a885c700d41cd829502be0aa40758b7b0f5e116c14082b588f63d3a154ce71053700446ed428b9b3a00446c74257869e399a125c3751bf10136101800b009a3a9c6d0830d1d5a28445bd8e29067e10ac6e982b505e63d5c0078e490d5a0f347028f73066e2a22026c04d04823a7c063854f1dc509060098ddc809b013401a83b71d2e28f451480c70332153c140819b1d75013601a804d0496090451e8a29018e06642a7828103363b72125c24b02c60c3408c82950cea0cfc5838a11124e1c843488edf079a08a4728424b8026363a120cd9f1d3a28445bd8e27067e10ac15a8f691eae391c75183cd045307dc544404d806a01340158a3d1452031c0cc854f030a0a04161819b170901360b180191b220a545508e0c80570cf4701400b840600ac11482411d6e3aa4764824b1c12156c00580c71d31002e6d28131061a058c08c82950cea0cfc31a8e2d1552002c0268e4c84970d2c0b382951b4909060158203045211441368b7b1d5907062288a950272105c1e187bb038108a675c8eab1d8a3b4c6d382291d3608be063854f1da908a60b18221852a2a84768402b815200ac75c8ebb00ae3afa10dc3c70432) (ReplayFast.packedGroup 6 0x36c404d8e92817b3694743809b82620a5a042c4e1060e19bc06d877880cb0f4c1a18da5061a02c474381dd03b500a600180b100520cfc024c69d14fe2c1c2158b7b00ca3a2a014c003016201bc0d68321064a28441978adb0856139c38280290d12042c31f84b90946026c024816b02ee04cc10084f10bbd00a61928321065e0a3422580af1db900360068007017a07541b481b115fa0634001812d07d6154427485970356066421581851eae0b0c15d82b903fa00a41e681590b4202142f28298825b36940968e8683ab000c05e80b1000607547268d9b1c8a0d0c1f941d583aa007c17a826506e107566eb8ec70022093c1e082f4817b02f41ac41b19be2006c726412d840a382205ec0bd1c9a033e00a8dc4817b0da405e807705da09fc2158f57079a02ac26084b908ad02f619f83431bae004417a903906de02b44f284c308ae0a22006c007001a000c0c48035017a000c0c48035019e2bf472240cf819e399400b8e00819f13840ff80cf070e2ca409682bc817b02c40de400d8006001c0068e4f017a058e1108e0a817b369c0d680b11d12027419f835509ea139c021815f0529027603e80c2801b00340034083817a0c8a006c00d010602746f88149801e371204ec003035a022404e8026825f0b0c1678185154903ce70a800f1bc5009e0138e10813b0bb407981d50232042c097842b1eae0f3404e849f0ad2116a04ec54909ae046408583210c7e2b6c25c84a3013904be2a484d706460c945ae8adb07120dcc25c84ad013b2d9c04e856f0b260212079c2ed01e610ac2258f57079a03c40a48a11025d05261b984c9014503c607880b90296186c0a4412f86420a341978adb015d03ce191832516ba03cc1b94089867e0d2c5088e0c8107003400180551cb2366c72280891c8610d4041833f02c63952044ce59001a39146cd8003011204bc2158163056a39420b1c549052a0c34179815f0d5239440a5890d036104be5bd8e50815f15242d6830081130cfc041ca111ca1015600181ad015e030c19f835509ea0d8c2738043025e0f3402a80890146020c0f784c113e6017c22d8b7b06462b6c2ba8edc825f057c05781ad0e1e3d5c1da842b16f60c8c0858adb038e017c1f38089010607644f990310aea3a3a061c3250d1218fc25c84a3014502be077824d00fa0cfc1aa836309ce010c16c81ef15120f341f3837d1ead01f6190836f065e139a006c00d0073100c013c00f1bbd003600180b108063842003c0030072003403e80070b7204fc76b8ec503c20f5c1a188b9147e14a435486830dd206bc2c182730bee007c00d8026800f0d7c1e985b903c204bc1a18349068206346698ccf018636947438195000e1ab436186fb0d021a440b18aeb074a16044e08411052602bc10a412f94fe1ff429480af046604bc17a418d86860d2c704412f94fe08e43fe40c382e6165c03b407d80fa3b6476b8ec506861d1a03ec2ed00de0ffc0d683d3014e078403e820701862b740c68af6818701bc0d68207014e0f4c0618ecf1d260d0c53f83a9122a14a2061c1e105da01bc1ff85f5034a2bfc11980c2814f3bb44c08ecc80fb01f413c8b750466069429483431d9d01f61a5874700363b3a006c003047e00e4001800d027601f476c8ed71d120f5c06c81950df501f609d800307a61c1c7b98687036608cc0a5815f023a3a4c74885b300f90036001806f001a3b6476b8747028a0d2c705400d80060f4c383864b001a0cc40f0807d0b661f6470a407d87a6000c38386870c962704108835100fa08cc37c80db029605244478e79049a2e12006c6870c6e01bc0b98b75028a08cc6d78e330366023418681d9001a04bc0934039800600e411f836d00ee000c11f8265014e393c762837107c5029e0018265014e395c76683710036384a053c0030b2e057c13280a706e206ac21582df05363da2053ce45014e39321b8c0ef1ea20934585436d800600e411f836d00ef01dc17a436d847e09945ba835886bf01447664359867a0cde2168e0885370d0c704423f847e080e1b8820304220a6a11fc189066e39ba0f2c2df04f101de00f8076807300e41b882030022378c21a823f11d1040e0f28e868073040c17a834f06b200e21a7c35f1c9d00e61b48003035a0d3c7768ecd068610c400d8f570072384a1a7c003035a0bb41a780b5070a0a2425b836c870b127422b836d89820fe21acc35906d30e4c762435986b20d7e72b8e5905de39321acc00305da0674198834f867a09e613c8e08867b006c18ec00f1bad06760b9827f0d6603bc02189250f19040e0ce8e4f1cde3b5c76c8003035a0c74744810303be065470586fb0072036218ecdd9001e382c35980ef06aa0c720cec19d066f39dc1088e708663384c0e9c00f1bc106760018331066e0674108835103a63a2a19bce5706fe39120cec1ad05da37840078e13016a03bc1e6824d0e0e2c343438233036607640ce84a501590cc618a8e570422394218ac003062a0cd41088de1001e384c077863b063b139c540431585da3b7c6ed8ee107a20d4418a800f0bea1be425c8e0d0b0607640ce4315851a0cfc7b4842b0646071c079c0f301790a3619083250896071a0d2c3d70519013617683170099040e4b5810303490c461eb86f485ff06b4000428f851e0ec217ec0191c010ace05f8b22802700640098dba84ab)) (q (ReplayFast.packedGroup 6 0x2b4168831e81773b0c0868ee0816700dc0598ec9006e001c015855b0006031c17b40b3800e00ac059800280db0b1407d40378056000c3e08037085e042c0994037800e00ac2ad800301ba0c5c1a18015003e00dc17a825f15e216f40ec8dc3038637140c78d8f087e2a1c05d80db00da06e451f40dd8056044406e40378056001c001811f038200dc738411f809a0bd2088c003000e00ac35180c3007204440ec81e7036e047c1a18e51029a00546c78de10492370a08fcecf1b4a3b3471682491c9904460b9855b15e2049c0c38135027900ae0158055000e0ba4015800700923b8a012c173004a10a207bcaa500a303dc135404984360122015c02b0006001c2248003000e0ba43b580a88093015c088811e805700ac02880d1085e000c00382ed062e048400a812d002a374c6e78dc51bbe077427783cd009104b627083091bb50146028802a80cb0e2c2734051885e0c5c1f58343062e001c0018153028a01941a180cf027604b402483d700a10516176814482a7000c18b82ed16ea08cc0ce80cf00a214a4203402596ea09640b9814705aa0684012812680cb3a0c75a8eb300ca39220a6ceed1b6238d411d83d70d52191c4b4412d9d261d1c74840d987c20be2015c007005603640a6855309ae1384096414d81523aa4003800305da36940908e4d01623a1c71681dd055d048615f8a2481b300ac0018007006e086c76e402b81b20484767802b02670c74704402b9d9a3aa4001802b1c9a06941eb8233111e2dd437d81951d0d00ae6eb8133000e3b34754800305da00ac0a2c27f016a139438f41218006001c01bc057006d036606c810b1d8d047e176814482170bb400380bd0213114409082cb16ba0dcc3d1840e81b3001c00181091d8e3ab4085811f1dbe0bb40ef81950df6051477580d907ae39420a2c3c70a9a0a84277827b09ae110c200841b04e9047e0888ddf002239d2088c3c7054213bc13d821908860f840c9410b82c21ab40ca8ede8213000c00381091d8d00ae0018e2d05da36940ce8e4d07ae00aa084ce8b16ea05cc0f58aa507b209ac16282c7027a13b207dc2d503d20aca06ec1ad048d030e54f803902e604440a38a2910120d545be40bd86ea0e7a024c3431e2e06d4818400b83b207bc0fe88db02a6060a003c00700160152006caaf05ba1aea005c007001a000c00587c1062e06b417680bd0092000205ec00300160c5c0d682ed00720002053c28b1c1d024e00d8ec88017001c00580559d9200a600a8ddc8017001c005800d9c1e001c145400b8006001c7578ed30016394c0068e8d06fe3b9401a8028801b394c001814501623b92005c0071d5e377400580111ce5002e00380031da60624077807d06aa139c5408e8d06fe01547724007800e002c00187c1000e0032047cea9027e0054202400d8006002c08480351d062bf40c482031cd1002e006800b06d101be2aa80c680cb0f5c0f182b70475002e0068eab05da0c5c032808f0016000c54f804f1c160d2c03780031db20bb476b83ff0c120f5c2fa831102be052c51480fb1cde03744c8408f80ca01bc0018317001a3aac176800b009305cc5148119009101960018317001a0bb40058e4f1d56376401c800f1c1500e608f80bc801b00e4006808f01261554001810300ca091a049c065007200340478003014e0534049834313023c947b48e9305ea10ac1d480db08bd024e7678e8704c238b2032c039001a023c00180650d4615540fa818d15e22b7453f408f9d6a26047544065801a00e40018065011e0bb403783ff014e0f4c001810b069a06340f28ecf08562b742fa845f01262e0a047c1730246023c5148132801b00e4001800d021215540618e4d0207031c1f540c3801a00e40618109000615540fb8af105ea0bb400f8000801b030c01c834f00ca00341af82790206048a006c003009a0bd456e800d0022023a081c3d105de040a099c01105e9048e7678105802a378a061c0390006030c27081051c923aa437f843881870d3c03280c306b2047e5ba817304de064454582250245030e1ac80bd83e605cc3378a8b024608940ae40659d6a3acc1778ea880730bb418b803900ca00040018403016202f2032c039010a01941364089862e0002042cb7b05462842032c003007201bc0428065039e3ab402480891eb102160378eb300920cc2032c003007201bc75680491dba153c12580c7073901265ba817304be047a01cc31705da000402480030162013c01c8e0480930c5c17680490001013612f83708093000c02482ed009a027c08c404d84220212024c003009a3b7c72881cf00923d62026c065009902167598e571cee2a7c0f980c7145228f47eb84d508c1019672883151ce1012619f834b013a030c70280850a9e031a006ceed07b63b3a003c065009200340038e0b069604cc74481dd118a059c3388b2f0dca2cc2099c4031da90126032800d000e01241ac410b9302006c70a40498006042c02483d30e0e3dcc19f834b064a380421581dd0b1a1c12085c403017b021453f842b16f63b72042c34b1c21019600680070006021405880651d12026e01a836880cb154405883d30136019434e8a7f017a1a9c21584330dca0bd413285970a36176204dc189006a06f2042c003010a369c0588e8903ba1f2431a88831c5d021600183d30052019404280bd1302) (ReplayFast.packedGroup 6 0x13600e807700dd00ee12f8a3d00ce052a00ec017003a01bc026842f00de007400b804d001201bc00b8115007604ca026c009010201340358079019e25d400a8dc31b1e37842aa8af103b2094408d408189aa031a03cc009009a013c6d28e2d1c9a01e476684df0aaa2bc40ec809680f3078c07f406b8246013e12f878109aa234a020c04f09c609c454f8a3d059205a423080411fae09340b2401d802e002400e81c88077097c097803b046228f200ec017001200cc217801c809f097c0f9857d025605c4394401d802e00240198133001200cc035806e802f005c11e8e9a802f007403c804f1cce005c7014079803a10940278e9900de00ec74e404f803a004a01dc17f01b9007601d80d1007601bc00e8e99021a3a7200ec06f003a0bd408682e2807700ec14f8021007701bc004804f00f2389c7528e811d320d840548e4701023a8c26f803a81030f540f182351b3d01e6037804f028601e405d808109be0d8401dc997060a05fc1728947007502ee05d80db1d9a043476f40db87aa07b205dce87021a3a2a03cc06f00f239340868e5081530d840c0407980de013c004818106c20202027c07900de00240108ea509c6013c7518ea10a9e04040ec81f311b20f54723407980f2004c085407980de002403c88870fce3a6203cc8871d9e38b4271804f1d9a089c6d28e4d07aa08d40ec8229020101be004806f0f8202cc03c80711d2d01e6004806f0f8201e2047c01d1cd501e6059806f001206a41a28e6a80df02cc75c8ec3005e023c07880b300f2002405980211d2e01bc0598e851d8201344ba8e4a811f00bc03dc2ff0011019e0cc8185152228dc7eb402f816600240178eb700ce01e600d8e0680cf3adc0108e9701e200ce0b98a28805f02cc07d80090186019a004c0b3005e00240168ebb041e3afa017c033005e10ba019c079005e01ec0048033011e0c740bf803510fe3a2c19a89771d1d023e70480351c0101e603c802f084901e6017807b001200cc06d8035006100ce27180bb18a2138c76e822d066a044c195829d160a043a018c2fd1d0100be03d80f3005e00241438e83006a023a017c00900f603cc0548317005e0bd400f80a8805f00c4473802f033d00c61438e8b1b520a1c07a810509aa137c718859702be099404f813f006216e403c837100663952082cc511db902a614380f500d236947168e87015204fc01885b9013e09942cb837102be01e472640fd803e3a6207ac09d006a3a22079c07b001201a4154807b001201a4069c021010102ee2e88eca80f7019c0598ea71d72368c00480bb01a63a1401a8eb700f603c600f8e6a80f704fc0188e2b0b72027c132859702be03c403cc1dd011a3cfc08e807b0cea19cc1e786490d0601e40e281ae81e30dc472540d3822a05cc0f5859705ae034c074c01f1d6d034e75d832d1d7d01c60108eb6801302cc004802d00e200b40598025005a0f6426b854d1d7d03060168108815f005c7354025804a3ada052ce0b00fb005c737400980fa0dd4004807d073d02760698ec480fb01f4004807780ee022e1b08b030d120b94181408385ea007c1dd407d81660024038c3831cd500260048407001201c4045807d002a363a03ec42f01a601f4082826902aa020c26f8b65033d020e2188083002a37844ba81df02b63712041ce251d22050472280b502ae2c3203ec287085d01c600480b3004b00546ea4009804a0024702800f1ba500260128163004a00240458071026601f46c8800f1b1d01f6079807d025e05fc04e84df014a03041ae808308822b8c0c980af004d030626f828d0626041a04ec331013a05240a0800f1b8502766f781411be1020e1ae8323090e190203ec12f00fa02741918b7b10aa383404181d2813b01f41ae817f088203c418d819306260f9411540838646121c060800f0466099c6e7407d851a0c4c4ae4071826601ae271817f04e20b241ae806b0082020c220836703260dac10f406b89c60b241ae817f00d60c8c220819306260f9414e406b85560f940e340258012022c01280711d51009600480251d8a04347684025804a0024045806b00e238b46d280711d0e01f426f83f71c9a077404bc131023501f60388e871d9a17d40ef81411c9a03bc05a807d079a0fd4215845708fa1dc4169407d9ea202d411983cd1fea06ca038c17f06c22c0c08688d307020a3456d84d506260c0c07e89091db901ae7678361160604344698381051a01f456d8eeb09aa3bb41e48e5907aa01c2012c009050e022a004c0b31d6e022c0598e2b00120092033c0b3004b381c011c00f1ba900260598ea71b463ae40128e8501d210ac22080971c9602340ee87c90c6a190c3248f5d1d7e25a41d180f50a9204dc6ea813100ce0024011806a812f0274077837106aa0544126823309ce010c0af82d91e7e025c5db40e986460c945bd8b5d06660d8c56d81930512392c0ee87c90c923afc4b480af01e900960b98b7501d20d542738a8101de28d45bd80248117022c14f8021011502ee05980fa8117022c06d80b3067602ec085c9711c0502ee0bf80bb01bb03ac08982db0569036e13b8e9881770064706408b81b6022c05980bb01f60d84086817f04263ab474e81bb11563a2a06dc08b0166036c220844b01ba03ee1db8e9681bb0d840bf84e3060a0c4c0c940db96f63aec1b084e3060a))) (q (q (ReplayFast.packedGroup 6 0x2c064802880c701bc286806280cf3a5c03380051d3d019e3718ea080c7002c75d80c91db5003e1078ea08013003c033807d03be023401283d10012002c03184f909221aec04883a5085603946d2407d8012002c26c822f1d9900260108317001e002c046806700c6009426d84d900fa2ddc119808101ae09940048eed099a395a004c2650011020627c868117bd01f675183d103be13e424880911b3d019e012800f011a136c26c84dd0102000403380851d46021403e8ea50862023a03ec0851d2a002c047843305ea367c13184cf00f9023e1e883a50d763c8c39080851b3d019e26e800f09b60004040800b004a023426c8b77011e3acc03383ed1d69019e1e8800b02f20494557801f067e1aec17a8f232072249c27880671c91023e00784dd09b6000426a80810205018e007806309b602040078063006a009404684d9001638cc71a808b01ca0f440ef8e2708563f32031c4db00c602147134063811a009426e84d9001e018c26a8e2d020638a2031ce33016e077c1e884d500c6359433a867303863d7434186e907420e945ef85810b060ed411985a90b8209742b88e40804b136c715808f09b60092047c00f011a136c26c803500163b046d1801d02620ac4725400f89ba3a2c26d84dd1d0a023426c84dd011e0cd457782111bd2003c70c408f89ba3a1c00a8dce811b0da41ab800a811705e45bb808b06ca039407c889281172bbc1b280e502f20ca42e68533008e13fc4a4404f82fe013c07582db0225021e04280d305c2002c002810d1db50216042800a801303bc0044085806e034c1b28a1104ad020e0738036805f0a3c077802f087e0ee41d380d881030c5c08a80008057221401b401d8056039457780f908f21f3c00e402b86ca2bbc072802b042501360ee804c80fb371c00a8e5a80cb07747a14043809601940214067871e0c3a00cc01900cd01ee7b088ef1cad01e63ba8caa80ef00b40454031805a0272015c4c90189009e17382ac803300640184023802e3a2200dc02b0025005e00b80128017002c00d8e0b004e0bc42178e0907b202f200dc01b0026002c70080051c1e009c03b82ed085e008a03bc00b000a0dec19b40239c12039c17f8e1306fe381200dc00b0036381c0598027084a3824073824b1c25006e0058e0305da00141bd80308017002c00d802280e7008474b401b8036002c0028093001e0de200dc01b05c20c72027c2e10226096c140804f059e28c2005c0730442006c0098079001601dc7488e870026084474540798036075c00982ed0002002c03b831d06fe074a03bc0e70165002e0098e8f001600d403d400b887a004c747807700f201ec05980731dba06b4176821709ae28445bd80eb033602142ae8119067e0d4c291842b1caa25940aa8f570326002c1e689bd010d01ee00d8eca80f301cc76a407780ee02cc0718eb080ef004c176807300023ba476a818b1dd501d602b807480e7004c19e8073048200d47454073867a01cc03b80758a9a0f1c15084d7043209ec13a807509dd01de76e8073867a0cd416580bc80c3006c743404f9e9e0a14027401380e60184059803f0026380a039c06101660064007803f1ba10126174804880c301cc19d8073007e0182039c42f00e60b840994073800a029a01fc4dd02ea1b84076877702b900c60108966805700ac18b8073007e0faa015c0770062005c01582911d9500ae00b8077006200b40154031802e0ba400b8031032d00ae0158eb680ef01cc0188ec680e7005c016802b00c101c60028ec880df001476d406b800a3b8a003c0071d2d01860028ebc809f10340398f4e808300147734039800e3ae2017c49f0159005e00b8287005d00ce0b980330072189426a8b75028e2a9412988090346060c0f380df024d00be00b8469000e00ba01dc0051da5005e01d88df000a3a7c44380988013002400b8288807700ec02082a8809b0f4c0fd40418076034a01fc6f109ba05f401f8116805f00bc75e403b806200de00280b31d7900c626e836502fa2bbc02381a70251007622d84bb06c627aa00bc38508ae12e40554009896e13041fc80a2800b14340048005003a033400b401d8a1a00dc002802d001200747038031003600ea018c005005a143401b801d1c0e02bc00b8005005a143401b801d1c0e3b0c71580090ab6030412f808115e23adc1a686bd123a07c40fa8347083a392c3048ec10bea21ac0468da2803b005c002802d0a1a00dc004801d006239ac00f803b805a0bfa018c0050a1a111c004401d8a1a00dc002802d002e00242ad80c3018e0fac75b4017800a00b428680371d2e023c2868037000a00b474b801700420014016850d00f5005e2868037000a00b474b80710a1a001409c8008800b005c00e8e890136005c1b48017003a14340378005001200c404580a48063013c01d401d802e14340378005003a0184762401d802e1434004806f000a0a1c705804100f9005e2868009000a1f04286801d009a02f2002c0050062005c033ce0300363a6200bc03101a50016286806f000a239c00b400580620da40358067000a389c7408ea31b3e391c09882b0800b1434004801700ce01ac00280310fcd00162ac8fd30dba087400282090e120382035c50d0062002400b8263010501a612a80fc80631434037801700d200d401880678a1a002403787ab002d) (ReplayFast.packedGroup 6 0x2c0238eca802300342188eb10002004c00580b316ee08cc4778e548013003400880091d650056000800d0045004600a800f0022002400680010026002c0028ee51cee011c3b48b771d9a3bb4119843111de008c72b401580120004005800501923b92008c0031dae002600480110006003475540118006000400981df0012002c01d8e2f1cde00c45bb800f0466369c0d986810c8a0a9c02c8e4e80130044001800d0002002c0028e69008e3abc75480090ed203245bb81791d6a003c1198431024a0f4403c40118002001400880550026002c0648b77001e08cc04040118026001c1bf800e801b00340008011002a002c00387c1002e00fc0208431006601aa00bc00d00020bb403140158002005400640118002003400880158192002a008c00300750036005800f0002003401080471d96011c1f5400d801e153c05980030055001e17080188003000c74d80030036003c00b80670016001c00a8009035a3d9c0008ea501c63a8c00883d10019006e176800506ee0aa200ac003001e009c154800b000e389c03e80391b3e10ac00e804d1c8d003e07d8037001e039c75f400f8006004c09f803d00860bd475b8015005a3a9c0078ec3086200dc0058b7704663b040ef897b1e9a392c1e6801a8087000c09f803d01d100b6001813f001600f475b803716ee097c1f5401580063ae2008c0111b4a004400a8da31b42007c17a802184be2ddc0594015810e367a008c089002e000e016804300420054008845100050046008801504aa3bfa001c00b01ca000a021c021002a002c39280028043011400a80210551008e194817916ee017c07b8042802b00440248013001600b40598b770466008c0258065002a0942025ce55004600b403780b3001605e45528b77009e012c1ad820c809740e4028804a8093013c024402d805a004475f404f8ab6008c18b81028047008c022800b071a02ca024c0111d61011e1c68018808b00447654023805a3adc00c838d0015006600980350032013c01b40198166018a009c0130016015c0248023008e0bb400c80451d0e3a0c04b80090ed22ddc0bc8e9300b208cc2188e4507a625ec6558f4d1d2218c42f981d90b4e167c029841b07f5016607781790085015e02280588093008c0228e870f823a4c21880491c02011403040499d163a3c019c54f00660b1416a82cd0d7a072c15980930466088c2ed8571076a0912023ce850016032404640238032008a022c013008a011c0088ef6808b01140098ef3008f0114011801301310116022839b002d01161cd800b01160232012c06f0049006e00d80b48073002c072803680630b84018402f805e00e201fc00b019201c201ec00b006e022c74b402f8116002a015c00909ad009e0428e9480333a3c008c01100320aa40698011802216e403a4019805e00ac0138019005a006c04b402f804e15341e3802d09de00f4150849d007e0bac20c8401005e002a01fc4ef004e15341e38909002216e403a802b007e3a1c11b8329129d00ae277802b004e15341e38909002216e402282370652002a022c027078e00f4150849d048600b4175828308320e54200836f001500f600885b900ea009c160402b822a0114013c02d0105006600c80270436023c0344027803200f40e581cd078e29ec00885b90a9a242412185ef00ae06dc03f4019805a00ac0d6802d0002012403680270a9a002c01e83c7152a0734365805700d2038405f83c514f6127402283df03260ce402d82eb05060c2c00c40458a9a00b405040278a9a002c01e83c7152a0734365805700d2038405f83c5085629ec24e80110b7214ec071816f1212182c01785330bb62a8c19f828304660c9c02e831880332a5453d83cd0032011c022815f017218a40ec86c1004d01b61e3803d039a29ec00885b90a9a2c9c2b6806d121101260d6802d01120122036c59109ad01a61e38a9514f6127400885b9005a0b0417d845d029e2cca024c02d009200b4039405d8d621c342e24049810e3bea01ec3c714f615342b88a970836088c2ca85b4802300b4008802b852200da008c0111d26004400582e9078e27bc2a682a1075e0a94222802b03a200f402e8047144a012402cc09b1d0d00ae17483c705d60a9410780590542035401580468093006c0b6817a805700b401b817d012a009a008c54d078e00b400889ef006a002c0fc802b006e0a841d789090b962ddc0344011802200b476140119b6215341e380110d5a0ebc1e68720802300440248eb51ee636c43b68eec809315341e3802d010a29ec54a849d12120244200806d1656032c0e68b2700ae01241604091878e29ec2a6827d0836032c0e68b27012201260638ea4802300b4008809d010a012204ec3c7144a004431b80a3013a38ea051cdb11ee61f5c0ee8e58813b0f1c5128087009236dc4418e6080933a94024808f05e90046008801f009237b204dc01f12a1026602b8e8e812f02cc7424093830627b4159409180ae0bea047c54d018d01fe27783c70a9a2424160870915e2097c03f405f80be068c38a405fa0722b8438a40338322052c02f81be8027004c0588033003502360028e8c80fb00d40078e9880cf005c740400f80ce02cc037800f00123144750400f80ce01bc0078e9c80df02cc005831707e1019e033802580c601bc01b8ebf18a2083c012406f800a)) (q (ReplayFast.packedGroup 2 0x1ea002c001000a002c00480c90415000e00180010026002c004809f006a022c03b8036801b002400680010016011c00f8ea8800f000c0008017000e00ba00bc009003e000c7624009801200040058005008e004400780c9005200fa008c0030002002c02380b3110a00540738369002e004477540178002) (ReplayFast.packedGroup 1 0x21c00180010026002c003800d000a003c01b801116ee08cc00480811d99002600080130016001401b8b770466003c008800d000e00240128433002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28070 : (runProg 6 (evenMask 217) (s28070,get4 s28070 0) p28070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s28070 := ⟨⟨⟨⟨⟨⟨Z158,Z4920,Z158,Z158⟩,⟨Z1407,Z5378,Z1407,Z1407⟩,⟨Z2240,(R Z6070 u70 70),Z2240,Z2240⟩,⟨Z3249,(R (R Z7082 u18 18) u82 82),Z3249,Z3249⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5059,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5530,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),Z6280,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3555,(R (R Z7489 u18 18) u82 82),Z3555,Z3555⟩⟩,⟨⟨Z775,Z5166,Z775,Z775⟩,⟨(R Z1812 u97 97),Z5698,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2780,(R Z6438 u58 58),Z2780,Z2780⟩,⟨Z3861,(R Z7682 u58 58),Z3861,Z3861⟩⟩,⟨⟨Z1196,Z5287,Z1196,Z1196⟩,⟨(R u48 Z2048 48),Z5826,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6692 u58 58),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4787⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4942,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1445 96),Z5401,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R (R Z6114 u18 18) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7188 u18 18) u74 74) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u5 Z620 5),Z5082,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1578 32),Z5563,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),Z6318,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3619,(R (R (R Z7509 u18 18) u58 58) u82 82),Z3619,Z3619⟩⟩,⟨⟨Z969,Z5192,Z969,Z969⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5729,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2820,Z6488,Z2820,Z2820⟩,Z3881⟩,⟨⟨(R u96 Z1238 96),Z5315,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5857,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3048,(R (R (R Z6795 u18 18) u68 68) u82 82),Z3048,Z3048⟩,Z4813⟩⟩,⟨⟨⟨Z346,Z4980,Z346,Z346⟩,⟨Z1486,Z5417,Z1486,Z1486⟩,⟨Z2330,Z6156,Z2330,Z2330⟩,⟨Z3413,(R (R Z7291 u58 58) u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5113,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z5597,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R (R Z6352 u18 18) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3704,(R (R Z7537 u18 18) u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1044,Z5227,Z1044,Z1044⟩,⟨Z1983,Z5751,Z1983,Z1983⟩,⟨(R Z2888 u116 116),Z6572,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4743⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5338,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2165,(R (R Z5954 u68 68) u70 70),Z2165,Z2165⟩,⟨Z3121,(R Z6893 u70 70),Z3121,Z3121⟩,Z4843⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5015,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1510,Z5474,Z1510,Z1510⟩,⟨Z2347,Z6234,Z2347,Z2347⟩,⟨Z3456,Z7352,Z3456,Z3456⟩⟩,⟨⟨Z737,Z5140,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5668,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2616 113),(R (R Z6396 u18 18) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,(R (R (R Z7560 u18 18) u54 54) u82 82),Z3763,Z3763⟩⟩,⟨⟨Z1160,Z5256,Z1160,Z1160⟩,⟨Z2016,Z5783,Z2016,Z2016⟩,⟨Z2978,Z6624,Z2978,Z2978⟩,Z4763⟩,⟨⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2219,(R Z6022 u68 68),Z2219,Z2219⟩,⟨(R Z3182 u54 54),(R (R (R Z6957 u18 18) u70 70) u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4926,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1411,Z5383,Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R (R Z6084 u54 54) u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3259,(R (R Z7087 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5065,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5538,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),Z6290,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3564,(R (R Z7494 u18 18) u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5702,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6446,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3868,(R Z7812 u58 58),Z3868,Z3868⟩⟩,⟨⟨(R u32 Z1203 32),Z5293,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),Z5830,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3029,(R Z6704 u58 58),Z3029,Z3029⟩,Z4792⟩⟩,⟨⟨⟨Z261,Z4946,Z261,Z261⟩,⟨(R u96 Z1452 96),Z5405,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z6122,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R (R (R Z7204 u18 18) u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨Z628,Z5089,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5573,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),(R Z6330 u54 54),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3647,(R (R Z7514 u18 18) u82 82),Z3647,Z3647⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5198,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5738,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2832,Z6502,Z2832,Z2832⟩,Z3885⟩,⟨⟨(R u96 Z1245 96),Z5321,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨Z3052,(R (R (R (R Z6801 u18 18) u54 54) u68 68) u82 82),Z3052,Z3052⟩,Z4820⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4990,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1498,Z5433,Z1498,Z1498⟩,⟨Z2335,Z6164,Z2335,Z2335⟩,⟨Z3428,(R (R Z7309 u18 18) u82 82),Z3428,Z3428⟩⟩,⟨⟨Z678,Z5118,Z678,Z678⟩,⟨(R u96 Z1646 96),Z5619,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),(R (R Z6365 u18 18) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3710,(R (R Z7542 u18 18) u82 82),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5231,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1994,Z5767,Z1994,Z1994⟩,⟨(R u113 Z2921 113),(R Z6584 u54 54),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4749⟩,⟨⟨(R (R Z1333 u18 18) u58 58),Z5343,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u98 Z2176 98),(R Z5970 u68 68),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3135,(R (R (R Z6932 u18 18) u70 70) u82 82),Z3135,Z3135⟩,Z4854⟩⟩,⟨⟨⟨Z478,Z5032,Z478,Z478⟩,⟨Z1514,Z5493,Z1514,Z1514⟩,⟨(R u48 Z2351 48),Z6242,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R (R Z7400 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z747,Z5145,Z747,Z747⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5675,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6404,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3823,(R (R (R Z7564 u18 18) u58 58) u82 82),Z3823,Z3823⟩⟩,⟨⟨Z1175,Z5260,Z1175,Z1175⟩,⟨Z2022,Z5787,Z2022,Z2022⟩,⟨Z2988,Z6640,Z2988,Z2988⟩,Z4768⟩,⟨⟨Z1389,Z5366,Z1389,Z1389⟩,⟨Z2226,(R (R Z6034 u70 70) u74 74),Z2226,Z2226⟩,⟨Z3193,(R Z6969 u70 70),Z3193,Z3193⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4932,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1419 32),Z5391,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z6096 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3264,(R (R (R Z7092 u18 18) u58 58) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z588,Z5071,Z588,Z588⟩,⟨(R u96 Z1558 96),Z5543,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),Z6298,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3591,(R (R Z7499 u18 18) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5181,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1845 98),Z5706,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2796,Z6460,Z2796,Z2796⟩,Z3873⟩,⟨⟨(R u32 Z1215 32),Z5302,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z5839,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3033,(R (R (R Z6734 u18 18) u68 68) u82 82),Z3033,Z3033⟩,Z4798⟩⟩,⟨⟨⟨Z300,Z4956,Z300,Z300⟩,⟨Z1463,Z5409,Z1463,Z1463⟩,⟨Z2312,Z6136,Z2312,Z2312⟩,⟨Z3339,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u5 Z638 5),Z5095,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1602 96),Z5577,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R Z6338 u58 58),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3666,(R (R (R Z7519 u18 18) u58 58) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u52 Z999 52),Z5205,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1953,Z5742,Z1953,Z1953⟩,⟨(R Z2836 u117 117),(R Z6516 u54 54),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z4735⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5330,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5870,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3100 u116 116),(R (R (R Z6805 u18 18) u68 68) u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4828⟩⟩,⟨⟨⟨Z360,Z4996,Z360,Z360⟩,⟨Z1502,Z5442,Z1502,Z1502⟩,⟨Z2339,(R (R (R Z6180 u18 18) u74 74) u82 82),Z2339,Z2339⟩,⟨Z3434,(R (R (R Z7315 u18 18) u54 54) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z694,Z5126,Z694,Z694⟩,⟨(R u96 Z1650 96),Z5638,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R (R Z6370 u18 18) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3721,(R (R (R Z7547 u18 18) u54 54) u82 82),Z3721,Z3721⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5247,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2004,Z5774,Z2004,Z2004⟩,⟨(R u113 Z2930 113),(R Z6592 u58 58),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4754⟩,⟨⟨(R Z1356 u74 74),Z5351,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2203,(R Z5978 u68 68),Z2203,Z2203⟩,⟨(R Z3152 u117 117),(R (R (R Z6947 u18 18) u70 70) u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4865⟩⟩,⟨⟨⟨Z518,Z5041,Z518,Z518⟩,⟨Z1518,Z5502,Z1518,Z1518⟩,⟨(R u48 Z2361 48),Z6258,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3501,(R (R (R Z7406 u18 18) u54 54) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z762,Z5149,Z762,Z762⟩,⟨(R (R Z1786 u33 33) u51 51),Z5685,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2644 50) 52),Z6416,(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3830,Z7571,Z3830,Z3830⟩⟩,⟨⟨Z1185,Z5264,Z1185,Z1185⟩,⟨Z2027,Z5806,Z2027,Z2027⟩,⟨(R Z2996 u114 114),Z6648,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4774⟩,⟨⟨Z1397,Z5370,Z1397,Z1397⟩,⟨Z2231,(R Z6044 u70 70),Z2231,Z2231⟩,⟨Z3210,(R (R Z7054 u18 18) u82 82),Z3210,Z3210⟩,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4937,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1430 32),Z5395,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),Z6106,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7105,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5078,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1573 32),Z5559,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),Z6306,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3615,(R (R Z7504 u18 18) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5185,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5720,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6468,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3877⟩,⟨⟨(R u96 Z1229 96),Z5306,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z5849,Z2079,Z2079⟩,⟨Z3044,(R (R Z6755 u68 68) u74 74),Z3044,Z3044⟩,Z4804⟩⟩,⟨⟨⟨Z320,Z4967,Z320,Z320⟩,⟨Z1482,Z5413,Z1482,Z1482⟩,⟨Z2319,Z6144,Z2319,Z2319⟩,⟨Z3394,(R Z7231 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z660,Z5101,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5581,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),Z6346,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3684,(R (R Z7532 u18 18) u82 82),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5217,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u98 Z1962 98),Z5746,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2864 u54 54),Z6526,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4739⟩,⟨⟨Z1293,Z5334,Z1293,Z1293⟩,⟨Z2143,(R (R Z5899 u18 18) u82 82),Z2143,Z2143⟩,⟨Z3105,(R (R Z6851 u54 54) u68 68),Z3105,Z3105⟩,Z4837⟩⟩,⟨⟨⟨Z379,Z5001,Z379,Z379⟩,⟨Z1506,Z5452,Z1506,Z1506⟩,⟨Z2343,(R Z6198 u74 74),Z2343,Z2343⟩,⟨Z3451,(R (R Z7319 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5133,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2612 113),(R (R (R Z6384 u18 18) u54 54) u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R (R Z7551 u18 18) u82 82),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5252,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z2010,Z5778,Z2010,Z2010⟩,⟨(R u113 Z2937 113),Z6604,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4758⟩,⟨⟨Z1360,Z5355,Z1360,Z1360⟩,⟨Z2211,(R Z6002 u68 68),Z2211,Z2211⟩,⟨(R Z3157 u117 117),(R (R (R Z6952 u18 18) u70 70) u82 82),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4878⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z5046,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5525,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),Z6266,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3522,(R (R Z7410 u18 18) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z768,Z5155,Z768,Z768⟩,⟨Z1796,Z5694,Z1796,Z1796⟩,⟨(R u52 Z2648 52),(R Z6430 u54 54),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3856,Z7635,Z3856,Z3856⟩⟩,⟨⟨Z1190,Z5274,Z1190,Z1190⟩,⟨(R u48 Z2035 48),Z5817,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,(R Z6682 u54 54),Z3005,Z3005⟩,Z4780⟩,⟨⟨Z1403,Z5374,Z1403,Z1403⟩,⟨Z2236,(R Z6052 u70 70),Z2236,Z2236⟩,⟨Z3234,(R (R Z7068 u18 18) u82 82),Z3234,Z3234⟩,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4921,Z159,Z159⟩,⟨Z1408,Z5379,Z1408,Z1408⟩,⟨Z2241,(R Z6074 u70 70),Z2241,Z2241⟩,⟨Z3250,(R (R Z7083 u18 18) u82 82),Z3250,Z3250⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5060,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5531,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R Z6284 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3559,(R (R Z7490 u18 18) u82 82),Z3559,Z3559⟩⟩,⟨⟨Z777,Z5168,Z777,Z777⟩,⟨(R (R Z1813 u67 67) u97 97),Z5699,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6440 u58 58),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3863,(R Z7685 u58 58),Z3863,Z3863⟩⟩,⟨⟨Z1198,Z5288,Z1198,Z1198⟩,⟨(R u48 Z2050 48),Z5827,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6694,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4789⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4943,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1446 96),Z5402,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R (R Z6116 u18 18) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,(R Z7193 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z621,Z5083,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5564,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),Z6320,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3620,(R (R Z7510 u18 18) u82 82),Z3620,Z3620⟩⟩,⟨⟨Z971,Z5194,Z971,Z971⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5730,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2821,Z6492,Z2821,Z2821⟩,Z3882⟩,⟨⟨(R u96 Z1241 96),Z5317,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5861,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3049,(R (R (R Z6797 u18 18) u68 68) u82 82),Z3049,Z3049⟩,Z4814⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4981,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1489,Z5421,Z1489,Z1489⟩,⟨Z2332,(R Z6158 u58 58),Z2332,Z2332⟩,⟨Z3418,(R (R Z7293 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5115,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5603,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z6356 u18 18) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3706,(R (R Z7538 u18 18) u82 82),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5228,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1989,Z5764,Z1989,Z1989⟩,⟨Z2890,Z6574,Z2890,Z2890⟩,Z4744⟩,⟨⟨Z1307,Z5339,Z1307,Z1307⟩,⟨(R u98 Z2167 98),(R (R Z5956 u68 68) u70 70),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R (R Z6903 u18 18) u70 70) u74 74) u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4847⟩⟩,⟨⟨⟨Z471,Z5017,Z471,Z471⟩,⟨Z1511,Z5475,Z1511,Z1511⟩,⟨Z2348,Z6236,Z2348,Z2348⟩,⟨Z3458,Z7379,Z3458,Z3458⟩⟩,⟨⟨Z738,Z5141,Z738,Z738⟩,⟨(R u98 Z1749 98),Z5669,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2617 113),(R (R Z6398 u18 18) u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,(R (R (R Z7561 u18 18) u58 58) u82 82),Z3764,Z3764⟩⟩,⟨⟨Z1161,Z5257,Z1161,Z1161⟩,⟨Z2018,Z5784,Z2018,Z2018⟩,⟨Z2979,Z6628,Z2979,Z2979⟩,Z4764⟩,⟨⟨Z1380,Z5360,Z1380,Z1380⟩,⟨Z2223,(R Z6024 u68 68),Z2223,Z2223⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z6958 u18 18) u70 70) u82 82),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4927,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1412,Z5384,Z1412,Z1412⟩,⟨(R u48 Z2249 48),(R Z6086 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3260,(R (R Z7088 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨Z565,Z5066,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5539,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3566,(R (R (R Z7496 u18 18) u54 54) u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5177,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R Z2786 u114 114),Z6448,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3869,(R Z7815 u58 58),Z3869,Z3869⟩⟩,⟨⟨(R u32 Z1206 32),Z5298,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),Z5831,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3030,(R Z6708 u58 58),Z3030,Z3030⟩,Z4793⟩⟩,⟨⟨⟨Z262,Z4948,Z262,Z262⟩,⟨(R u96 Z1456 96),Z5406,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨Z3333,(R (R (R Z7206 u18 18) u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u5 Z632 5),Z5091,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1599 96),Z5574,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z6332 u54 54),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3649,(R (R Z7515 u18 18) u82 82),Z3649,Z3649⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5199,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1948 u54 54),Z5739,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2833,Z6504,Z2833,Z2833⟩,Z3886⟩,⟨⟨(R u96 Z1247 96),Z5326,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u97 97),Z5866,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3075 u58 58),(R (R (R Z6802 u18 18) u68 68) u82 82),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4821⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4992,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1499,Z5434,Z1499,Z1499⟩,⟨Z2336,Z6166,Z2336,Z2336⟩,⟨Z3430,(R (R Z7311 u18 18) u82 82),Z3430,Z3430⟩⟩,⟨⟨Z679,Z5120,Z679,Z679⟩,⟨(R u96 Z1647 96),Z5624,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R (R Z6366 u18 18) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3713,(R (R (R Z7543 u18 18) u58 58) u82 82),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5234,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1996,Z5768,Z1996,Z1996⟩,⟨(R u113 Z2924 113),Z6586,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4750⟩,⟨⟨Z1337,Z5344,Z1337,Z1337⟩,⟨(R u98 Z2179 98),(R Z5972 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3141,(R Z6933 u70 70),Z3141,Z3141⟩,Z4859⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5035,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1515,Z5494,Z1515,Z1515⟩,⟨(R u48 Z2352 48),Z6244,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R Z7402 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z748,Z5146,Z748,Z748⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5681,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6406,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3825,(R (R (R Z7565 u18 18) u58 58) u82 82),Z3825,Z3825⟩⟩,⟨⟨Z1177,Z5261,Z1177,Z1177⟩,⟨Z2024,Z5796,Z2024,Z2024⟩,⟨Z2991,(R Z6642 u58 58),Z2991,Z2991⟩,Z4770⟩,⟨⟨Z1394,Z5367,Z1394,Z1394⟩,⟨Z2228,(R (R Z6036 u70 70) u74 74),Z2228,Z2228⟩,⟨Z3206,(R Z6974 u70 70),Z3206,Z3206⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4933,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1424 32),Z5392,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z6098 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7093 u18 18) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z590,Z5072,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5547,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2406 48),Z6300,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3595,(R (R Z7500 u18 18) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5182,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1846 98),Z5712,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2797,Z6462,Z2797,Z2797⟩,Z3874⟩,⟨⟨(R u32 Z1218 32),Z5303,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5841,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3034,(R Z6735 u68 68),Z3034,Z3034⟩,Z4799⟩⟩,⟨⟨⟨Z308,Z4959,Z308,Z308⟩,⟨Z1466,Z5410,Z1466,Z1466⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3351,(R (R (R Z7213 u18 18) u74 74) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z647,Z5096,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5578,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),(R Z6340 u58 58),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3668,(R (R Z7520 u18 18) u82 82),Z3668,Z3668⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5208,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u98 Z1955 98),Z5743,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2837 u117 117),Z6518,(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4736⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5331,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5871,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3101,(R Z6809 u68 68),Z3101,Z3101⟩,Z4829⟩⟩,⟨⟨⟨Z366,Z4998,Z366,Z366⟩,⟨Z1503,Z5447,Z1503,Z1503⟩,⟨Z2340,(R Z6182 u74 74),Z2340,Z2340⟩,⟨Z3436,(R (R Z7316 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨(R u96 Z1651 96),Z5642,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R (R Z6371 u18 18) u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3735,(R (R Z7548 u18 18) u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1125,Z5248,Z1125,Z1125⟩,⟨Z2006,Z5775,Z2006,Z2006⟩,⟨(R u113 Z2933 113),Z6596,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4755⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5352,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2204,(R Z5986 u68 68),Z2204,Z2204⟩,⟨(R Z3153 u117 117),(R (R (R Z6948 u18 18) u70 70) u82 82),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4867⟩⟩,⟨⟨⟨Z519,Z5042,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5521,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),Z6260,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3503,(R (R Z7407 u18 18) u82 82),Z3503,Z3503⟩⟩,⟨⟨Z763,Z5150,Z763,Z763⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5687,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2645 52),Z6418,(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3852,(R Z7613 u54 54),Z3852,Z3852⟩⟩,⟨⟨Z1186,Z5265,Z1186,Z1186⟩,⟨Z2028,Z5810,Z2028,Z2028⟩,⟨(R Z2997 u114 114),Z6652,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4777⟩,⟨⟨Z1400,Z5371,Z1400,Z1400⟩,⟨Z2232,(R (R (R Z6046 u18 18) u70 70) u82 82),Z2232,Z2232⟩,⟨Z3211,Z7056,Z3211,Z3211⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4938,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1432 32),Z5396,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),Z6108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7176 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z616 u68 68),Z5079,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1574 32),Z5560,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),Z6308,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,(R (R Z7505 u18 18) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5186,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z5726,Z1899,Z1899⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6476 u54 54),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3878⟩,⟨⟨(R u96 Z1232 96),Z5311,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z5854,Z2083,Z2083⟩,⟨Z3045,(R (R (R Z6765 u18 18) u68 68) u82 82),Z3045,Z3045⟩,Z4806⟩⟩,⟨⟨⟨Z334,Z4969,Z334,Z334⟩,⟨Z1483,Z5414,Z1483,Z1483⟩,⟨Z2326,(R Z6150 u54 54),Z2326,Z2326⟩,⟨Z3395,(R Z7247 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5103,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5585,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z6348,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3699,(R (R (R Z7534 u18 18) u54 54) u82 82),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5220,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u98 Z1967 98),Z5747,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2870,Z6528,Z2870,Z2870⟩,Z4740⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5335,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2159 u58 58),Z5918,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3108,(R (R (R Z6887 u18 18) u70 70) u82 82),Z3108,Z3108⟩,Z4839⟩⟩,⟨⟨⟨Z389,Z5002,Z389,Z389⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨Z2344,(R Z6207 u74 74),Z2344,Z2344⟩,⟨Z3452,Z7335,Z3452,Z3452⟩⟩,⟨⟨Z724,Z5135,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5659,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2613 113),(R (R Z6388 u18 18) u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3760,(R (R (R Z7557 u18 18) u54 54) u82 82),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5253,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z2013,Z5779,Z2013,Z2013⟩,⟨(R u113 Z2939 113),(R Z6612 u54 54),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4760⟩,⟨⟨Z1362,Z5356,Z1362,Z1362⟩,⟨Z2212,(R Z6014 u68 68),Z2212,Z2212⟩,⟨Z3158,(R (R (R (R Z6954 u18 18) u54 54) u70 70) u82 82),Z3158,Z3158⟩,Z4882⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5052,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5526,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),Z6268,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3528,Z7411,Z3528,Z3528⟩⟩,⟨⟨Z771,Z5159,Z771,Z771⟩,⟨Z1797,Z5695,Z1797,Z1797⟩,⟨Z2774,(R Z6432 u54 54),Z2774,Z2774⟩,⟨Z3857,Z7652,Z3857,Z3857⟩⟩,⟨⟨Z1191,Z5280,Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z5823,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z6684 u54 54),Z3006,Z3006⟩,Z4784⟩,⟨⟨Z1404,Z5375,Z1404,Z1404⟩,⟨Z2237,(R Z6054 u70 70),Z2237,Z2237⟩,⟨Z3235,Z7073,Z3235,Z3235⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4923,Z160,Z160⟩,⟨Z1409,Z5380,Z1409,Z1409⟩,⟨Z2242,(R Z6076 u70 70),Z2242,Z2242⟩,⟨Z3251,(R (R Z7084 u18 18) u82 82),Z3251,Z3251⟩⟩,⟨⟨(R Z561 u73 73),Z5061,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),Z5536,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),Z6286,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3560,(R (R Z7492 u18 18) u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5170,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5700,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6442,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3864,(R Z7686 u58 58),Z3864,Z3864⟩⟩,⟨⟨Z1199,Z5291,Z1199,Z1199⟩,⟨(R u112 Z2058 112),Z5828,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,Z6696,Z3026,Z3026⟩,Z4790⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4944,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1450 96),Z5403,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),Z6118,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R (R (R Z7202 u18 18) u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z622,Z5086,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5565,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),Z6322,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3644,(R (R Z7511 u18 18) u82 82),Z3644,Z3644⟩⟩,⟨⟨Z980,Z5196,Z980,Z980⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5731,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2823,Z6498,Z2823,Z2823⟩,Z3883⟩,⟨⟨(R u96 Z1242 96),Z5318,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3050,(R (R (R Z6798 u18 18) u68 68) u82 82),Z3050,Z3050⟩,Z4816⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4982,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1490,Z5423,Z1490,Z1490⟩,⟨Z2333,(R Z6160 u58 58),Z2333,Z2333⟩,⟨Z3424,(R (R Z7307 u18 18) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z676,Z5116,Z676,Z676⟩,⟨(R u96 Z1644 96),Z5610,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R (R Z6358 u18 18) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3707,(R (R Z7539 u18 18) u82 82),Z3707,Z3707⟩⟩,⟨⟨Z1070,Z5229,Z1070,Z1070⟩,⟨Z1990,Z5765,Z1990,Z1990⟩,⟨(R Z2891 u116 116),Z6576,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4745⟩,⟨⟨Z1313,Z5340,Z1313,Z1313⟩,⟨Z2168,(R (R Z5964 u68 68) u74 74),Z2168,Z2168⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6918 u18 18) u70 70) u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4852⟩⟩,⟨⟨⟨Z472,Z5019,Z472,Z472⟩,⟨Z1512,Z5476,Z1512,Z1512⟩,⟨(R u48 Z2349 48),(R (R Z6238 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R (R Z7398 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z739,Z5143,Z739,Z739⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5673,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R Z2626 u116 116),(R (R Z6400 u18 18) u82 82),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3821,(R (R Z7562 u18 18) u82 82),Z3821,Z3821⟩⟩,⟨⟨Z1164,Z5258,Z1164,Z1164⟩,⟨Z2019,Z5785,Z2019,Z2019⟩,⟨Z2984,(R Z6636 u54 54),Z2984,Z2984⟩,Z4766⟩,⟨⟨Z1385,Z5363,Z1385,Z1385⟩,⟨Z2224,(R Z6026 u68 68),Z2224,Z2224⟩,⟨Z3189,(R Z6959 u70 70),Z3189,Z3189⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4929,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1413,Z5385,Z1413,Z1413⟩,⟨(R u48 Z2253 48),(R Z6088 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3261,(R (R (R Z7090 u18 18) u54 54) u82 82),Z3261,Z3261⟩⟩,⟨⟨Z567,Z5067,Z567,Z567⟩,⟨(R u96 Z1556 96),Z5540,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z6294 u18 18) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,(R (R Z7497 u18 18) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5178,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u52 Z1828 52),Z5704,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2787,Z6452,Z2787,Z2787⟩,⟨Z3870,(R Z7816 u58 58),Z3870,Z3870⟩⟩,⟨⟨(R u32 Z1209 32),Z5299,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z5832,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,Z6712,Z3031,Z3031⟩,Z4796⟩⟩,⟨⟨⟨Z263,Z4951,Z263,Z263⟩,⟨(R u96 Z1457 96),Z5407,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,Z6128,Z2305,Z2305⟩,⟨Z3335,(R (R (R Z7207 u18 18) u74 74) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u5 Z633 5),Z5092,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1600 96),Z5575,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z6334,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3651,(R (R (R Z7517 u18 18) u54 54) u82 82),Z3651,Z3651⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5201,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5740,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R Z2834 u117 117),Z6508,(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z4733⟩,⟨⟨Z1254,Z5327,Z1254,Z1254⟩,⟨(R (R Z2131 u73 73) u97 97),Z5867,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3081,(R (R (R (R Z6803 u18 18) u58 58) u68 68) u82 82),Z3081,Z3081⟩,Z4822⟩⟩,⟨⟨⟨Z353,Z4994,Z353,Z353⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨Z2337,Z6168,Z2337,Z2337⟩,⟨Z3432,(R (R Z7312 u18 18) u82 82),Z3432,Z3432⟩⟩,⟨⟨Z680,Z5121,Z680,Z680⟩,⟨(R u96 Z1648 96),Z5633,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R (R Z6368 u18 18) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3715,(R (R Z7544 u18 18) u82 82),Z3715,Z3715⟩⟩,⟨⟨Z1095,Z5236,Z1095,Z1095⟩,⟨Z1998,Z5770,Z1998,Z1998⟩,⟨(R u113 Z2927 113),Z6588,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩,⟨⟨Z1340,Z5345,Z1340,Z1340⟩,⟨Z2189,(R (R (R Z5973 u18 18) u68 68) u82 82),Z2189,Z2189⟩,⟨Z3147,(R Z6938 u70 70),Z3147,Z3147⟩,Z4861⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5036,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1516,Z5497,Z1516,Z1516⟩,⟨(R u48 Z2359 48),Z6250,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3498,(R (R Z7403 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z749,Z5147,Z749,Z749⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6408,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3826,(R (R Z7566 u18 18) u82 82),Z3826,Z3826⟩⟩,⟨⟨Z1180,Z5262,Z1180,Z1180⟩,⟨Z2025,Z5801,Z2025,Z2025⟩,⟨(R Z2993 u114 114),(R Z6644 u58 58),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4772⟩,⟨⟨Z1395,Z5368,Z1395,Z1395⟩,⟨Z2229,(R Z6038 u70 70),Z2229,Z2229⟩,⟨Z3207,(R Z7015 u70 70),Z3207,Z3207⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4935,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1425 32),Z5393,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z6100 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7094 u18 18) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z591,Z5073,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5548,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z6302,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3613,(R (R Z7501 u18 18) u82 82),Z3613,Z3613⟩⟩,⟨⟨Z936,Z5183,Z936,Z936⟩,⟨(R (R Z1869 u68 68) u116 116),Z5713,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2807,Z6464,Z2807,Z2807⟩,Z3875⟩,⟨⟨(R u32 Z1219 32),Z5304,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z5842,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R Z6744 u68 68),Z3035,Z3035⟩,Z4800⟩⟩,⟨⟨⟨Z309,Z4960,Z309,Z309⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨Z2314,Z6140,Z2314,Z2314⟩,⟨Z3357,(R (R (R Z7214 u18 18) u74 74) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z648,Z5097,Z648,Z648⟩,⟨(R u96 Z1604 96),Z5579,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z6342,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,(R (R Z7521 u18 18) u82 82),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5211,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u98 Z1956 98),Z5744,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2839 u117 117),Z6520,(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4737⟩,⟨⟨Z1281,Z5332,Z1281,Z1281⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨(R Z3103 u116 116),(R Z6814 u68 68),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4831⟩⟩,⟨⟨⟨Z377,Z4999,Z377,Z377⟩,⟨Z1504,Z5448,Z1504,Z1504⟩,⟨Z2341,(R Z6184 u74 74),Z2341,Z2341⟩,⟨Z3437,(R (R (R Z7317 u18 18) u58 58) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z697,Z5129,Z697,Z697⟩,⟨(R u96 Z1652 96),Z5646,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),(R (R Z6372 u18 18) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3756,(R (R (R Z7549 u18 18) u58 58) u82 82),Z3756,Z3756⟩⟩,⟨⟨Z1130,Z5250,Z1130,Z1130⟩,⟨Z2007,Z5776,Z2007,Z2007⟩,⟨(R u113 Z2934 113),Z6600,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4756⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5353,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2205,(R Z5994 u68 68),Z2205,Z2205⟩,⟨(R Z3155 u117 117),(R (R (R Z6950 u18 18) u70 70) u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4876⟩⟩,⟨⟨⟨Z522,Z5043,Z522,Z522⟩,⟨(R u32 Z1521 32),Z5522,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),Z6262,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,(R (R (R Z7408 u18 18) u58 58) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z765,Z5151,Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5692,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2646 52),Z6420,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3854,Z7614,Z3854,Z3854⟩⟩,⟨⟨Z1187,Z5266,Z1187,Z1187⟩,⟨Z2029,Z5813,Z2029,Z2029⟩,⟨(R Z2998 u114 114),(R Z6676 u54 54),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4778⟩,⟨⟨Z1401,Z5372,Z1401,Z1401⟩,⟨Z2233,(R (R (R Z6048 u18 18) u70 70) u82 82),Z2233,Z2233⟩,⟨Z3222,Z7060,Z3222,Z3222⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4939,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1440 96),Z5397,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z6110,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7180 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5080,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1575 32),Z5561,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),Z6314,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3617,(R (R (R Z7507 u18 18) u54 54) u82 82),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5189,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5727,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2818,Z6478,Z2818,Z2818⟩,Z3879⟩,⟨⟨(R u96 Z1235 96),Z5313,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z5855,Z2084,Z2084⟩,⟨Z3046,(R (R (R Z6779 u18 18) u68 68) u82 82),Z3046,Z3046⟩,Z4807⟩⟩,⟨⟨⟨Z335,Z4971,Z335,Z335⟩,⟨Z1484,Z5415,Z1484,Z1484⟩,⟨Z2327,(R Z6152 u54 54),Z2327,Z2327⟩,⟨Z3397,(R Z7265 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5107,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5587,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),(R (R Z6349 u18 18) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3701,(R (R Z7535 u18 18) u82 82),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5223,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R Z1974 u70 70),Z5748,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2882,Z6532,Z2882,Z2882⟩,Z4741⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5336,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5946,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3109,(R Z6888 u70 70),Z3109,Z3109⟩,Z4840⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5007,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨Z2345,(R (R Z6216 u54 54) u74 74),Z2345,Z2345⟩,⟨Z3454,Z7336,Z3454,Z3454⟩⟩,⟨⟨Z735,Z5136,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5660,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2614 113),(R (R (R Z6390 u18 18) u58 58) u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3761,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u82 82),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5254,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2014,Z5780,Z2014,Z2014⟩,⟨Z2942,Z6616,Z2942,Z2942⟩,Z4761⟩,⟨⟨Z1374,Z5357,Z1374,Z1374⟩,⟨Z2217,(R (R Z6018 u58 58) u68 68),Z2217,Z2217⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R (R Z6955 u18 18) u70 70) u82 82),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩,Z4883⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5053,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5528,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z6274 u54 54),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,Z7415,Z3531,Z3531⟩⟩,⟨⟨Z773,Z5160,Z773,Z773⟩,⟨Z1799,Z5696,Z1799,Z1799⟩,⟨Z2775,Z6434,Z2775,Z2775⟩,⟨Z3859,(R Z7664 u58 58),Z3859,Z3859⟩⟩,⟨⟨Z1193,Z5285,Z1193,Z1193⟩,⟨(R u48 Z2041 48),Z5824,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R Z6686 u54 54),Z3009,Z3009⟩,Z4785⟩,⟨⟨Z1405,Z5376,Z1405,Z1405⟩,⟨Z2238,(R Z6058 u70 70),Z2238,Z2238⟩,⟨Z3236,Z7074,Z3236,Z3236⟩,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4925,Z161,Z161⟩,⟨Z1410,Z5381,Z1410,Z1410⟩,⟨(R u48 Z2243 48),(R (R Z6082 u54 54) u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3252,(R (R Z7086 u18 18) u82 82),Z3252,Z3252⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5062,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5537,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z6288,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3561,(R (R Z7493 u18 18) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5172,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5701,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6444,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3866,(R (R Z7809 u54 54) u58 58),Z3866,Z3866⟩⟩,⟨⟨Z1201,Z5292,Z1201,Z1201⟩,⟨(R u112 Z2061 112),Z5829,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,Z6700,Z3028,Z3028⟩,Z4791⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4945,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1451 96),Z5404,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z6120,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R (R (R Z7203 u18 18) u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u5 Z626 5),Z5087,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1581 32),Z5566,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),Z6324,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3645,(R (R Z7513 u18 18) u82 82),Z3645,Z3645⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5197,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2830,Z6500,Z2830,Z2830⟩,Z3884⟩,⟨⟨(R u96 Z1244 96),Z5320,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z5863,Z2110,Z2110⟩,⟨Z3051,(R (R (R Z6799 u18 18) u68 68) u82 82),Z3051,Z3051⟩,Z4819⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4986,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1497,Z5431,Z1497,Z1497⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨Z3427,(R (R Z7308 u18 18) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z677,Z5117,Z677,Z677⟩,⟨(R u96 Z1645 96),Z5618,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R (R Z6360 u18 18) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3708,(R (R (R Z7541 u18 18) u54 54) u82 82),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5230,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1993,Z5766,Z1993,Z1993⟩,⟨(R Z2892 u116 116),(R Z6582 u54 54),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4746⟩,⟨⟨(R Z1330 u58 58),Z5342,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u98 Z2170 98),(R Z5966 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6920 u70 70),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4853⟩⟩,⟨⟨⟨Z475,Z5030,Z475,Z475⟩,⟨Z1513,Z5488,Z1513,Z1513⟩,⟨(R u48 Z2350 48),(R (R Z6240 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R (R Z7399 u18 18) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z740,Z5144,Z740,Z740⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5674,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6402,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3822,(R (R Z7563 u18 18) u82 82),Z3822,Z3822⟩⟩,⟨⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z2021,Z5786,Z2021,Z2021⟩,⟨Z2985,Z6638,Z2985,Z2985⟩,Z4767⟩,⟨⟨Z1388,Z5365,Z1388,Z1388⟩,⟨Z2225,(R Z6030 u70 70),Z2225,Z2225⟩,⟨Z3191,(R Z6963 u70 70),Z3191,Z3191⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4930,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1414 32),Z5389,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),(R Z6094 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3262,(R (R Z7091 u18 18) u82 82),Z3262,Z3262⟩⟩,⟨⟨Z573,Z5068,Z573,Z573⟩,⟨(R u96 Z1557 96),Z5541,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),(R (R Z6296 u18 18) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3589,(R (R (R Z7498 u18 18) u58 58) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5179,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u34 34),Z5705,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2795,Z6458,Z2795,Z2795⟩,Z3872⟩,⟨⟨(R u32 Z1212 32),Z5301,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z5836,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R (R (R (R Z6717 u18 18) u68 68) u70 70) u82 82),Z3032,Z3032⟩,Z4797⟩⟩,⟨⟨⟨Z267,Z4953,Z267,Z267⟩,⟨(R u96 Z1458 96),Z5408,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6134,Z2311,Z2311⟩,⟨Z3337,(R (R (R Z7208 u18 18) u74 74) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z634,Z5093,Z634,Z634⟩,⟨(R u96 Z1601 96),Z5576,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),Z6336,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3656,(R (R Z7518 u18 18) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z989,Z5202,Z989,Z989⟩,⟨(R u98 Z1951 98),Z5741,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2835 u117 117),(R Z6514 u54 54),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z4734⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5329,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5869,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3099 u116 116),(R (R (R Z6804 u18 18) u68 68) u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4825⟩⟩,⟨⟨⟨Z354,Z4995,Z354,Z354⟩,⟨Z1501,Z5437,Z1501,Z1501⟩,⟨Z2338,(R (R (R Z6178 u18 18) u74 74) u82 82),Z2338,Z2338⟩,⟨Z3433,(R (R Z7313 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z681,Z5122,Z681,Z681⟩,⟨(R u96 Z1649 96),Z5637,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R (R Z6369 u18 18) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3719,(R (R Z7545 u18 18) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R Z1119 u54 54),Z5242,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2002,Z5772,Z2002,Z2002⟩,⟨(R u113 Z2928 113),(R Z6590 u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4752⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5346,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2202,(R (R (R Z5974 u18 18) u68 68) u82 82),Z2202,Z2202⟩,⟨Z3150,(R (R (R Z6946 u18 18) u70 70) u82 82),Z3150,Z3150⟩,Z4862⟩⟩,⟨⟨⟨Z512,Z5038,Z512,Z512⟩,⟨Z1517,Z5498,Z1517,Z1517⟩,⟨(R u48 Z2360 48),Z6252,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3500,(R (R Z7404 u18 18) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z761,Z5148,Z761,Z761⟩,⟨Z1770,Z5684,Z1770,Z1770⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6414,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,⟨Z3829,Z7570,Z3829,Z3829⟩⟩,⟨⟨Z1184,Z5263,Z1184,Z1184⟩,⟨Z2026,Z5802,Z2026,Z2026⟩,⟨(R Z2994 u114 114),Z6646,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4773⟩,⟨⟨Z1396,Z5369,Z1396,Z1396⟩,⟨Z2230,(R Z6042 u70 70),Z2230,Z2230⟩,⟨Z3208,(R (R (R Z7039 u18 18) u74 74) u82 82),Z3208,Z3208⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4936,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1426 32),Z5394,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z6102 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7100,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z601,Z5075,Z601,Z601⟩,⟨(R u96 Z1561 96),Z5550,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z6304,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3614,(R (R Z7503 u18 18) u82 82),Z3614,Z3614⟩⟩,⟨⟨Z941,Z5184,Z941,Z941⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨(R (R Z2808 u51 51) u53 53),Z6466,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3876⟩,⟨⟨(R u32 Z1221 32),Z5305,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z5848,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R (R (R (R Z6750 u18 18) u68 68) u74 74) u82 82),Z3041,Z3041⟩,Z4803⟩⟩,⟨⟨⟨Z310,Z4961,Z310,Z310⟩,⟨Z1476,Z5412,Z1476,Z1476⟩,⟨Z2315,Z6142,Z2315,Z2315⟩,⟨Z3359,(R Z7229 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z654,Z5100,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5580,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),Z6344,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3675,(R (R Z7531 u18 18) u82 82),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5214,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1958,Z5745,Z1958,Z1958⟩,⟨Z2840,(R Z6524 u58 58),Z2840,Z2840⟩,Z4738⟩,⟨⟨Z1284,Z5333,Z1284,Z1284⟩,⟨Z2140,(R Z5887 u74 74),Z2140,Z2140⟩,⟨(R Z3104 u116 116),(R Z6838 u68 68),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4832⟩⟩,⟨⟨⟨Z378,Z5000,Z378,Z378⟩,⟨Z1505,Z5449,Z1505,Z1505⟩,⟨Z2342,(R Z6190 u74 74),Z2342,Z2342⟩,⟨Z3439,(R (R Z7318 u18 18) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z721 u70 70),Z5132,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1653 96),Z5657,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z6376 u18 18) u82 82),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3758,(R (R Z7550 u18 18) u82 82),Z3758,Z3758⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5251,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2009,Z5777,Z2009,Z2009⟩,⟨(R u113 Z2936 113),Z6602,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4757⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5354,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2209,(R Z5998 u68 68),Z2209,Z2209⟩,⟨(R Z3156 u117 117),(R (R (R Z6951 u18 18) u70 70) u82 82),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4877⟩⟩,⟨⟨⟨Z531,Z5045,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5524,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),Z6264,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3506,(R (R Z7409 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z767,Z5153,Z767,Z767⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5693,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2647 52),Z6424,(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3855,(R (R Z7624 u54 54) u58 58),Z3855,Z3855⟩⟩,⟨⟨Z1188,Z5267,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z5815,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R (R Z6680 u54 54) u58 58),Z2999,Z2999⟩,Z4779⟩,⟨⟨Z1402,Z5373,Z1402,Z1402⟩,⟨Z2235,(R Z6050 u70 70),Z2235,Z2235⟩,⟨Z3228,Z7061,Z3228,Z3228⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4940,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1444 96),Z5398,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z6112,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7181 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z618,Z5081,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5562,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),Z6316,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3618,(R (R Z7508 u18 18) u82 82),Z3618,Z3618⟩⟩,⟨⟨Z967,Z5191,Z967,Z967⟩,⟨(R (R Z1919 u69 69) u97 97),Z5728,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2819,Z6480,Z2819,Z2819⟩,Z3880⟩,⟨⟨(R u96 Z1236 96),Z5314,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5856,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3047,(R (R (R Z6794 u18 18) u68 68) u82 82),Z3047,Z3047⟩,Z4812⟩⟩,⟨⟨⟨Z336,Z4973,Z336,Z336⟩,⟨Z1485,Z5416,Z1485,Z1485⟩,⟨Z2328,Z6154,Z2328,Z2328⟩,⟨Z3399,(R Z7277 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R Z668 u69 69),Z5109,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1633 32),Z5589,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R (R Z6350 u18 18) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3703,(R (R (R Z7536 u18 18) u58 58) u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1042,Z5224,Z1042,Z1042⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R Z2887 u116 116),Z6570,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4742⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5337,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 Z2164 98),Z5951,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3115,(R Z6889 u70 70),Z3115,Z3115⟩,Z4842⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5014,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1509,Z5472,Z1509,Z1509⟩,⟨Z2346,(R Z6230 u74 74),Z2346,Z2346⟩,⟨Z3455,(R Z7340 u58 58),Z3455,Z3455⟩⟩,⟨⟨Z736,Z5139,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5661,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z6392 u18 18) u58 58) u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3762,(R (R (R Z7559 u18 18) u54 54) u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1148,Z5255,Z1148,Z1148⟩,⟨Z2015,Z5782,Z2015,Z2015⟩,⟨Z2973,(R Z6620 u58 58),Z2973,Z2973⟩,Z4762⟩,⟨⟨Z1375,Z5358,Z1375,Z1375⟩,⟨Z2218,(R (R Z6020 u58 58) u68 68),Z2218,Z2218⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R (R Z6956 u18 18) u58 58) u70 70) u82 82),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩,Z4885⟩⟩,⟨⟨⟨Z557,Z5058,Z557,Z557⟩,⟨(R u32 Z1533 32),Z5529,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R Z6276 u54 54),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z7431 u58 58),Z3533,Z3533⟩⟩,⟨⟨Z774,Z5164,Z774,Z774⟩,⟨Z1808,Z5697,Z1808,Z1808⟩,⟨Z2776,Z6436,Z2776,Z2776⟩,⟨Z3860,(R (R Z7679 u54 54) u58 58),Z3860,Z3860⟩⟩,⟨⟨Z1195,Z5286,Z1195,Z1195⟩,⟨(R u48 Z2045 48),Z5825,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z6688 u54 54),Z3018,Z3018⟩,Z4786⟩,⟨⟨Z1406,Z5377,Z1406,Z1406⟩,⟨Z2239,(R Z6066 u70 70),Z2239,Z2239⟩,⟨Z3248,Z7078,Z3248,Z3248⟩,Z4917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28070 ok28070)

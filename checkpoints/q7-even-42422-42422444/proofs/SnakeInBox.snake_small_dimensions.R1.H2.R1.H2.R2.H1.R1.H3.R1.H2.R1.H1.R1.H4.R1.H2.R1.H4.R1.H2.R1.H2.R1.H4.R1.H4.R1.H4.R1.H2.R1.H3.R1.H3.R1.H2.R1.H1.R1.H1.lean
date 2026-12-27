import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s30214 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7895918118056491204636) (lf 9003074050948594499626) (lf 22541666230281)) (node (lf 64324987412517) (lf 1056776) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716114) (lf 91262015537160) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578791611) (lf 134148203823124) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 117659959279767) (lf 6862963501421172195358) (lf 1108015258624950346) (lf 117659959279767)) (node (lf 67623924949035) (lf 141303619682324) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 1108019656671526920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408159) (lf 1098960780235718678) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843104910) (lf 8043699245025388494892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 801732003941990438) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 1099008059235991564) (lf 2105565) (lf 2105565)) (node (lf 7379382255796850196496) (lf 1062940778772611108) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 103365905588394) (lf 8043735281518988918842) (lf 103365905588394) (lf 103365905588394)) (node (lf 129757137731789) (lf 17247879242) (lf 129757137731789) (lf 129757137731789)) (node (lf 16846315699) (lf 135249460641806) (lf 16846315699) (lf 16846315699)) (node (lf 7526974227183351070744) (lf 801732000519438374) (lf 7526974227183351070744) (lf 7526974227183351070744)))) (node (node (node (lf 25840603766799) (lf 8043555121041219354652) (lf 1125997771565383730) (lf 25840603766799)) (node (lf 65424633258007) (lf 115459526115340) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 1107976775717404680) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067245805) (lf 1108019656671526932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029859676187) (lf 8855256897381701435422) (lf 1108000964973805650) (lf 50029859676187)) (node (lf 138001528610987) (lf 1125988427595989014) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869853) (lf 4966350860) (lf 6241869853) (lf 6241869853)) (node (lf 3457353) (lf 1098960780236013590) (lf 3457353) (lf 3457353))) (node (node (lf 1368103) (lf 9371765740242601426990) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 891806195512819754) (lf 1515697) (lf 1515697)) (node (lf 16577781959) (lf 8707538820807587446798) (lf 16577781959) (lf 16577781959)) (node (lf 7822122127965194256400) (lf 11945787428) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 97318524510351) (lf 9372026965513663807564) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480378695822) (lf 1126015366369067090) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135041812513849524) (lf 82470754238484) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 8855148807692109463576) (lf 9076743931454231822374) (lf 8855148807692109463576) (lf 8855148807692109463576)))) (node (node (node (lf 44531361898505) (lf 7527109337371195686940) (lf 945864778902487110) (lf 44531361898505)) (node (lf 135802505322663) (lf 1157522970298957838) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 108856617779208) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889919) (lf 1098960780235407382) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 33537051025429) (lf 7822347315643144585246) (lf 1108015258624966764) (lf 33537051025429)) (node (lf 4094074925) (lf 1157554856941944858) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 11408850956) (lf 16980353181) (lf 16980353181)) (node (lf 3490145) (lf 91269800181786) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663433) (lf 9371765743541136310324) (lf 26940786663433) (lf 26940786663433)) (node (lf 5771952199) (lf 891810593559330866) (lf 5771952199) (lf 5771952199)) (node (lf 130307900154029) (lf 1062927584633061390) (lf 130307900154029) (lf 130307900154029)) (node (lf 8043537100045640073232) (lf 7382581284) (lf 8043537100045640073232) (lf 8043537100045640073232))) (node (node (lf 3288702993) (lf 9371909876321398472788) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1157560360003092588) (lf 16174948553) (lf 16174948553)) (node (lf 135805995245751) (lf 11140382740) (lf 135805995245751) (lf 135805995245751)) (node (lf 7895990173451506008088) (lf 7748434245155675324458) (lf 7895990173451506008088) (lf 7895990173451506008088)))) (node (node (node (lf 46182978224149) (lf 9298122869240100470812) (lf 1107994367904038982) (lf 46182978224149)) (node (lf 12416639145) (lf 88521021014036) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 1062964968028782600) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 9076563778673043652630) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 7600878305864728363048) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 10805133348) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 129749620441100) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 10335666202) (lf 3416479) (lf 3416479))) (node (node (lf 129205167055019) (lf 8855401025763917086774) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270279) (lf 1157540566243360838) (lf 14564270279) (lf 14564270279)) (node (lf 61580100878382) (lf 7748434229762512535566) (lf 61580100878382) (lf 61580100878382)) (node (lf 8043618164838932889616) (lf 1108015258624950308) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 3624304691) (lf 17247076360) (lf 3624304691) (lf 3624304691)) (node (lf 133055538430163) (lf 9529573384) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153058410315284696) (lf 97861501337620) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 8855401009271242670104) (lf 1062942977796161578) (lf 8855401009271242670104) (lf 8855401009271242670104))))) (node (node (node (node (lf 39584029343753) (lf 9297870667660967264284) (lf 7748524321546269409330) (lf 39584029343753)) (node (lf 134702591025331) (lf 137449758998536) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 4966350856) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034555501134010) (lf 1062964968028782612) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 48929945346069) (lf 6715398556030482104350) (lf 137447141654602) (lf 48929945346069)) (node (lf 94905178124558541550665754) (lf 747686058896179222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 108856348934156) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 945838392502534166) (lf 3424553) (lf 3424553))) (node (node (lf 270365) (lf 9371873825534146887724) (lf 270365) (lf 270365)) (node (lf 516153) (lf 91270270238758) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 1126034055449444364) (lf 1777825) (lf 1777825)) (node (lf 7895891089861657165840) (lf 801734195516096548) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 129754989961386) (lf 8855419042361449857082) (lf 129754989961386) (lf 129754989961386)) (node (lf 61028197556295) (lf 141303753916490) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 9076861011850404134926) (lf 8389599349) (lf 8389599349)) (node (lf 9297861658262689251352) (lf 9002902911963730853926) (lf 9297861658262689251352) (lf 9297861658262689251352)))) (node (node (node (lf 25290780835855) (lf 6862972507520915324956) (lf 9002956961756329164850) (lf 25290780835855)) (node (lf 101717107957927) (lf 17247879180) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 11408850952) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 7748326147769501958166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 49480036745243) (lf 7379535385880762466334) (lf 9224480037820018114642) (lf 49480036745243)) (node (lf 138001260109979) (lf 765700457674129434) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369933) (lf 7382269964) (lf 8389369933) (lf 8389369933)) (node (lf 3391829) (lf 9224480004834669281302) (lf 3391829) (lf 3391829))) (node (node (lf 3624255527) (lf 7822347324439237607470) (lf 3624255527) (lf 3624255527)) (node (lf 2105521) (lf 11408850977) (lf 2105521) (lf 2105521)) (node (lf 16846266603) (lf 7305604285601620901902) (lf 16846266603) (lf 16846266603)) (node (lf 6346391609265000529936) (lf 1125997771565187108) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 105015105904783) (lf 8855401038958056620110) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465169) (lf 2105454) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 1107970178647539732) (lf 69827109511223) (lf 69827109511223)) (node (lf 6715371531134182948888) (lf 134151559610406) (lf 6715371531134182948888) (lf 6715371531134182948888)))) (node (node (node (lf 82209907429036952849055752) (lf 8855274910680699322396) (lf 115462009143366) (lf 82209907429036952849055752)) (node (lf 9076653869361651925158) (lf 945844441963970574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 108859033698312) (lf 8120901717) (lf 8120901717)) (node (lf 1153061709118423230) (lf 7748380190965030502422) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 51131384569883) (lf 8043735266125826129950) (lf 1126034055449444462) (lf 51131384569883)) (node (lf 8389107757) (lf 1157559254988521498) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 97861501337612) (lf 8523604059) (lf 8523604059)) (node (lf 3457393) (lf 765696606430642202) (lf 3457393) (lf 3457393))) (node (node (lf 101166882300070) (lf 9371927873127721943092) (lf 101166882300070) (lf 101166882300070)) (node (lf 127008023060679) (lf 945853789087875122) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 747675608435441678) (lf 139104127393965) (lf 139104127393965)) (node (lf 9371720687753653223440) (lf 14093533220) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 11879702697) (lf 9371927891819419615318) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 141303619682414) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 1107976775717404692) (lf 135805189939383) (lf 135805189939383)) (node (lf 7600878297068635340824) (lf 9002812842170206535722) (lf 7600878297068635340824) (lf 7600878297068635340824)))) (node (node (node (lf 47830836387863) (lf 9298140883638609985564) (lf 1062964968028782666) (lf 47830836387863)) (node (lf 12416622745) (lf 17247272980) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278219) (lf 1126015363751493640) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440913) (lf 97866601611286) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798350) (lf 9298122875837170237480) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 1318948) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 14093533196) (lf 778329) (lf 778329)) (node (lf 3539325) (lf 1062934181837635610) (lf 3539325) (lf 3539325))) (node (node (lf 128655344107691) (lf 9150566945342316298294) (lf 128655344107691) (lf 128655344107691)) (node (lf 5235114059) (lf 108862456578118) (lf 5235114059) (lf 5235114059)) (node (lf 132507057660081) (lf 108861181181966) (lf 132507057660081) (lf 132507057660081)) (node (lf 8043708236831480463376) (lf 137447141654564) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 133602945179827) (lf 88520752545800) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 163848) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 1125997771565187092) (lf 2056315) (lf 2056315)) (node (lf 9372026936926361485336) (lf 1125993373518872618) (lf 9372026936926361485336) (lf 9372026936926361485336))))) (node (node (node (node (lf 42333143965709) (lf 7379454319987958022172) (lf 9002902918560800620594) (lf 42333143965709)) (node (lf 134152768102578) (lf 88520752545804) (lf 134152768102578) (lf 134152768102578)) (node (lf 103367511432038939215151126) (lf 7382269960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372076526007534436538) (lf 15838576660) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210760) (lf 8043564129339985739806) (lf 129756465823826) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 1157533965952270358) (lf 138001394393267) (lf 138001394393267)) (node (lf 999920078253867162) (lf 82468338319372) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375425) (lf 129752439291926) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 9372026947921477763116) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 11141390374) (lf 1564857) (lf 1564857)) (node (lf 1925351) (lf 78070291791886) (lf 1925351) (lf 1925351)) (node (lf 9371630615761105649680) (lf 11408850980) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 34637770743847) (lf 9372026955618059157562) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 14094180434) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576213) (lf 9224480000436622770190) (lf 139104664576213) (lf 139104664576213)) (node (lf 6420178589958019465240) (lf 11140677670) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 113811198828687) (lf 9297942725255005323292) (lf 134152364916786) (lf 113811198828687)) (node (lf 135802102669479) (lf 88520215658510) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1125993373518610440) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 765694402843934742) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120409073901723) (lf 7896044219945569435678) (lf 137454792163436) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 891801247240732698) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 765703198936973324) (lf 14832853197) (lf 14832853197)) (node (lf 3359063) (lf 945840589646364698) (lf 3359063) (lf 3359063))) (node (node (lf 100067236446375) (lf 9298086850338686091310) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679561) (lf 1062942981353209898) (lf 1679561) (lf 1679561)) (node (lf 1941613) (lf 693632415322816526) (lf 1941613) (lf 1941613)) (node (lf 7526983229984559317008) (lf 1062958370958917668) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 792729753094504590) (lf 8855419053356566134862) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7583965201) (lf 16510099574) (lf 7583965201) (lf 7583965201)) (node (lf 69277219209270) (lf 108856349065236) (lf 69277219209270) (lf 69277219209270)) (node (lf 7527046284777389129752) (lf 9003074048749571244070) (lf 7527046284777389129752) (lf 7527046284777389129752)))) (node (node (node (lf 936845490254913678) (lf 7600977378459460927516) (lf 13288456262) (lf 936845490254913678)) (node (lf 9076653868811560468630) (lf 1062938032275816462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 115454224449544) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 9076545764274534137878) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 8855419026968287068190) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 1157562553523453978) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 108856617779212) (lf 6376054815) (lf 6376054815)) (node (lf 3408249) (lf 7748524308352129875994) (lf 3408249) (lf 3408249))) (node (node (lf 12349472937) (lf 9297996782744185028662) (lf 12349472937) (lf 12349472937)) (node (lf 126458200129735) (lf 141299190448178) (lf 126458200129735) (lf 126458200129735)) (node (lf 1135037413930401964) (lf 7305676343195658960910) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 7822203192758487072784) (lf 1108000964973576228) (lf 7822203192758487072784) (lf 7822203192758487072784))) (node (node (lf 11879686289) (lf 9372063002007264231514) (lf 11879686289) (lf 11879686289)) (node (lf 6040485971) (lf 141304022384750) (lf 6040485971) (lf 6040485971)) (node (lf 9150697582724241866934) (lf 945849385739436052) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 9150404799263056248856) (lf 7748524317148222898218) (lf 9150404799263056248856) (lf 9150404799263056248856)))) (node (node (node (lf 47281013456919) (lf 6346436652957855711262) (lf 1126015363751493706) (lf 47281013456919)) (node (lf 16711622809) (lf 97867339808788) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905995) (lf 16509747208) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 9224173760060007530518) (lf 3424537) (lf 3424537))) (node (node (lf 122606218076311) (lf 9372080988917983051816) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 141303082745892) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 1108000964973576204) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539327) (lf 9076897047244492931098) (lf 3539327) (lf 3539327))) (node (node (lf 24741897609229) (lf 9372026953419035902006) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1157560357452955718) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577896691) (lf 1098956382189207566) (lf 16577896691) (lf 16577896691)) (node (lf 9372026932528314974224) (lf 7305676356389798494246) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 1089973376620331187) (lf 93469293232136) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12544308438262711230484) (lf 945838390622994440) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 1062958370958917652) (lf 69827243499579) (lf 69827243499579)) (node (lf 6420178592157042720796) (lf 9076743933653255077930) (lf 6420178592157042720796) (lf 6420178592157042720796))))) (node (node (node (node (lf 41783321034765) (lf 6420241642551826022428) (lf 1062947375842672690) (lf 41783321034765)) (node (lf 31339772796967) (lf 93469293232140) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 891803990382395400) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658419772) (lf 16778215444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454294) (lf 7379517371482252951582) (lf 137453047332946) (lf 972878685320454294)) (node (lf 105015911276715) (lf 1157540563022135318) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868826) (lf 1125982378402168844) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506497) (lf 137449020801046) (lf 3506497) (lf 3506497))) (node (node (lf 3020234789) (lf 7822239238048180518958) (lf 3020234789) (lf 3020234789)) (node (lf 1548473) (lf 141298385141798) (lf 1548473) (lf 1548473)) (node (lf 958573) (lf 7305586271203111387150) (lf 958573) (lf 958573)) (node (lf 6641530507245635469328) (lf 1125993373518610468) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 61026049810447) (lf 9372026963314640552008) (lf 61026049810447) (lf 61026049810447)) (node (lf 122059751022790) (lf 141301337931858) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104664330421) (lf 891795194289242132) (lf 139104664330421) (lf 139104664330421)) (node (lf 7600770210677578252312) (lf 115459861659686) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 927837191354318991) (lf 7896026204447548293148) (lf 1098976173398802482) (lf 927837191354318991)) (node (lf 100617327796375) (lf 747686058359308302) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 11945787400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634616894) (lf 945838390623109142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119859250954395) (lf 9297996769550045495326) (lf 135256305746036) (lf 119859250954395)) (node (lf 4094124085) (lf 1157540563290570778) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 1062940778772611084) (lf 16980353237) (lf 16980353237)) (node (lf 3375457) (lf 1107970178647621658) (lf 3375457) (lf 3375457))) (node (node (lf 1384489) (lf 9150548926545760272430) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1098971778372239402) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 891790796242845710) (lf 68727060930605) (lf 68727060930605)) (node (lf 8043492064049366286352) (lf 1126008766681628708) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 1450033) (lf 9298239990318203011150) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 17249026170) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 135247849357332) (lf 140204444672183) (lf 140204444672183)) (node (lf 8855211858086892765208) (lf 1125991174495911974) (lf 8855211858086892765208) (lf 8855211858086892765208)))) (node (node (node (lf 46732801155093) (lf 9371873816738053865500) (lf 9003074066341757288518) (lf 46732801155093)) (node (lf 8120639541) (lf 1107974028549603342) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 134148203823112) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 93468555034646) (lf 2105597) (lf 2105597))) (node (node (lf 1302559) (lf 7600842277067709333544) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 97865192325156) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 1098987168514752524) (lf 17114587355) (lf 17114587355)) (node (lf 3506553) (lf 115459056353306) (lf 3506553) (lf 3506553))) (node (node (lf 3892674603) (lf 9150512902146787754038) (lf 3892674603) (lf 3892674603)) (node (lf 48933166964745) (lf 1157562555134066738) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856700463) (lf 765690009360875534) (lf 62129856700463) (lf 62129856700463)) (node (lf 7600869285471334072336) (lf 16375513124) (lf 7600869285471334072336) (lf 7600869285471334072336))) (node (node (lf 16174686353) (lf 10805583884) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 1157562559697469558) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 1098971775351734292) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 7896107267041817853976) (lf 9076689890457726533674) (lf 7896107267041817853976) (lf 7896107267041817853976)))) (node (node (node (lf 100066162573463) (lf 8043537107742221467678) (lf 16509747274) (lf 100066162573463)) (node (lf 67624059232283) (lf 115457378631700) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694859) (lf 1126029657402867720) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391773) (lf 9224263832052555104278) (lf 3391773) (lf 3391773))) (node (node (lf 122606218043535) (lf 9371765739143089799212) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 137449758998564) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 16375513100) (lf 2105567) (lf 2105567)) (node (lf 6346364587667236257808) (lf 891803990382395428) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 33538124849165) (lf 7896134307331279798330) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1318986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846348531) (lf 9224317870850037137422) (lf 16846348531) (lf 16846348531)) (node (lf 6346382606463792283672) (lf 765703203500408870) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 1482805) (lf 115454224113672) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 945840589646282760) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140459) (lf 1126008766681628692) (lf 140204713140459) (lf 140204713140459)) (node (lf 7379409283991684235292) (lf 134151828045866) (lf 7379409283991684235292) (lf 7379409283991684235292)))))) (node (node (node (node (node (lf 40133852274697) (lf 8043492070646436053020) (lf 1125993373519167530) (lf 40133852274697)) (node (lf 64324987412501) (lf 2105352) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 93461307228168) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 135247849668628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1253401) (lf 7600833264370896437278) (lf 1126029657402867786) (lf 1253401)) (node (lf 67623924949019) (lf 135250735710228) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 1126034055449444360) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440927) (lf 1107967979624677398) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843072142) (lf 9371864818334892130348) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 1157522971909570598) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 1126029657402867724) (lf 1810593) (lf 1810593)) (node (lf 7526956208386795044880) (lf 1098969576328445988) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 1062952877965025450) (lf 8043744288718243676218) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1695823) (lf 134151224066122) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 137448483930126) (lf 16309182643) (lf 16309182643)) (node (lf 7822122132363240767512) (lf 7748524314949199642662) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 43432789811215) (lf 9297933718055750565916) (lf 115460666966066) (lf 43432789811215)) (node (lf 65424633159703) (lf 141301337702412) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 891806189405683720) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067245789) (lf 1126035154961088532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50031738724379) (lf 9150404802561591132190) (lf 1126015363751723090) (lf 50031738724379)) (node (lf 138001528610971) (lf 1157562553255018518) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241820749) (lf 115454224138252) (lf 6241820749) (lf 6241820749)) (node (lf 3391821) (lf 1107967979624972310) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 8043618181331607306286) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 93469293494314) (lf 1515681) (lf 1515681)) (node (lf 16577781927) (lf 675618016813301774) (lf 16577781927) (lf 16577781927)) (node (lf 8043483056850111528976) (lf 1062947375842476068) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 97318524477583) (lf 9372081008709192351820) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059683840142) (lf 1157562557281550418) (lf 122059683840142) (lf 122059683840142)) (node (lf 1135043461982617780) (lf 891797393312530452) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 9297870665461944008728) (lf 9224317884044176670758) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 44531361882121) (lf 7822257242551085383708) (lf 13288161350) (lf 44531361882121)) (node (lf 135802505322647) (lf 891801246435426318) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 945864778902454280) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619870) (lf 1107967979624366102) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 51129237069845) (lf 7896134291938117009438) (lf 9224471044914414518380) (lf 51129237069845)) (node (lf 4094074909) (lf 88521021702170) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1062942977795899404) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 747682207921127450) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174537) (lf 8043618184630142189620) (lf 31338833174537) (lf 31338833174537)) (node (lf 5772001351) (lf 1157533967831318578) (lf 5772001351) (lf 5772001351)) (node (lf 139104396091597) (lf 1098956382188896270) (lf 139104396091597) (lf 139104396091597)) (node (lf 6420241635954756255760) (lf 134148203823140) (lf 6420241635954756255760) (lf 6420241635954756255760))) (node (node (lf 3288670225) (lf 9372026969911710318676) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 1126029660020228204) (lf 14027399313) (lf 14027399313)) (node (lf 140204310323415) (lf 1062940778772611092) (lf 140204310323415) (lf 140204310323415)) (node (lf 7896017195049270280216) (lf 97867943788586) (lf 7896017195049270280216) (lf 7896017195049270280216)))) (node (node (node (lf 46182978256917) (lf 9371909845535072895004) (lf 1126008766681956422) (lf 46182978256917)) (node (lf 12416639129) (lf 2416189460) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 115456103563272) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 9224137731262988501014) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 7896026211044618059816) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 17247584292) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 134148203823116) (lf 17114587343) (lf 17114587343)) (node (lf 3441021) (lf 134150754304026) (lf 3441021) (lf 3441021))) (node (node (lf 102266259734699) (lf 9298122883533751631926) (lf 102266259734699) (lf 102266259734699)) (node (lf 118761216090310) (lf 13288874054) (lf 118761216090310) (lf 118761216090310)) (node (lf 69276682272814) (lf 97866064740366) (lf 69276682272814) (lf 69276682272814)) (node (lf 7600977371862391160848) (lf 1126029657402867748) (lf 7600977371862391160848) (lf 7600977371862391160848))) (node (node (lf 3892740147) (lf 88520215609352) (lf 3892740147) (lf 3892740147)) (node (lf 133055538446547) (lf 1107963581577674760) (lf 133055538446547) (lf 133055538446547)) (node (lf 9445854497302812229816) (lf 11945787412) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 9150548914451132366872) (lf 93465870942250) (lf 9150548914451132366872) (lf 9150548914451132366872))))) (node (node (node (node (lf 39585103085577) (lf 9371657643955939688476) (lf 108863597101106) (lf 39585103085577)) (node (lf 134702859460787) (lf 88520215609356) (lf 134702859460787) (lf 134702859460787)) (node (lf 47834326425623) (lf 115454224138248) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501002938) (lf 115456103563284) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 31337759285257) (lf 7600842271570151194654) (lf 1108019656671526986) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1157516373765963798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356763) (lf 4966219788) (lf 138003676356763) (lf 138003676356763)) (node (lf 3391797) (lf 9002956946363166375958) (lf 3391797) (lf 3391797))) (node (node (lf 270361) (lf 7896161321232462676012) (lf 270361) (lf 270361)) (node (lf 516145) (lf 141298384846886) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 1126035154961088524) (lf 2105553) (lf 2105553)) (node (lf 8043465042451602014224) (lf 891806189405683748) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 129754989985965) (lf 9150566947541339553850) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 137449758998602) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 1098956382189502478) (lf 68727597867093) (lf 68727597867093)) (node (lf 9371648634557661675544) (lf 9076689888258703278118) (lf 9371648634557661675544) (lf 9371648634557661675544)))) (node (node (node (lf 42882966880271) (lf 7527055294175667142684) (lf 9076743938051301589042) (lf 42882966880271)) (node (lf 101717107957911) (lf 135250735710220) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 1062942977795899400) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664527037) (lf 84672461881366) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 49481915793435) (lf 7527109338470707314718) (lf 15838593132) (lf 49481915793435)) (node (lf 138001260044443) (lf 1157518573057687578) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241755165) (lf 134148203511820) (lf 6241755165) (lf 6241755165)) (node (lf 3424597) (lf 765696601867190298) (lf 3424597) (lf 3424597))) (node (node (lf 100617059377319) (lf 7896134300734210031662) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 11409825834) (lf 2105505) (lf 2105505)) (node (lf 15906726059) (lf 693632412906897422) (lf 15906726059) (lf 15906726059)) (node (lf 6420178585559972954128) (lf 108856617779236) (lf 6420178585559972954128) (lf 6420178585559972954128))) (node (node (lf 105015105872015) (lf 9150548944137946316878) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 16375881844) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 91262015537172) (lf 66528440148023) (lf 66528440148023)) (node (lf 7895963151853741735960) (lf 135251071254566) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 114910844559503) (lf 9150422815860589019164) (lf 9002956972751445442630) (lf 114910844559503)) (node (lf 9076653869361651925142) (lf 1157540562485264398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1098987168514752520) (lf 5973385241) (lf 5973385241)) (node (lf 1153061708849987774) (lf 91269531746326) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 51129237020685) (lf 8043744273325080887326) (lf 9224480056511715786868) (lf 51129237020685)) (node (lf 8389107741) (lf 1107974029354909722) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 11945787404) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 97866870046746) (lf 3482023) (lf 3482023))) (node (node (lf 11812544678) (lf 9372026952319524274228) (lf 11812544678) (lf 11812544678)) (node (lf 127008023109831) (lf 1157540564901183538) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416012) (lf 7748380186566983991310) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 6715398548333900709904) (lf 1062964968028782628) (lf 6715398548333900709904) (lf 6715398548333900709904))) (node (node (lf 11879702673) (lf 9150666042126304673878) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 135250735710318) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 1125991174495322132) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 7822239225953552613400) (lf 9076599818465178959914) (lf 7822239225953552613400) (lf 7822239225953552613400)))) (node (node (node (lf 47832447000599) (lf 9371927859933582409756) (lf 115456103563338) (lf 47832447000599)) (node (lf 16711622837) (lf 91270269943828) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978123) (lf 15838576648) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457297) (lf 8707664925995200561174) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550765582) (lf 8855419032465845207080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 2105380) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 1062964968028782604) (lf 761945) (lf 761945)) (node (lf 3359103) (lf 9076861018447473901594) (lf 3359103) (lf 3359103))) (node (node (lf 128655344124075) (lf 9298140897932261146678) (lf 128655344124075) (lf 128655344124075)) (node (lf 6040420427) (lf 141300532625478) (lf 6040420427) (lf 6040420427)) (node (lf 140753663525072) (lf 945833992576909326) (lf 140753663525072) (lf 140753663525072)) (node (lf 9371900831738748370960) (lf 1108019656671526948) (lf 9371900831738748370960) (lf 9371900831738748370960))) (node (node (lf 133603213615283) (lf 88521021014024) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158293) (lf 137447140917256) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 108856617779220) (lf 69827377979483) (lf 69827377979483)) (node (lf 9372080980121890029592) (lf 115460130095146) (lf 9372080980121890029592) (lf 9372080980121890029592))))) (node (node (node (node (lf 42334217707533) (lf 7600815248872875294748) (lf 9224263847445717893170) (lf 42334217707533)) (node (lf 134153036538034) (lf 88521021014028) (lf 134153036538034) (lf 134153036538034)) (node (lf 103367511432038939215052822) (lf 134148203511816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 901140) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 8855220868584682405918) (lf 14093762642) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 88520752971798) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 10066509836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 10067230742) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 9372080991117006307372) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 17248337958) (lf 1564849) (lf 1564849)) (node (lf 1990887) (lf 9529622542) (lf 1990887) (lf 1990887)) (node (lf 5829873768000938803216) (lf 93465870680100) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 25841409253391) (lf 9372062984415078187066) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 14093918290) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028053) (lf 82465788182548) (lf 139104933028053) (lf 139104933028053)) (node (lf 6641539518842936737816) (lf 91266847686694) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 95668115996815) (lf 6862999529118679597084) (lf 135251876560946) (lf 95668115996815)) (node (lf 105015642841255) (lf 725162012908371982) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 891810587452260360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872510601273245884) (lf 801723200399769622) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 102265185861787) (lf 8043618172535514284062) (lf 16375513198) (lf 102265185861787)) (node (lf 9224227824150619963546) (lf 88521021407258) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 891803990382395404) (lf 16980353243) (lf 16980353243)) (node (lf 3424599) (lf 10335059994) (lf 3424599) (lf 3424599))) (node (node (lf 126455515512999) (lf 9371873826633658515502) (lf 126455515512999) (lf 126455515512999)) (node (lf 1745097) (lf 1157554858015686698) (lf 1745097) (lf 1745097)) (node (lf 8389533805) (lf 747675606019506190) (lf 8389533805) (lf 8389533805)) (node (lf 7600770206279531741200) (lf 108859033698340) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 855780697969082510) (lf 9150566958536455831630) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027448525) (lf 16509837430) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 4966350868) (lf 140204444672243) (lf 140204444672243)) (node (lf 7822194189957278826520) (lf 9076861025044543668262) (lf 7822194189957278826520) (lf 7822194189957278826520)))) (node (node (node (lf 114361021759633) (lf 8043699236229295472668) (lf 134153707094086) (lf 114361021759633)) (node (lf 3825655833) (lf 88520216395790) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 606216) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 6567806584643981230102) (lf 1056889) (lf 1056889))) (node (node (lf 103364831715482) (lf 9150566932148176764958) (lf 103364831715482) (lf 103364831715482)) (node (lf 16980091067) (lf 91270269943844) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 945864778902454284) (lf 8523603999) (lf 8523603999)) (node (lf 3424633) (lf 108861986488346) (lf 3424633) (lf 3424633))) (node (node (lf 1400875) (lf 9371846809433940754486) (lf 1400875) (lf 1400875)) (node (lf 126458200178887) (lf 1157559256599134258) (lf 126458200178887) (lf 126458200178887)) (node (lf 1135039063399170220) (lf 765690006944956430) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 7895990169053459496976) (lf 1126015363751493668) (lf 7895990169053459496976) (lf 7895990169053459496976))) (node (node (lf 16174686381) (lf 9372081016405773746266) (lf 16174686381) (lf 16174686381)) (node (lf 6040502355) (lf 1108019659557224564) (lf 6040502355) (lf 6040502355)) (node (lf 9372063017957162926262) (lf 11408850964) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 9297978751853001097240) (lf 108863060230186) (lf 9297978751853001097240) (lf 9297978751853001097240)))) (node (node (node (lf 47282624069655) (lf 6420223629252828135454) (lf 15838576714) (lf 47282624069655)) (node (lf 9150418326558640242840) (lf 108862456250388) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 16778215432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 108861718052886) (lf 3490073) (lf 3490073))) (node (node (lf 105014032031887) (lf 7527055302971760164908) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 17247879204) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 1126015363751493644) (lf 1827037) (lf 1827037)) (node (lf 5756068777307456864272) (lf 9224480007033692536858) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 59926403964965) (lf 9372062982216054931510) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458688525) (lf 1157562556476244038) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846332147) (lf 115458251046926) (lf 16846332147) (lf 16846332147)) (node (lf 9372080975723843518480) (lf 7748398214159633039398) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 133053122248883) (lf 97867339808776) (lf 133053122248883) (lf 133053122248883)) (node (lf 14564368595) (lf 10066509832) (lf 14564368595) (lf 14564368595)) (node (lf 69277555056698) (lf 108859033698324) (lf 69277555056698) (lf 69277555056698)) (node (lf 6641539521041959993372) (lf 9224317886243199926314) (lf 6641539521041959993372) (lf 6641539521041959993372))))) (node (node (node (node (lf 41784394776589) (lf 6862963500321660567580) (lf 97863917453362) (lf 41784394776589)) (node (lf 34638307680295) (lf 97867339808780) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 945847186716147720) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 134148204118036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118759605141657) (lf 7600878300367170224158) (lf 1062964968163213394) (lf 118759605141657)) (node (lf 105015911276699) (lf 10805755926) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 84669777526796) (lf 6241869909) (lf 6241869909)) (node (lf 3522881) (lf 1062931982814380054) (lf 3522881) (lf 3522881))) (node (node (lf 3557105701) (lf 7896026214343152943150) (lf 3557105701) (lf 3557105701)) (node (lf 1548465) (lf 1107976778603741222) (lf 1548465) (lf 1548465)) (node (lf 892965) (lf 675618014397382670) (lf 892965) (lf 892965)) (node (lf 6862891436130552741904) (lf 891810587452260388) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 34637770711055) (lf 9372081006510169096264) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480378695822) (lf 1157559258746617938) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982863572) (lf 82468338319380) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 7822131139562495524888) (lf 8707809049979369701414) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 113261375897743) (lf 8043600157037493141532) (lf 1107983372787761202) (lf 113261375897743)) (node (lf 135801968418983) (lf 1157516373229092878) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1062947375842476040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186097745982) (lf 10066624534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119859250970779) (lf 9371783745845017919518) (lf 137455329034356) (lf 119859250970779)) (node (lf 4094124077) (lf 10805788698) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 91266847391756) (lf 14832803997) (lf 14832803997)) (node (lf 3408225) (lf 1125984577425539098) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663461) (lf 9371909855430677545006) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 1157559256062263338) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 78070291922958) (lf 62129722466349) (lf 62129722466349)) (node (lf 6346436645261274316816) (lf 115454224449572) (lf 6346436645261274316816) (lf 6346436645261274316816))) (node (node (lf 3288719405) (lf 9372062995410194464846) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 129753177505900) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440087) (lf 137447141048340) (lf 136905775440087) (lf 136905775440087)) (node (lf 9371720692151699734552) (lf 9224471006431507546150) (lf 9371720692151699734552) (lf 9371720692151699734552)))) (node (node (node (lf 46732801187861) (lf 7896161312436369653788) (lf 9076861042636729712710) (lf 46732801187861)) (node (lf 3825541145) (lf 1157560353694859278) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 135247849668616) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 8707628897198181531670) (lf 2105593) (lf 2105593))) (node (node (lf 17044242358287) (lf 8043564134837543878696) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 108856349065249) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 1126008766681628684) (lf 14967070879) (lf 14967070879)) (node (lf 3539321) (lf 945840591525789722) (lf 3539321) (lf 3539321))) (node (node (lf 3892690987) (lf 8855392018564662329398) (lf 3892690987) (lf 3892690987)) (node (lf 1477229061658452038) (lf 108862456283206) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 69826438094895) (lf 9076563774274997141518) (lf 69826438094895) (lf 69826438094895)) (node (lf 7379517363785671557136) (lf 16509747236) (lf 7379517363785671557136) (lf 7379517363785671557136))) (node (node (lf 1466419) (lf 88520216551438) (lf 1466419) (lf 1466419)) (node (lf 1089990970954121427) (lf 115454223941640) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710259286072) (lf 1107978974740693012) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 7896134288639582126104) (lf 9224263843047671382058) (lf 7896134288639582126104) (lf 7896134288639582126104)))) (node (node (node (lf 117658348617879) (lf 8855193846986918133790) (lf 16778215498) (lf 117658348617879)) (node (lf 34638576115755) (lf 2105364) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 134148204118024) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 10066935830) (lf 3490077) (lf 3490077))) (node (node (lf 7010483411371519295630) (lf 8043618180232095678508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 141304022384676) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 16509747212) (lf 1826977) (lf 1826977)) (node (lf 6420151563962208682000) (lf 91264431472676) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 59926403915789) (lf 8043708259921224646714) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802504204) (lf 2105418) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275)) (node (lf 6715317487938654404632) (lf 7305712385186817523750) (lf 6715317487938654404632) (lf 6715317487938654404632))) (node (node (lf 31339638579237) (lf 115459526115336) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416787) (lf 10334978056) (lf 16443416787) (lf 16443416787)) (node (lf 139105067163867) (lf 115454224449556) (lf 139105067163867) (lf 139105067163867)) (node (lf 7526983236581629083676) (lf 135251339690026) (lf 7526983236581629083676) (lf 7526983236581629083676)))))) (node (node (node (node (node (lf 40134926016521) (lf 8855148809891132719132) (lf 9076897056040585953322) (lf 40134926016521)) (node (lf 64324987297813) (lf 10805428232) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 97859890610184) (lf 48934106587207) (lf 48934106587207)) (node (lf 138004481663163) (lf 137447141359636) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 13745439023113) (lf 8043555122140730982430) (lf 134148204118090) (lf 13745439023113)) (node (lf 67623924883483) (lf 141303753916436) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733439131) (lf 1126035154961088520) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490079) (lf 1125982378402594838) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 7896134299634698403884) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 891803996489564198) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 134148204118028) (lf 1777873) (lf 1777873)) (node (lf 7600743184681767469072) (lf 1107976775717404708) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 129754184655018) (lf 9298122885732774887482) (lf 129754184655018) (lf 129754184655018)) (node (lf 61028331806795) (lf 141303619682378) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 1062927584767868942) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 7895909108658213191704) (lf 108862791794726) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 43433863553039) (lf 9371720694350722990108) (lf 8707809056576439468082) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 141303082745868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 93463454760968) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067245757) (lf 693636808403271702) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 9297978755151535980574) (lf 9076897078030818508882) (lf 50031738740763)) (node (lf 102816351084699) (lf 141297579229210) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 294924) (lf 8389369941) (lf 8389369941)) (node (lf 3457357) (lf 1125982378402889750) (lf 3457357) (lf 3457357))) (node (node (lf 3087335463) (lf 9297996778346138517550) (lf 3087335463) (lf 3087335463)) (node (lf 2105529) (lf 945849391041364010) (lf 2105529) (lf 2105529)) (node (lf 15503777959) (lf 9002686725987477143566) (lf 15503777959) (lf 15503777959)) (node (lf 9371648630159615164432) (lf 97863917256740) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 105015105904807) (lf 7896161339924160348238) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465229) (lf 17248911468) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 10334978068) (lf 2023543) (lf 2023543)) (node (lf 9371657641756916432920) (lf 129753513033766) (lf 9371657641756916432920) (lf 9371657641756916432920)))) (node (node (node (lf 82209907429036952849072140) (lf 7896044218846057807900) (lf 1062958370958950470) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 88520216100878) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 13288128520) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118619838) (lf 1125982378402283542) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 33537051025421) (lf 8043708244528061857822) (lf 9224480052113669275756) (lf 33537051025421)) (node (lf 8389107765) (lf 141297579835418) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 93465870680076) (lf 6376087639) (lf 6376087639)) (node (lf 3539297) (lf 9224119719063502241818) (lf 3539297) (lf 3539297))) (node (node (lf 10920724719606218145800) (lf 9371873829932193398836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118211393167559) (lf 97867340005426) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091565) (lf 1107963581577854990) (lf 139104396091565) (lf 139104396091565)) (node (lf 7600833256674315042832) (lf 135247849668644) (lf 7600833256674315042832) (lf 7600833256674315042832))) (node (node (lf 7583703057) (lf 8855419057754612645974) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 1126029657872744556) (lf 16174948497) (lf 16174948497)) (node (lf 140204310323383) (lf 91266847391764) (lf 140204310323383) (lf 140204310323383)) (node (lf 9371756720948718764056) (lf 8707664936990316838954) (lf 9371756720948718764056) (lf 9371756720948718764056)))) (node (node (node (lf 1237015) (lf 8855419025868775440412) (lf 9224480031222948347974) (lf 1237015)) (node (lf 16711622839) (lf 10804822036) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1098993765584617480) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 801723202010497046) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 8043618178033072422952) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 115454224138273) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 135247849668620) (lf 14966972575) (lf 14966972575)) (node (lf 3473789) (lf 135250265948186) (lf 3473789) (lf 3473789))) (node (node (lf 1053944579064430763) (lf 9371909859828724056118) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50033081294923) (lf 17248600134) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 801718806379905038) (lf 1974385) (lf 1974385)) (node (lf 7822347307946563190800) (lf 134148204118052) (lf 7822347307946563190800) (lf 7822347307946563190800))) (node (node (lf 3892756531) (lf 10804690952) (lf 3892756531) (lf 3892756531)) (node (lf 1744981) (lf 82464848642056) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 1062947375842476052) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 9298122867041077215256) (lf 1098971775351996458) (lf 9298122867041077215256) (lf 9298122867041077215256))))) (node (node (node (node (lf 39585103151113) (lf 6641584557038233780252) (lf 8707755013380910923826) (lf 39585103151113)) (node (lf 103366442524850) (lf 10804690956) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426781003799) (lf 294920) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034554964132026) (lf 1098993765584617492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 48929945329673) (lf 7822203200455068467230) (lf 1126034055449444426) (lf 48929945329673)) (node (lf 103916399648939) (lf 765700457405693974) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 163852) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359031) (lf 9076743922658138800150) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 9298122878036193493036) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 945847192018108454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 765690004797292558) (lf 1712289) (lf 1712289)) (node (lf 8855121781696298680336) (lf 93463454760996) (lf 8855121781696298680336) (lf 8855121781696298680336))) (node (node (lf 1433647) (lf 9298140900131284402234) (lf 1433647) (lf 1433647)) (node (lf 61029271330891) (lf 141304022384714) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727597867061) (lf 1107963581578461198) (lf 68727597867061) (lf 68727597867061)) (node (lf 6198817661073102192664) (lf 9224263840848648126502) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 42884040622095) (lf 7600842270470639566876) (lf 129754318340146) (lf 42884040622095)) (node (lf 135802102669491) (lf 137449758998540) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 1098971775351734280) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 9076491721079005593622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 49481915809819) (lf 7600896314765679738910) (lf 134156257230956) (lf 49481915809819)) (node (lf 7010609527555859234970) (lf 801729254693158938) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 135247849357324) (lf 8389369885) (lf 8389369885)) (node (lf 3490133) (lf 891797393312612378) (lf 3490133) (lf 3490133))) (node (node (lf 127005875314855) (lf 8043708253324154880046) (lf 127005875314855) (lf 127005875314855)) (node (lf 9445588753034933305504) (lf 11409563690) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846250155) (lf 7748326143371455447054) (lf 16846250155) (lf 16846250155)) (node (lf 6715326490739862650896) (lf 945864778902454308) (lf 6715326490739862650896) (lf 6715326490739862650896))) (node (node (lf 7010555477762724118670) (lf 9298122896727891165262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 17248977012) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 93461307228180) (lf 69826975031351) (lf 69826975031351)) (node (lf 8043537104443686584344) (lf 137450094542886) (lf 8043537104443686584344) (lf 8043537104443686584344)))) (node (node (node (lf 114359947894926) (lf 9297996768450533867548) (lf 9224317901636362715206) (lf 114359947894926)) (node (lf 9076626847213796245654) (lf 10805690382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 1107994367903711240) (lf 8120901705) (lf 8120901705)) (node (lf 2105473) (lf 747680008897871894) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 8855401012569777553438) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 1157560354500165658) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 97863917256716) (lf 6376054863) (lf 6376054863)) (node (lf 3506545) (lf 801725403449671706) (lf 3506545) (lf 3506545))) (node (node (lf 12349415590) (lf 9372080995515052818484) (lf 12349415590) (lf 12349415590)) (node (lf 117661570236615) (lf 11946696754) (lf 117661570236615) (lf 117661570236615)) (node (lf 1135039063399415980) (lf 91268994875406) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 7527055287578597376016) (lf 115456103563300) (lf 7527055287578597376016) (lf 7527055287578597376016))) (node (node (lf 16174686383) (lf 9298239996915272777818) (lf 16174686383) (lf 16174686383)) (node (lf 49483795300435) (lf 141303753916526) (lf 49483795300435) (lf 49483795300435)) (node (lf 9372063017957968363702) (lf 891806189405683732) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 7896026202248525037592) (lf 9224173771055123808298) (lf 7896026202248525037592) (lf 7896026202248525037592)))) (node (node (node (lf 47832447049751) (lf 9372026939125384740892) (lf 1098993765584617546) (lf 47832447049751)) (node (lf 12416524441) (lf 93469293232148) (lf 12416524441) (lf 12416524441)) (node (lf 51133398212635) (lf 901128) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490065) (lf 801723204426416150) (lf 3490065) (lf 3490065))) (node (node (lf 87421577519247) (lf 9371927866530652176424) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 129749620129825) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 115456103563276) (lf 1056857) (lf 1056857)) (node (lf 3383707) (lf 1107970178648227866) (lf 3383707) (lf 3383707))) (node (node (lf 1417261) (lf 9371927874227233570870) (lf 1417261) (lf 1417261)) (node (lf 6040436811) (lf 1157559257941311558) (lf 6040436811) (lf 6040436811)) (node (lf 140753663295664) (lf 9530064910) (lf 140753663295664) (lf 140753663295664)) (node (lf 9298122862643030704144) (lf 1126034055449444388) (lf 9298122862643030704144) (lf 9298122862643030704144))) (node (node (lf 133603213631667) (lf 10804822024) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262711230546) (lf 82465788182536) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827377979451) (lf 945864778902454292) (lf 69827377979451) (lf 69827377979451)) (node (lf 6198817663272125448220) (lf 945849387618811946) (lf 6198817663272125448220) (lf 6198817663272125448220))))) (node (node (node (node (lf 42334217805837) (lf 7895963154052764991516) (lf 945853783786209330) (lf 42334217805837)) (node (lf 134153036562613) (lf 141297579147276) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748167) (lf 135247849357320) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 16375513108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165808427158) (lf 6862999530218191224862) (lf 134154512400466) (lf 101165808427158)) (node (lf 138001394393259) (lf 141297311105046) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967399051418) (lf 1098960780235292684) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3440961) (lf 134150485868566) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 9371756733043346669614) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 1062940782329954342) (lf 1564833) (lf 1564833)) (node (lf 1990891) (lf 1107963581577723918) (lf 1990891) (lf 1990891)) (node (lf 6198808649475800924176) (lf 1098971775351734308) (lf 6198808649475800924176) (lf 6198808649475800924176))) (node (node (lf 61026049810471) (lf 9372080998813587701818) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 17248698450) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028021) (lf 747680004065902612) (lf 139104933028021) (lf 139104933028021)) (node (lf 6862900447727854010392) (lf 1098969576328740902) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 113260302041231) (lf 8043591149838238384156) (lf 137450899849266) (lf 113260302041231)) (node (lf 105015642841239) (lf 725164211931660302) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 97861501337608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 891795194289356822) (lf 2089087) (lf 2089087))) (node (node (lf 119857371906203) (lf 8855274911780210950174) (lf 16509747310) (lf 119857371906203)) (node (lf 9224218816401005428890) (lf 141297579540506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853149) (lf 945847186716147724) (lf 14832853149) (lf 14832853149)) (node (lf 3359067) (lf 1062934181702828058) (lf 3359067) (lf 3359067))) (node (node (lf 126456052383911) (lf 7896161322331974303790) (lf 126456052383911) (lf 126456052383911)) (node (lf 1745101) (lf 93469293789226) (lf 1745101) (lf 1745101)) (node (lf 7584194637) (lf 765690004797423630) (lf 7584194637) (lf 7584194637)) (node (lf 7822131135164449013776) (lf 1098987168514752548) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 855780697969049742) (lf 9298140911126400680014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 17248993398) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672231) (lf 294932) (lf 140204444672231) (lf 140204444672231)) (node (lf 7895981166252251250712) (lf 1098969576329035814) (lf 7895981166252251250712) (lf 7895981166252251250712)))) (node (node (node (lf 29139004497941) (lf 7896134290838605381660) (lf 135253218738246) (lf 29139004497941)) (node (lf 3825639465) (lf 141296774529038) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 129749620441096) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 765694404991467542) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224602) (lf 9298140884738121613342) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685058221) (lf 93469293232164) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 13288128524) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 9224263834251578359834) (lf 3449251) (lf 3449251))) (node (node (lf 32438747504683) (lf 7896134305132256542774) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 1107983375673507890) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 7748398200965493506062) (lf 69826572574799) (lf 69826572574799)) (node (lf 8043564121643404345360) (lf 15838576676) (lf 8043564121643404345360) (lf 8043564121643404345360))) (node (node (lf 11879653521) (lf 9372063014101892137072) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 1157560360539963508) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372058511608756486326) (lf 1062942977795899412) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 9371765728147973521432) (lf 891806192090267690) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 47282624118807) (lf 6715371534432717832222) (lf 901194) (lf 47282624118807)) (node (lf 1531963) (lf 10805133332) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 129749754937352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 891795196973989910) (lf 3522841) (lf 3522841))) (node (node (lf 122606218076303) (lf 7527082324569524437036) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 141303619682340) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 15838576652) (lf 1827033) (lf 1827033)) (node (lf 5829855753602429288464) (lf 765703198936973348) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 59926403964941) (lf 9372080996614564446262) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 115459526115402) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 945833994456023054) (lf 16443662547) (lf 16443662547)) (node (lf 5829873772398985314328) (lf 93469628776486) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 133053390684339) (lf 108862456250376) (lf 133053390684339) (lf 133053390684339)) (node (lf 134704738771155) (lf 82470754238472) (lf 134704738771155) (lf 134704738771155)) (node (lf 68177976049722) (lf 1098987168514752532) (lf 68177976049722) (lf 68177976049722)) (node (lf 6715326497336932417564) (lf 129753781469226) (lf 6715326497336932417564) (lf 6715326497336932417564))))) (node (node (node (node (lf 41784394874893) (lf 7600833263271384809500) (lf 1098976173398507570) (lf 41784394874893)) (node (lf 30239992635415) (lf 108862456250380) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 11140382728) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672121417788) (lf 135247849963540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 7822239229252087496734) (lf 9003074072938827055186) (lf 1269787)) (node (lf 138001528610995) (lf 17248206870) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869901) (lf 97859890610188) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 9003074039953478221846) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 9150404811357684154414) (lf 3557138469) (lf 3557138469)) (node (lf 1548449) (lf 1157560355305472038) (lf 1548449) (lf 1548449)) (node (lf 958501) (lf 7748308128972945932302) (lf 958501) (lf 958501)) (node (lf 7379400270195359711248) (lf 97861501337636) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 61026049777679) (lf 8855419052257054507084) (lf 61026049777679) (lf 61026049777679)) (node (lf 114363102445710) (lf 1108000967859552338) (lf 114363102445710) (lf 114363102445710)) (node (lf 1135043461982863540) (lf 945838390622994452) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 7895918115857467949080) (lf 945847188595556390) (lf 7895918115857467949080) (lf 7895918115857467949080)))) (node (node (node (lf 1187857) (lf 9297978754052024352796) (lf 1125997771565678642) (lf 1187857)) (node (lf 135801968418967) (lf 765700456868823054) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 1107983372787269640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711701987074490430) (lf 1062931982679572502) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1286173) (lf 7600977379558972555294) (lf 137455463252086) (lf 1286173)) (node (lf 4094124061) (lf 17248239642) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 891806189405683724) (lf 16980353229) (lf 16980353229)) (node (lf 3440993) (lf 747682205505208346) (lf 3440993) (lf 3440993))) (node (node (lf 31338833174565) (lf 9371927869829187059758) (lf 31338833174565) (lf 31338833174565)) (node (lf 47284235075655) (lf 1107978977626996778) (lf 47284235075655) (lf 47284235075655)) (node (lf 68726792233005) (lf 945833992576598030) (lf 68726792233005) (lf 68726792233005)) (node (lf 6420223621556246741008) (lf 606244) (lf 6420223621556246741008) (lf 6420223621556246741008))) (node (node (lf 3288719377) (lf 9372081009808703979598) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 141303082762348) (lf 16174948557) (lf 16174948557)) (node (lf 136905775440055) (lf 891803990382395412) (lf 136905775440055) (lf 136905775440055)) (node (lf 6715398552731947221016) (lf 7305712387385840779306) (lf 6715398552731947221016) (lf 6715398552731947221016)))) (node (node (node (lf 28589181566997) (lf 8043735265026314502172) (lf 9224434995226674561094) (lf 28589181566997)) (node (lf 8120639513) (lf 1125988427059118094) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 137447141359624) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 765694407407386646) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870935) (lf 7822230227550390878248) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 108862456250404) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 115454224449548) (lf 14967038159) (lf 14967038159)) (node (lf 3375485) (lf 9076743924857162055706) (lf 3375485) (lf 3375485))) (node (node (lf 102816082665643) (lf 9371900852629469298742) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477229061658451976) (lf 141300532330566) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 69276749652046) (lf 9224137726864941989902) (lf 69276749652046) (lf 69276749652046)) (node (lf 7822239221555506102288) (lf 16778215460) (lf 7822239221555506102288) (lf 7822239221555506102288))) (node (node (lf 32439284441139) (lf 10805583892) (lf 32439284441139) (lf 32439284441139)) (node (lf 119861130461395) (lf 98312) (lf 119861130461395) (lf 119861130461395)) (node (lf 13872528070710125068344) (lf 1125993373518610452) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 7896161310237346398232) (lf 945849385739698218) (lf 7896161310237346398232) (lf 7896161310237346398232)))) (node (node (node (lf 963870386419859607) (lf 9371702681051725103134) (lf 129749754937418) (lf 963870386419859607)) (node (lf 34638576050203) (lf 141303082745876) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626072694811) (lf 135247849963528) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522845) (lf 1062931982679883798) (lf 3522845) (lf 3522845))) (node (node (lf 8191075032088930599054) (lf 9371783753541599313964) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 765703206922960934) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 16778215436) (lf 1810649) (lf 1810649)) (node (lf 6641512492847125954576) (lf 945847186716147748) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 130304007577771) (lf 9298086856935755857978) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513101) (lf 141303082745930) (lf 15906513101) (lf 15906513101)) (node (lf 16577880243) (lf 9530359822) (lf 16577880243) (lf 16577880243)) (node (lf 6862891440528599253016) (lf 801731998103519270) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 33538661834789) (lf 115457378631688) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443449557) (lf 84669777526792) (lf 16443449557) (lf 16443449557)) (node (lf 139105067163835) (lf 606228) (lf 139105067163835) (lf 139105067163835)) (node (lf 7600770212876601507868) (lf 137450362978346) (lf 7600770212876601507868) (lf 7600770212876601507868)))))) (node (node (node (node (node (lf 40134926082057) (lf 9150296715071022415900) (lf 9224471008630530801706) (lf 40134926082057)) (node (lf 93091568025198314593337364) (lf 135250735710216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470535) (lf 108856349065224) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034555501134042) (lf 14093533204) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 31337759301653) (lf 9297933719155262193694) (lf 135247849963594) (lf 31337759301653)) (node (lf 94905178124558541550665770) (lf 137449758998548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003676356819) (lf 9529573388) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522847) (lf 115458787917846) (lf 3522847) (lf 3522847))) (node (node (lf 270367) (lf 9298086849239174463532) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 1157533967026012198) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1108019656671526924) (lf 2105561) (lf 2105561)) (node (lf 7822104113566684741648) (lf 1125991174495322148) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 1062952877965025450) (lf 9371909862027747311674) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 52232104534087) (lf 135250735710282) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007157) (lf 9003074035555431710734) (lf 2007157) (lf 2007157)) (node (lf 8043483061248158040088) (lf 8707755006783841157158) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 43433863667727) (lf 6715398554930970476572) (lf 945853785665323058) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 10805428236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 945849385739436040) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067180221) (lf 6567734527049943171094) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31887850700827) (lf 9371765731446508404766) (lf 9224471030620763357266) (lf 31887850700827)) (node (lf 138001260109995) (lf 747686059164614682) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 129749620129804) (lf 6241820701) (lf 6241820701)) (node (lf 3375445) (lf 9224470997635414523926) (lf 3375445) (lf 3375445))) (node (node (lf 3624206375) (lf 9371783754641110941742) (lf 3624206375) (lf 3624206375)) (node (lf 1450145) (lf 945849388893880362) (lf 1450145) (lf 1450145)) (node (lf 135255433986214) (lf 9224047654872394416142) (lf 135255433986214) (lf 135255433986214)) (node (lf 6198817656675055681552) (lf 1107983372787269668) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 96218744414351) (lf 8043744299713359953998) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465225) (lf 1319022) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 84669777526804) (lf 69827109511255) (lf 69827109511255)) (node (lf 6641584554839210524696) (lf 11140972582) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 82209907429036952849072136) (lf 8043618171436002656284) (lf 1126008766681661510) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 141296774234126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1062958370958917640) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 7305658333195195957270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237069837) (lf 9371873817837565493278) (lf 1108019656671527022) (lf 51129237069837)) (node (lf 4094009373) (lf 1098966830100152346) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 891810587452260364) (lf 6376087631) (lf 6376087631)) (node (lf 3391845) (lf 93468823470106) (lf 3391845) (lf 3391845))) (node (node (lf 101166882300070) (lf 8043744285419708792884) (lf 101166882300070) (lf 101166882300070)) (node (lf 127007486189767) (lf 141299190153266) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507057627309) (lf 1125977980355772430) (lf 132507057627309) (lf 132507057627309)) (node (lf 8043555114444149587984) (lf 137447141359652) (lf 8043555114444149587984) (lf 8043555114444149587984))) (node (node (lf 11879702701) (lf 9298140915524447191126) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 1157562559026380908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 1098969576328445972) (lf 140204310192311) (lf 140204310192311)) (node (lf 7379517368183718068248) (lf 801734199542693930) (lf 7379517368183718068248) (lf 7379517368183718068248)))) (node (node (node (lf 30238650343447) (lf 9150566931048665137180) (lf 14093533258) (lf 30238650343447)) (node (lf 12416622761) (lf 8657338388) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1108000964973576200) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7748434234160559046678) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798358) (lf 7896161319033439420456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 115457378631716) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 137447141359628) (lf 17114587295) (lf 17114587295)) (node (lf 3506557) (lf 137449289236506) (lf 3506557) (lf 3506557))) (node (node (lf 128654538801323) (lf 8855419040162426601526) (lf 128654538801323) (lf 128654538801323)) (node (lf 49483258363979) (lf 1157554859894734918) (lf 49483258363979) (lf 49483258363979)) (node (lf 13577380161132188794928) (lf 9002812826777043746830) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 7896134284241535614992) (lf 135247849963556) (lf 7896134284241535614992) (lf 7896134284241535614992))) (node (node (lf 102816619602099) (lf 17247141896) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 115454224007176) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 97863917256724) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 9371909843336049639448) (lf 1107978974740955178) (lf 9371909843336049639448) (lf 9371909843336049639448))))) (node (node (node (node (lf 24740957921293) (lf 6862945485923151052828) (lf 891810590136778802) (lf 24740957921293)) (node (lf 1098981675520925874) (lf 17247141900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426780905495) (lf 129749620129800) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 1126015363751493652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 7895990176750040891422) (lf 1126035154961088586) (lf 84628054252200188107210772)) (node (lf 103916399648923) (lf 1157522970835828758) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967399051474) (lf 82465788182540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3359035) (lf 9224317875248083648534) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 9371927868729675431980) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 1157540564095877158) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 891790796242714638) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9297843639466133225488) (lf 945849385739436068) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 26941189349415) (lf 9371927876426256826426) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104534031) (lf 14093533217) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727329169461) (lf 9076897040647423164430) (lf 68727329169461) (lf 68727329169461)) (node (lf 6346391613663047041048) (lf 945847186716442662) (lf 6346391613663047041048) (lf 6346391613663047041048)))) (node (node (node (lf 42884040736783) (lf 7895990175650529263644) (lf 11946278962) (lf 42884040736783)) (node (lf 101717107859607) (lf 141304022384652) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1107978974740693000) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 747680004066017302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120409073885339) (lf 7822257243650597011486) (lf 135255768875116) (lf 120409073885339)) (node (lf 9224227824150620029098) (lf 1157522971104264218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 137447141048332) (lf 14832853205) (lf 14832853205)) (node (lf 3539285) (lf 84667361689626) (lf 3539285) (lf 3539285))) (node (node (lf 127005875364007) (lf 9150512897748741242926) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295867593) (lf 17248370730) (lf 14295867593) (lf 14295867593)) (node (lf 137454793089194) (lf 84671925010446) (lf 137454793089194) (lf 137454793089194)) (node (lf 6862900443329807499280) (lf 13288128548) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 855780697969082534) (lf 9371909873022863589454) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436416017) (lf 16509747233) (lf 5436416017) (lf 5436416017)) (node (lf 65978684325942) (lf 97859890610196) (lf 65978684325942) (lf 65978684325942)) (node (lf 7379472332187444281368) (lf 1062940778907402278) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 936845490254913678) (lf 9371783744745506291740) (lf 129755660517446) (lf 936845490254913678)) (node (lf 9076653869361651826838) (lf 17248141326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 1126008766681628680) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 9002758787979561713686) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280076) (lf 9371909846634584522782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 1125988427864424474) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 1107983372787269644) (lf 8523604055) (lf 8523604055)) (node (lf 3375481) (lf 891797393581326362) (lf 3375481) (lf 3375481))) (node (node (lf 101166882300070) (lf 8043618185729653817398) (lf 101166882300070) (lf 101166882300070)) (node (lf 126457663258823) (lf 17248436274) (lf 126457663258823) (lf 126457663258823)) (node (lf 1080994218401956012) (lf 747675610851360782) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 7600842263873569800208) (lf 1098993765584617508) (lf 7600842263873569800208) (lf 7600842263873569800208))) (node (node (lf 11879686313) (lf 9372026973210245202010) (lf 11879686313) (lf 11879686313)) (node (lf 5772050515) (lf 137449758998638) (lf 5772050515) (lf 5772050515)) (node (lf 9372063017957968232630) (lf 93463454760980) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 8855256894083166552088) (lf 891806189674348586) (lf 8855256894083166552088) (lf 8855256894083166552088)))) (node (node (node (lf 29688827412503) (lf 9372080982320913285148) (lf 1108000964973576266) (lf 29688827412503)) (node (lf 16711622825) (lf 141298653020180) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 16375513096) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408153) (lf 9002812831175090257942) (lf 3408153) (lf 3408153))) (node (node (lf 105014032031895) (lf 9372026945722454507560) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228243487) (lf 129751030005796) (lf 4228243487) (lf 4228243487)) (node (lf 729121) (lf 1098993765584617484) (lf 729121) (lf 729121)) (node (lf 3506559) (lf 1125984577426145306) (lf 3506559) (lf 3506559))) (node (node (lf 33538124898341) (lf 9298239977124063477814) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 1107994370789785670) (lf 1679437) (lf 1679437)) (node (lf 1153054011597390000) (lf 1062927584633372686) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 9371927853336512643088) (lf 1126035154961088548) (lf 9371927853336512643088) (lf 9371927853336512643088))) (node (node (lf 102266796671155) (lf 91270269943816) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400632852) (lf 82468338319368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727731871803) (lf 13288128532) (lf 68727731871803) (lf 68727731871803)) (node (lf 6346391615862070296604) (lf 9002956957358282653738) (lf 6346391615862070296604) (lf 6346391615862070296604))))) (node (node (node (node (lf 24191134990349) (lf 8043537106642709839900) (lf 11945984050) (lf 24191134990349)) (node (lf 1499191) (lf 91270269943820) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 137447141048328) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658419804) (lf 16509747220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118757994471574) (lf 8043591150937750011934) (lf 135254024044626) (lf 118757994471574)) (node (lf 138001394393243) (lf 945844442500841494) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126020867820241050) (lf 1107967979624251404) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3473729) (lf 135249997512726) (lf 3473729) (lf 3473729))) (node (node (lf 29140078370853) (lf 7600878309163263246382) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 91270270533670) (lf 2105535) (lf 2105535)) (node (lf 16242262246) (lf 675618011847245838) (lf 16242262246) (lf 16242262246)) (node (lf 6420169578360718196752) (lf 1107978974740693028) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 34637770743823) (lf 9298122893429356281928) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 115459526344786) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 765694402843820052) (lf 136905641074869) (lf 136905641074869)) (node (lf 7379409281792660979736) (lf 1125991174495617062) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 113261375783055) (lf 6863008536317934354460) (lf 1062947375977168946) (lf 113261375783055)) (node (lf 135802505322675) (lf 88520215789582) (lf 135802505322675) (lf 135802505322675)) (node (lf 9076798002144061571222) (lf 945853783786012680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243729007) (lf 82468338434070) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 981886983952629915) (lf 9150422816960100646942) (lf 16778215534) (lf 981886983952629915)) (node (lf 9224227823600260169882) (lf 945844442769276954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 11140382732) (lf 14832804045) (lf 14832804045)) (node (lf 3473755) (lf 84669777608730) (lf 3473755) (lf 3473755))) (node (node (lf 126456052433063) (lf 8043744282121173909550) (lf 126456052433063) (lf 126456052433063)) (node (lf 14228750536) (lf 141298653577258) (lf 14228750536) (lf 14228750536)) (node (lf 68727060930637) (lf 801718802353258510) (lf 68727060930637) (lf 68727060930637)) (node (lf 7895918111459421437968) (lf 1107994367903711268) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 855780147877691534) (lf 9371927887421373104206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948559) (lf 16778535034) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 7382269972) (lf 140204444672215) (lf 140204444672215)) (node (lf 8043555118842196099096) (lf 1107976775717994534) (lf 8043555118842196099096) (lf 8043555118842196099096)))) (node (node (node (lf 46731190542357) (lf 9298086840443081441308) (lf 137452242026566) (lf 46731190542357)) (node (lf 3825639449) (lf 1098966829294845966) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 7382581256) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 7748398205363540017174) (lf 2105599) (lf 2105599))) (node (node (lf 120958896832669) (lf 9371927861033094037534) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685058205) (lf 97859890610209) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 108859033698316) (lf 14967070927) (lf 14967070927)) (node (lf 3473785) (lf 10335371290) (lf 3473785) (lf 3473785))) (node (node (lf 3087368235) (lf 8855364996966898057270) (lf 3087368235) (lf 3087368235)) (node (lf 44535120453641) (lf 1157560356110778418) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574767) (lf 93468018163726) (lf 69826572574767) (lf 69826572574767)) (node (lf 8855220860888101011472) (lf 901156) (lf 8855220860888101011472) (lf 8855220860888101011472))) (node (node (lf 16174686377) (lf 9372081028500401651824) (lf 16174686377) (lf 16174686377)) (node (lf 133605092925651) (lf 1157562559563251828) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 93465870680084) (lf 2039929) (lf 2039929)) (node (lf 8043618169236979400728) (lf 9002902914162754109482) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 118209782210711) (lf 7895963155152276619294) (lf 16375513162) (lf 118209782210711)) (node (lf 33539064422427) (lf 115459526115348) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626341195803) (lf 1108015258624950280) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375389) (lf 9002902903167637831702) (lf 3375389) (lf 3375389))) (node (node (lf 105014031999119) (lf 9297978762848117375020) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325103) (lf 135250735710244) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 901132) (lf 1827025) (lf 1827025)) (node (lf 6198790635077291409424) (lf 801731996492808228) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 26941055082509) (lf 8043699252721969889338) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285802504266) (lf 141301337702474) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16443662515) (lf 9076743918260092289038) (lf 16443662515) (lf 16443662515)) (node (lf 6198808653873847435288) (lf 8707628905994274553894) (lf 6198808653873847435288) (lf 6198808653873847435288))) (node (node (lf 133053390700723) (lf 10805133320) (lf 133053390700723) (lf 133053390700723)) (node (lf 14832804051) (lf 1125982378402168840) (lf 14832804051) (lf 14832804051)) (node (lf 69277487677498) (lf 1107994367903711252) (lf 69277487677498) (lf 69277487677498)) (node (lf 6862900449926877265948) (lf 11409408042) (lf 6862900449926877265948) (lf 6862900449926877265948))))) (node (node (node (node (lf 1171471) (lf 7895981168451274506268) (lf 1107983372787466290) (lf 1171471)) (node (lf 65424633258023) (lf 10805133324) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 91266847391752) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792886373586534460) (lf 137447141654548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673631771) (lf 8043600158137004769310) (lf 1098993765584846930) (lf 32437673631771)) (node (lf 105015911211163) (lf 1157560354231730198) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369947) (lf 108856349065228) (lf 8389369947) (lf 8389369947)) (node (lf 3424585) (lf 9224434968838395494422) (lf 3424585) (lf 3424585))) (node (node (lf 28590255439909) (lf 9297978763947629002798) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105533) (lf 1157562554328760358) (lf 2105533) (lf 2105533)) (node (lf 195720855257124) (lf 82472901722126) (lf 195720855257124) (lf 195720855257124)) (node (lf 7600761199080276983824) (lf 945853783786012708) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 97318524510375) (lf 9298140910026889052236) (lf 97318524510375) (lf 97318524510375)) (node (lf 122059751022734) (lf 1157560358258262098) (lf 122059751022734) (lf 122059751022734)) (node (lf 1117027414004367540) (lf 10066509844) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 8043492068447412797464) (lf 9002956955159259398182) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 9346855575561) (lf 9371765730346996776988) (lf 9076897060438632464434) (lf 9346855575561)) (node (lf 105015642742935) (lf 801729253887852558) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1125997771565187080) (lf 1777753) (lf 1777753)) (node (lf 140204578889951) (lf 82470754353174) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 15944730714125) (lf 8043699237328807100446) (lf 1099008059236008044) (lf 15944730714125)) (node (lf 8389107771) (lf 1062938033081122842) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 945849385739436044) (lf 14832738461) (lf 14832738461)) (node (lf 3473761) (lf 7748380193164053757978) (lf 3473761) (lf 3473761))) (node (node (lf 22542605918217) (lf 9372062977818008420398) (lf 22542605918217) (lf 22542605918217)) (node (lf 5235081287) (lf 1157562554597195818) (lf 5235081287) (lf 5235081287)) (node (lf 139104127639757) (lf 9529753614) (lf 139104127639757) (lf 139104127639757)) (node (lf 6715371526736136437776) (lf 129749620441124) (lf 6715371526736136437776) (lf 6715371526736136437776))) (node (node (lf 3288703017) (lf 9298122900026426048596) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 1157559260491448428) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 945847186716147732) (lf 136905775308983) (lf 136905775308983)) (node (lf 7600842268271616311320) (lf 801734197126774826) (lf 7600842268271616311320) (lf 7600842268271616311320)))) (node (node (node (lf 46181367611413) (lf 8043744272225569259548) (lf 1098987168515080262) (lf 46181367611413)) (node (lf 12416639157) (lf 1157562552718147598) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 14093533192) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 9002776802378071228438) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 7379517376979811090472) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 108860308766756) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 606220) (lf 17114587351) (lf 17114587351)) (node (lf 3391869) (lf 129752707727386) (lf 3391869) (lf 3391869))) (node (node (lf 129205167038635) (lf 8043744286519220420662) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 945864784204152902) (lf 14027399367) (lf 14027399367)) (node (lf 69276749652014) (lf 801718803963985934) (lf 69276749652014) (lf 69276749652014)) (node (lf 9297978747454954586128) (lf 129749754937380) (lf 9297978747454954586128) (lf 9297978747454954586128))) (node (node (lf 31889461510195) (lf 93469293944874) (lf 31889461510195) (lf 31889461510195)) (node (lf 133055269994707) (lf 137447140851720) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905775554777) (lf 891810587452260372) (lf 136905775554777) (lf 136905775554777)) (node (lf 8043744270026546003992) (lf 11409113130) (lf 8043744270026546003992) (lf 8043744270026546003992)))) (node (node (node (lf 117659959230615) (lf 6420241643651337650206) (lf 1099008059235991626) (lf 117659959230615)) (node (lf 32439015923739) (lf 10805428244) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072629275) (lf 137447141654536) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359007) (lf 82470754664470) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104918) (lf 7600977387255553949740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 1157518573862993958) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 129749754937356) (lf 1810641) (lf 1810641)) (node (lf 6715299469142098378768) (lf 11140382756) (lf 6715299469142098378768) (lf 6715299469142098378768))) (node (node (lf 130304812884139) (lf 9371873833230728282170) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906611405) (lf 10805428298) (lf 15906611405) (lf 15906611405)) (node (lf 16846315731) (lf 134149948997646) (lf 16846315731) (lf 16846315731)) (node (lf 7379400274593406222360) (lf 97867675353126) (lf 7379400274593406222360) (lf 7379400274593406222360))) (node (node (lf 29140480991253) (lf 1318920) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482325) (lf 1107970178647539720) (lf 16443482325) (lf 16443482325)) (node (lf 139105067032763) (lf 7382581268) (lf 139105067032763) (lf 139105067032763)) (node (lf 7822131141761518780444) (lf 1062942977930657834) (lf 7822131141761518780444) (lf 7822131141761518780444)))))))
set_option maxRecDepth 524288 in
private def p30214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23be04d87e88cdf195c32e81090cb62754285832b065219bc8bb87e908a2097404880530ee200048b388eea2ef141c1958325013545d632d86570a4608ec2be85cc8cf3042c33c4b338cb6196459946718daa19c28b9c695061945c6085809300921ab633886d50cd1199633286aca2df066458c468d8dda1a3289ac1090142132c89a80ce8ce71b0c339516d96ca2dec1c48ba8a2d70b2c06842c58b1a0b128b4c65d0cb619642cd85150a99459e194832502a119ae32e86590a99198e331866a8cff1bb433f4679812619e406850f18442113229ec65b0cae0c9418b8247049215c429084310b9514ee32e86590cae14f429d89d6970b11e41e94b7780a61dc25abc4f10bba1b4c35e453b8a76244a29ec65d0cae14f24d1cb5721e22c7229ec5370a7a24424d0c1b502d5240e5c2847917ad20fe4b88329063e062c4b886570cb2268c32e89a1107e240a4bac2ab13a125ce10f844c8cf319e4370866e8d93198c36449718cb219742a98329063e453c0c0494182a204d2350c6cb0d4123e619483250291113632b865d12e2113432c897517aa23e441fc539174911364a086570cb625cc32e86590a96113441f4af588fe2dda4aec1c50762159a162c2c50c3d20fe57a86570a020cac18f895d107e14c432b865b12e619644ba864d0a0e0cac1928b5304ba026c3ea495d8cae196c4b9865912ea141c28085870b1610044ae4b53859612b42ee861f0da2254e37086de889b1124226895d065e254a57ac6590cb62bd4599c57521b92bd632b865b12e619644ba896d8b122eb233ac6670ce920fe06b883e9283196c28a86590a5225042cd86570a0213e41fd848f12da2a065dc8b7b08f22e524a0c6570cb625cc32c8975064a0c7c10a89410b1a2bd454081ff03e62d4a578cb33144a05c45785165854a07ba8b1c31f062e274415851558afe45528b0c581055207da8afcb7307122f428aec2a90165456e07680b4a2b300d48abc50b06560ca402951558cb2195c303848d13a1454e10e8128a2a311e41e8514f8cba1964295854a9047073c0a8481b90360afc15d88229037206c164884ca29b0c5c27c8100a29311548a4513189e244c41f8514b89e218e437586b8a2930ed41a28362a28f0724095814ea27b44f42485145804a008c3c851438ae6145a534c4f909f60cb22b7c65d0add29965348a65065945063cc80210f7d1a4e349830ca27f01b43e4513b876a44ec287513d87ba0f7c2bf8494a2770d841cd45cf8b9e144c2e951398502079289bc6670d891b4e33086d2a26b13c433c86e10d7544ce08884bf01a944c635d912f8dc21aa2360c6650d8213c2896c4f507351bae37686eaa2573d4c23d8f468d171b84345512988c21792893c5290aa1449614e8233224716040fb51218a52153a88fc1cf15f70b540c04af995f22bec196511d82260264283832ca23715e428b51198a5a145a88bc2d5041d445629491138a4a145a888c2d5039e0cb204ac1130129443e2948516a21b043c089878c95fb2bf457f832ca2173db428c8f6294df29b4537832c8133044c04c40fb821e0be407d51098a5a4422347c6ed0d1d4426153816a8c7b193c31e5107861a1b243658696a20b15f428b46b18dda1ac24dec57d0ba126e632e86590cae26f42ab89b897ab0ca418f818a809f142c1958329009d2bce2bd8af29677064c0ad4ae388520202566c47b06d92b262048b94955f10241a149d18cb2195c59d8ae30c1a181c2b985790afe16044e88b94950b087c0f249d1959227445a9821f17a927464e8821f159a2e2423d83d107d62a124e8c65b0cae2d5c55783d30b5616b44e84ac984ea0c5c09083250492441456483d303ca2abe5a3847b155d441632d865916ae2f545668b8908f625a487c896a95932b2432d910512d211ec5bd51058cae169c5bd847b12d92b8e28084f915c61242881c5810a2d440613a90cca1ff02fc05549578ab6155c4ab50fd8a26196c32c83d107ca166c5d650fb88120f4a87cc58d03c543de0ca8156977f06740944af38cb6195c19283170b961734215824695c72cec2bf86590cae182457982a708ce2efc57150f5817e018a878c21d153d2efe87a90f095c72efc57190f50a3a2e125dfc65d0cb20dac1b7854b15e243d428e8bbea1eb196c32c8325063e08342ce4ac9954a147456450d78402078a579c27508ce197432c90d7166e43d42a58bbd15e6056287acb8106de0daa86bc275219a2cba5e4c5ad127d2db62d589ba9677196432b85150a5214b486b860b174a140427c84910a2a2db45e485191675438e1c4836c9793196c32c90dc96db438c28084f90922145432d865916da146486e8bc8a1e7196c32b84270b9543a613f81e496db140427c84910a2a144432d86590cae065487485cd21e643d486e8b6ca1eb0e240948563068616b45da50f38a0213e4248865b08ce196487783d50b3643c628c8baca1df0d4c876c38306d943ae283832b064a10a404d807ea1d30654873c217025143962148352a1c7140427c84910a2a2df432d86590a322e1486ec3fb0b35435e296852921b92db686b8b6ca1bb09d486d90dca1c305ec1ba90df817e007286ecb33219a2ef286dc51b15d52bce0b98af2a1b32b145c0847b1731435e28c8b66a1ab26dc2ab89b0a1a710a41f150d1970a14645be50cf87120d0a866c19502b5) (ReplayFast.packedGroup 6 0x2a6452d4a418656142c1948a40a2f319748bc49398cba195c49c892aa2f304a44ab844ca2ef0634094516b82e205628b4c66f086a173a5b0c9550b5226aa4e5c65d0cb6272c2d4896095232d842068a90953310242078a98960708e40404a9f88160d0a547c33306992a2e4e88b1293472a3c54589a304422c0a52dcb9f08162a7a520c0ed00a600ca51dc317064a092452a8a3b14b629044b9c63712e52be657c8bb4a2af03b4040511d81da02ea883c40b07a543ce2078342a1e3014c01b50db8a2607da50ac5110cba1964194831f142a2892547c9a3043e088c5474bd596261dc40944bc9813601e254acb8916ba195c28384f915e22a5421d840f12752f1e32c8657126624c42f5836c96ef18dc2b14b4b81da140418f8b3f92e202ca2d5c65b0cae16aa57ccba9153a2d3c31b90f0927326bc2ab89a88b5724e42d585a90b4e246a2d5c6570cb624e422685ab12752bc6076803a958b09d40ad4ac1866a0f82555c325062e09243b8844c954b0cbc2a54a7d843e2d2a4e3c9c70bda272253dc51306561404192831f062e07dc12780ed01ae02ca517c4030685254632c844d129e17ac4a845ef8be217bc3a44a298a260c9418b81f7017603b41274a25a1b62e924bfc97b136e17b44da497d8c6e2ed24bdc6590cae25ec4bf85eb12f928560c0854c941f195c3a4893d0bde249a449c65b0cae1d242c4893e8eaf15543ab8023112527860ba8158933f28a41ba8bbc933b156c2ac82c48e9b2b1423f8bd08e631d343b180270e611d564ce8739004e1d524cec023004a2242480c99f133a14e448049d781b600ba4eac10900ae096c04945918b22145a4e9c2db12e1270e26c864a927324745e4893893370b7c3184999877612c428749958b3212e431744bf897e25c608880d6929b15f41f1494b85961872489c45509ba0ed428744ab8a4a06d2068c10d002212ac06848fd82120b1c00780d091e308041028dde91af15e430448bb97520654589486d834e05aa427c521109d209628e8aea8e931d245d68aeb0cb2195c192831f1049213e2bd90f2904b29ec10a820512991fae366866d8d8619b2022c1c5076201123f4ca9d08162e523a4c6570cb21d244cd86590cae0cac2838329064a026c50187eb000e054447847498a16141c22483628a7712b48b587e90c3d112622486570a1614041958329063e035c29d883f0d52014c3a446df885201ea354c65d0cb21b7c41f453b8cb61964192831f0d5214ea224c329063e11240c047e98dce19ee361867a8a8315c428b444988920c7c280832b01ae196c32c8329064a252c0c585410fd2149428b85770a751fa61948325062e1fa42bb82a50a2e02cc0fb816b0a42093c07681b48fd3196c32c8325063e14ee10683350b45112632d8659063e0c5c22487e905660ac42bb859b11fa25c45d2853b066a20fa3f4c50b0a0227442b987e9104a145c2948380904b149458947e9929620fc280831f0656035432e86590cae154c29d8999144a1fa48ab87248d5315dc32d8659066a166a224c501063e0cac06a8657089221b441289950a2614540b586a911ae2af4405c8bb10d6213c052880a91af0cac8a6803106620d3a45dc8d7117602844c746a98a020c7c19580d5058a197432c8657107e152c4e189990a6e244c35449c3858a196432b886f10d6213c2f78537178d2656224886d104a140418f832b01aa195c28589950a560e0441f89c30a762b044cc8bc716fa11fc43549c3889226542958bd4932b112432d865902d223f42cd491393a6028c4ca48fd866a252a436c6590cae15cc29686088893140427c8449092a140418f832b01aa196432b850b065215cc30485290702061c029886c904b140427c8b330925112618f82c50cb2195c19489c30302244c4128995089223f2412c31f06520604280832b01aa0b1432c8657104a274c48784498a721124578833522d1209618f83290302196432b8325062e028c43788250bde2cfc517817115f1244e18f83290302196432b8a1515562b4455281711226243c2f788fc9387196432b85730c151a1e2ba90d28ccf199c343486d8cba196441f85530a7621b24cccac1144a02fc53e49718cba1964295854c8acf441c2b348d78146027c46b494b86520c7c4b8818a91df0a140ac486d8cae0ca418f8a25030e1d263f48725002a1d223f4c011002620923b8cb13176a087c5a742c58cba195c280832b063e0b1406b886c8c9b0c7c280832b01ad0b1632b865d0a160cac1948325063e0c5c162806500a644743b887e90c9a20fc00889e1010a283a36fc5530a762892354cab506ea2852337c325062e091c291824a8cc3079c158465f8cc21aac1f8464d8cba195c19883351332270c47786a888930c7c19481810cba196441f85530a762bc2162c6590cae19744eb82cb095a196c4ea864d064a0c7c337865f0dbe112429882c50c3e252c488c587042911268bc866f0cbe197432b8911089245dc4e1832f1331244632b865d063e0ca40c589110a160cac0078b76a2f3197432b8329063e20fc4b8818b122214ec00a8a2493cf14ec41f46a98cae197428583290656014c3b88507064a026c4f380030fd1112632b865d0d5219644eb84ad0cb627542c5844907e223be32e86570a0e0cac192805711dd45de32b865d0a160ca419580530ee2141c19289e10006)) (q (ReplayFast.packedGroup 6 0x20945d645d3809e196c32b850709f20c9418b8247086a174a4c2c40914f925d64d1812892b3013c32d865721ce173249dc6590cae16044c249338cb6195c4998b6d089924ce2d385ad12b1224e10b873784ea07da326c9710169013e0278aeb0a3a2ccc5d645a9842a07ca028c33307bd013e326804f0a4a16a451480510806007c18b8329036a14845898bb521ce16aa2d4c5110c9a007c0278525062e0ca40da816b00a2100c29085130cb619641928ba9162606745da85ab0492079c4d0859d17722eb431b889280a31934027852500a228a449d834b17521cdc2908bb517521494589864d003e0c5c19481b50a26144432d86590cae0c94499892f0c6e16a45dc8975122d24ee326801f0a4a0c5c19481b50a42144c28886590cae0c9449d8b1317522ed431b85ab177225d6545824880a301443268ba90e6f0e445bd40518a22193400f804f0a4a0c5c19481b502d6148432b805117522c4c5da819d126618dc4ba8bb880a3193400f8525062e0ca40da85210cae0c941a58b1317522ed40ce85ab1276092431b89a11771013e50185230ea6193450184f9003e141c291843306520c5c02781b309f2142c326801f0742216449c8ba8809f141c27c8a030a4610cc326801f0a26144432c865706562a4430482ab229a1d4c28884f90a16193400f83a10a46197432c8abd0c9a007c028804f0e6e230c01087669523280c291875314062a4428384f90a4610cc285864d003e0e8442c86590cae25e44d78a9913592bd65b089ae9523280c291875315212b2647c8bcc9523141c27c8a030a4610cc285864d003e0e84288865d0cb22a4455ec12f02ba153442c89ab8cb6195c4d789ab12aa24142d48bc09523141c27c8a030a4610cc285864d003e0e8442c8a3a8e6f009401387369477196432b89af135a24e45cc8a9117a126c627c85010926141c219865d0cb6195c0c68a3b12d2261c4d989b1136e169c2ab8bcc947724e451d8bd09407195c32d8527157a100c2e782171406460a55ec64d16ca2ea455cc3930685280e5898ab90c9925a65b9896917b127365018b1c93530f4c58749058cba19644d489ad0a7224123a9cb6515922ed2028c01f0656142c194892b111e008c028875290b3273442c8b6a957306745d44a8b8c120aa44e84a7b854a07da51dc6590cae140427c89af135a1d342f68493054a25e2514ca290326067459b4a29a2de2bfa50ac1930251280e5838409161d27361c8839316b9268628985110cb2195c4c2c2a70c1125ae111812892d310245d148f996d610245cc485987162e02326ca4f0c9a149450a883f834e21623b8cbcd16d643ec5cc464d942a144c28886590cae20fc32685210a26140427c8325062e23e412489850ee225ac1f1896922ae12524b4c317064a09244b4496b8a420c5c1928249085225a657c8bb88ee3148418b83250492140427c848f0ee225a45e68b1d12d6455c076834b22b125a64b4850109f2123c2908317064a09245dc89378c6e24da4b4c521155524de58c8b5117322e0410f89368ee30c7c18b82b10a0213e42478bb90a420c5c1928249130e1dc44b448f991f2140427c8a150c9a12542888329062e0a944d08521054a29ea47cc8f91772193428983e308522ea42908325062e093c4e2cbb50c6e11345898223153923e65dc8a150c9a14844e288f9176927162888329062e0a940b58a29036923e65d489870c6e195c47c88ed16262bac09f8a02930f261c57a8ab8930f11f423c8ab4930b28ec52f495192a217bc4b4496b862e0c9412489a31772113432e8637173e2e2423c89670aae04a24b4c659089a25442f6896a926f113432d847912d2169c1e949098cba196416289cd0bda2622326ca150c9a195c28985110cb220fe30482ab1515193650a864d107e0a9486d821722f520fe5b2864d0a0213e424a883f0a4e24244a6483f96ca13e428084930a4e196c32b883f174624dc201840b0b9e08f45514937971a457c1a1483f907e2426201916d068524061c1834290b30cac28584f906520e64878483f8cae196c2e7823d0fd2195c32d85cf042e2ea48b4865d0cae2af45ca847d126e27242ab89c48e9b196432b89ad135e17ac4d3466f8cb2195c33785ef130e17ac4c246a98cae0cac2858501063e03541c0874d120218dc1c4890910b21aa400a883e938f197432b8bcd17122e7c1c48479138d279e4f3915f17192d0e23c836c93cf2f645578ba2933f2dac5b98b7116ce18dc3a48533058917de31b85f692032e245be863713cd1d3628084f9092a197432c8bbd17021d344cf8900948311fc1b649c7a1aa24b2337c6590cae271c4c1464d942a293c293866f168645f407685110cba1964520864d016602d40ae84670a9a2e545d2851921f945f6337865b0cae45f410b85cf08062ee455e8b95230311f41e95169831a460a5a1c65b0cae141c27c91688cdf196c32b91810cde173c215917f16262d3c5a1918584ea0792337c50b09f219bc076839922b14606288865b0cae0c7c18b82b102d606348c085cf042e460e0948b12a30310ac8be917f96262d3c10e8a9ca2fb0c7c18b82b122f72c4c5a1c51122ee05aa54cc5ed1771258e18b8325049219645e88b19179a2d445cc821f081211344b18a918bd60f4a4b9c317064a09245b58b7316e22c1c4b98b4294b7296c5488b7094b7) (ReplayFast.packedGroup 6 0x185e32886168c3b194430e467d8d3a19f2342c6c30d091a9636586a48d671b5435946ab8daa1aaa34fc6d50d3d147e370851e8d471b8435146b58dda1ad228fc6c70a3d13c636284f08d7b1afc27846bb8d7a13c235cc6bb09e11a6635c84f0861b1a6418646978d2e0c32073c10701cd03a608380e8808f043402340eb820e03aa46bc6571385216632c8994907f196c89447e98cb2266a022c10d00891dc632a895c8d2b099c88b4053822a014a026c1150099034e08880d281ab044406a4103821e040a07fc10f01fd15b632e856c8ad719742b5409b8226026a04bc113012d18ce32c86328bcf196c2f3464b8cae192a2f2c65b0bc9178e32d85e28bc3196c2f040fd821e03f2080c10f0201192632b86488c8f195c32346458cae1912321c6570c8518c632c86308c5f1964317462d8cb218b2344c2db226505160a2830d0d2a1b54344469b861a13c489b869a8d23146c83945efa05a146c7904289861a0a2434786908ba71a4418643a3861a1a7434d43a181da00d21cec175194906de1d184f7073906c60d88313036d035e5b285d3009e196c32b80d7074215ec2e584030ee22bcc5d485ef12a20d0a2f7c04f06520c942f74771a2ea2c4a3a9c1a7007518562bd85168743035c2e9804f0cb6196432b850709f20e8429685790c0e17342e58467080610d412289a88743035c027865b0cae141c27c83a10a2a17342e58435048a18521d0c77117520e842018ab9149d0e865d4861509f2142c3b883a101ae196c32b85cf048a2ee43f48a4f07261d4c49b4771809e0ca419286150bdf069c484420f87262aba06bc0d7009e083c5dc832b8a5a0caa107c5ef0ba6035c107883f12a228a23a9c65d0cb224e40ae89050a9a2e922f7c5d301ae083c0278bd10a5a0cac5e6852d127623e42f78a5510b20d0a2f7c50b09f20e6446b90d90ee1083e28584f90732013c2838325062e2c6458e8b0b163e0e24296893b0492083c219832b8afe145a107c9330cb6195c57a40d789f2035c28583991752174c589875312a217bc233836d16f5035e19585d31752142c27c8399162617a418f83170562235c4a88a2f1752174c06b850b09f20e64589832b0bd20c7c18b82b111ae25445bd8bb50c6e083c337c46706d9083e32b865b13761d24192831f07c615d41078bad0b1a2512195c5d301ae142c27c8399162617a419585070a020c7c18b85830cde07dc11c843b07c612543a98103167d254642c8389148d24de32c8657135a25e42f689ae9213054409948d7809e0c9418b86a90e9a092a3a9c32b0a160ca40d390f08cdf160c027832b0a0e140427c8325062e0a9424a83e3087608e435481011791035e46b80d70a0e13e421985e90ba6142c2808399091e24243a9866e8e9b069c578466f8a1613e41cc85e9063e0c5c3a6866f10b226741c482b1148e2e240d386371529242628084f90bd2123c2838433139a2c2c1c4874c91af2b245cc8b851701035e5d480d70c291aa60d3813681af141c27c84330bd2013c195850b0a020e6424786a914b608e409b8081034e035c8a646a98a0213e42f4848f0cae1d343378389054a2e244c386371391185658985d382421aa4027861515e6174c32d86570a1613e41cc890911ae145429685cd0b962f4410b8077025206340ce803b14bd235e48486a9126e2ee432c865711ad24de484861522c60aac5dc490996ca17a428584f907320484354804f0c2a2bcc2e9865b0cae0c7c18b8ba912120ac449b81610a2a2bc42e5840312a206744ac4951948e2e1452549378c2a1aa4027812115e6174c5d4890904ea140427c85e9091e142c1cc865b0cb22d3c5bd8b9522da11e44da89b30a2e43e42b88bac9213140427c85e9091e142c1cc85ef10b20e245a38a47223a140427c85e9091e195c4c38ab512120a0c2aa898e8bdf25ec2f789368c2b1aa4027857d0a2e14b45dc804f0d5215f428b852b17522d9427c850b0732141c32d8657009e15f42e585cd047a10d4599895112b226e45d28615175925461c490d0926f196432b897e8d531aa42958a248d531aa48aa8bb90d52013c28b858317522ed4090863715551aa6090850b0a0e140427c843312e614b4295848f0732267c35480d712c625d449b895112d22e348af893892a3048418b8325049219bc4e3898512a124de0908317064a092428584f9073214ac29685070866057c49b8969171a457c4d540d78656140418f82a501ae02e2354c9730a5a14ac4cf850109f225cc296848f0a0e10cc4f389b112e614b44f3850b09f20e64280848f0a5605840af86a9138d25d60908317064a092428384f908660ca44ba497392e62714090816b031a2f524e2c9c514762d924e2c93b12e604841948325062e05ac0da8b4b049e2ee427c812112e605ac18b8329036a141c2199157138a2ea251dc973127613e428084930a0e10cc4f389b18ea619ba4b9c50709f210cc0908329064a0c5c4d8824922c625cc4bac18d036a455c4ba4973a2c60aac090850709f210cc4b98963062e0c94124850b073224dc5ac8bd9043e45e249bc50109f2123c0908963062e0c9412489c7126e16ac226899d130a28ea4d8cb650cba19644d8854d144926c649d82a5009e145c0f6815d136128a63a98342936313e428084930a0e10cc285839913ce271c2d5916d1361280e01f802c9343))) (q (q (ReplayFast.packedGroup 6 0x59a45dc04f02ce04cc09b817d04c20cb2450c50711a92216050884c9103249449385eb1245213e26982f32295209626982f30d351fae02883508ef7200403387848e931fd4034877a8cd715e488c465d90a622fc04f89768cb7123405a46598fde221405188808caf0f5424845c180460da22d5c52d055605a22c5c28502b5013e0278a248b1321d447180690f51161610e81e08a7b14b42c24507931a027c4344501847201e227cc47b07a113c636986ba889b03640c6803a863f199c27840d7843e04a2027cb7b13422ccc5ca804f165e035c2948ba9177211e418f40d7809e2cbc06b818d0cd605b40ab404f93422ccc5ca8b7b009e14ac8a7914306de2ee4224c47906d50f5e2c181f683d7067409240d783d6013c06b83258a56145a18fc65d0cb20db41b5899d02ae05b4497431792a61ae2162c7710fd6011206bc0d703d6013c28b8529063e0c5c19282af0cb6195c5bd8b2f17720b145da884f0b962e54194c40317090b1606b8b4f17720a045d4865b0cae169431b899307ae0b12192c0d703d6013c28b85290cb6195c28084f906520c9418f8317089204dc2e68ba916f62cbc5da8bb9162622ec31b844d04462a74875848f172a11e449e4449842e112411d85068a1706540944507965e2c4c45d812888932ea40f5804f0a2e14a44128b7b0cb6196428084f9176a2eb45dc859d166618dc0f3848f172a283c23c899d06d90f5e2c48bb5177218dc3a442c5975a2ee431b844883d7209406b8bad0aee24c429e85710aea15cc0f58ba90892140427c848f0a62197432c85070aae2e64285896f12ce0f5c2f5843717b22a8c20682c48a17155c32e8329064a16ac31b8b1d1712048c23c814911d50f5e2ab82f10cba196428584f912de255c4b3839f0992127c2f5801f0c2e2e3436e847b0cfe2b4407480ed114107ae0278b7d01ae0f5c2c581eb109e195c28084f9091e2a0449e41eb8b160f5c55586570a0213e42bb8583091e24f40f58903173507ae32d8657127e1d242c68915177207ac50743d787ae162e32c865d0a2a15345898329063e27440c08585855605aa1ebcbb917520f5c2be897c87af035c02783d70a7a16141a886590cba1454198854a87af035c1eb85c10862162c5dc45c181ae196432e85150a96013c19883508b572c7c5ec821f16b1162e4be8ba887af2ea41eb857122fe196c32c891d123e2ee45d68b65169d0f5e32e865b0cb2141c27c89a3123a247c4ad86370b5610dc1eb8b330b1617024adc9a302522c723e7c7cf00d222822e0c95b0aae24622c2c5c112da10a42c24b99973e18dc5d14b81854a05aa5b2c5ed21f125b628384f9064a0c5c1258583086d24c60278b7c8b17162c5eb40d781ae2dea497c36f0aa5035e5d4850b09f20e64027865b0cb22d941c480d7126224bc5e38bb90a52450c4b640d781ae013c59788bb16fb459c0994b738a52450a5b8c2650bc92db6257849496d700c45b04b67836206cc0e4813496c30c0c0804b5d8afe12341f04b53a20207d25a8c03b169700d45a3c1cb00a525ce0c68972967f09d40fa4b37832a14d61c48534953b2a7454d832c963310344c24b0f87222c2e0cc8534960f01e422c809a95ff186c57cc9530d252bd623383e095e712344b14aeb84420792564c0ff0075288e16a81c7065928865118a2106592af60ba8156956b087c0f04a4f881e293a54cc6d30bb92a56079824e9523036403a4a8b881a29f6111807494bf10241a04a5b876e0d3a52ac40d149f088c4c24a4b87ca0f42514c40d1451291e10b81e494770fec1f04a298442261229ac3690a6a15824f3c38921e527560c6815a939b15fc1f083df082a26ea4e5c60f0c120c0446b49a98c22181c1698632873b09942f142518a3609442bf839d07c2119c4d4439d8a320fec7ac42518a360e747a4424d84a20c4412649c784fe2a124e2c0a5005d270e28c8f4e8d7b119c20189628d431a8435e49bb8906121c287499f8c1e18cc187864a92f30fec1ef49638afe0f8a1cec51b12f20e744cf8f2f12bb0e241b4439d9376267c1ce89790a3623e47598525079216941b4838307220d4c1a78d3f06be0d844b1895c93770e74292840306a60e0c1b4899f8a36267a4d9c5191a85257621b84e112ba00ea1cec9b30a360e744bc460d86be0d3a305c60d0a2a182a1cec195073a055a4dcc3b9073126d60cc81569367146c77f49b187020cda342c685061926be1c180d9007526b6233911c935708040f049a986d6267e1ba8ca49337064c0ab4995927618ea4c7c1390269261e1c58368930b0214039497f84c2092a151c29705460cb216fc4c105be25c24bdc2ff020525e628d8f5692eb10242068e3492e7085c09b496988060e0c1a9496381da2bc44aec0350346014a4acc3eb079d25462c0894b847207da4a2c23922c124ee36086ee9273160415481f4926f1d5c77f49338a323ea2484c37506d1241623390ec91f311ec1e947578a363e92376c38b06851b8636486bc8dab156c3ab453b821214ea365c65116a51b1e25091348d8b45148a046c388962752162c9cb05891afe328894a8d3b099c88845dd8ca617722edc6530bb5033e08480ce819b042406646398c9e18e231dc64f0c75176632985d88c33194430c4049821a0122049c10b0125023e085808e8123042c048461b8ca2186a30fc6510c3d) (ReplayFast.packedGroup 6 0x277435d8151102d1aee00081c32266024a359c503063a044411288690c66043c40182e50a66143419388670ade219435982bb03162082359c111022a1c8c0e2845104ba194c2c3868d820a176e1d186db0bb90896087811110060b9429982bf044a219c309825d08a21a3430586510222045439184fb020a143419383150ade21940e283a30db6176c2d2864a8d1b011c5db45c78afa07dc2e3894c844b184c02382250b67182c5db422589f60c5432582bf0ca2184c087811110060b9408a87230a66011c082850d064e044c2d285b30b7216dc41d807d00ce094c550860f0ade14b44328a8d038a09fc2e9868d0449011e27d83150bd2192402344118d761acc208484b821e044445b80a110951e56087811111091df6087811102261df405087949277011405f808e9103219c04f88d28f3f027c25688d48a67043c08881130f3e027c3c342278ca6097422884f10bb5011e281831d0bd218c408a810f02221434193880b0bda17ac3b08047044e071434b42278222211c281831d0bd218c44c684ad0596043c45984d305e6193c082850d064e089c1d186f10c7a169429986978ade2622299c10502261f5c08a87610a120c8c1d8869b08a217944c54227821e22cc26982f302261f5c08a87610c9e1424191810504a6097412b894f1316250c0a28989076217948bc85a50b7e260431e8983088224ea0a2c50d064e15ba023c503063a17a4318810f0222202c2f685eb108e263416588b309a60bcc08a87610c9e1434193856f1312155c0e283b11102051408987d7022a1d8408788b3020a0c9c18a81af0366007c8c9894f02562394000825b008e198c34b41458a060c742f486310bda17ac28683270ade262408a8761038a155c31b810f11660444423898d0596134c17981130fae193c08283150a6606d4090814511ca04ac4a7806704a6174c3468226828b0714000825b028914ce08a87610a1a0c9c2b78989038a044442382cb02261f5c08788b3020a007c0d391930a6604a458a519380ce094c34280ea8bdb043c08885f10bda22822f5c10f022217ac442c88511712afe5598a1306ea2afa8c8c57d03ed463e12f824e92b310244ac518d860a06d4291864aa317071c0c55189851e07d28c3c109021a005a8c1c45f013545fe0d38132a2fb06642b0517b80ee138407f517984d6165c2f3517583a2014a8b9c3fd07fe0ada8b7c351076a0d4a8b6c2d5041945a616e81c70301459e29485730c42183a8b1c4b107010ede1db856ca2bf018c05181e2a2b3139c32351558352068415a514f8b3609ac2d0514d83ea097c0fb514b84ea05a211bc29d046e07da8a3c5730a5a18843078609060a235a4c7c217131e047a4b0c27503c52336087811312c2233403387e0919f043c0898965119e019c3f35145881a0f4a8a0c40300f544ee08781130f3201ac4615137822a043c01a513583fe078a36fc10f02261b7a33bc115021e00ca066c0cd01ce19fc33b51338ce245ca074c4d305e603a2894c2cb0c35446e0f38078a22f04d4888c50909f6148c292843aa20315dc0f948df870600d23adc1150226237c3e380010eb543f63008648a1f3098c09a50f184ce097c09a4657895e135432b50eb856a0a3c12550db81da447486cc0b321ab12d44b846ad9612088c549418983e60b340fb4185830a0c6c0c4443d84ba114404886ad008d10e621e84f50871434601082ef01d53d3e1d684a30d752f66130914697af09742ec4bd58b062f5c0fb80fb81f60be4080842517a92f5e2c182ff163a04045eac4db07c52f4628a8511026e04d40f981f705ee0724133820b05692f3622d845306a12f2627984ff073d2f1e18084df0b8e192a42cc2d910b1296e5bd8a5b0ad92f060e689a316f626825dec52322352ee622b85e0976b08fc09b4bad88160f3a5d4c30709ce04025d2c4b30c612e8e31885a0973f136430186469737182c30885730c652e660e6856e91d713544754b9589c22d825c6c3170c352e2625d897096fb114c21d4b7b878215b25b2c26d00f12d662928136969f02140064b3382d60b3c0b34b2f87be2db41f148eb88aa23aa14ac17f052a05a2568c52502d604cc0b382f504c22b4258fc16b15a2059a58ec2ff00ee13840814b1385fe13940db839f020614941da807706a12bfe1c8836c95a3073c16782b4955704cc098851105ea05aa535caa7017e29aa280c10f02261402551c10f02220a940594a81822a043c512c1a70065237629088dc855f0abc0594a23822a043c08987db0e12008c3ce4a0f8b060f7a4e8c54d0a9e0b644e6c4bd0c5d26ee4d183b70ada0e640db81d909ca00ca4d1c3b7039a15b24d0c525069d267628885510a9a0ef42b649998c0607da4c9c341001a049c2018083042e01fa4bec58103e925be17c84db016203fa4b6c58103e5259e10e812692b7014c0e5816692af115c2f2493f88a60f5421b44ef89d613b427785ed05ce2bfa498c42b0af60f7a497c26f0bcd249e0e8818a924b0b742a48630923f1194138809a923b0764029491588ca026246ec43106a5203623285e68f4f1e9c46e80571019013e0278a229227013c4e64903809e26ea151c04f054523ae02789988d3b013c489450f809e1a72196c04f22750ade027850e856b013c1964213856a0c3c15b421184260c64108456b8ada15ac0e688bf82fa)) (q (ReplayFast.packedGroup 6 0x44406180c5014a045408780a30e26051440281c50caa044c3ba8047020a143419383150fe60ae412b80d110162e6c173852d061a0e8c33686f10c76155c3f881b3003e01141c081870ff6004c32c40d18a060c7431885730bf2145a063c0c3018a0294088810f014613ec18a84c5099211d423984c71002202c06f87fc818b0454087850d064e031439780dd028a030c3be80c710961144082810f022203143fb84a101a2038440584c90d821b3436c825d022a1cbc45a85dd0a321dc2070c0c30efa031c425810f022203143fb84a109f6041418a80e10c96169411340e18186043c06284c508ea11cc26388b1115a13ec18a80df8c9613ec2868399084e2dd2063c0d1021e0314061811101be038406384c5099222c4184880a81a3043c062850d064e195406840e1821e0314061877d0896113c45783331151037e08781150e5e143419380dd87620342063c0c3021e044406287f70942041436086b90dce44bc06340d18ade22d2063c0c3021e044406287f709421df402385090646031c2c385e6818f043c08887f7063a140c89488b90c66164c457805707e10316061877d022a043c0828111063a140c05084cb0e360314405864f028a21241d880c70c66161c068884b0b26165442188330936112c02c86b914ea44bc23d83ee81a3044406180a1028a2124265810f018a202c32781150e360ec4281831d018e18cc2c3877d04ba11440828b790bba11b427840c7818a011c2d940c58222030c050850d064e03142b78848818b030c0508111018a20a408a871b09961df427d831d0a060c54325864901a216942bc884b08a2037424f884d0c6617e42c380c717ae170c2e286cf108a20dc33f806d21a1031606280c3099602843be84fb02220c742818327062a192c32485a50af20344425845101ba127c42686330bf2161c0638bd70b8646342e286cf108a007c41b867f00da03aa06ec0c30efa114412e81150222028438d83b1038a195406284cb020a0c7428183270d361b0436c85d90b0e18cc307881b0a5a060a068c315022202843be8323021e0c74193811305c60c2441b807d00ce2a72063c111063a140c24f849b109a210c2c88632818b045408880c301421c6c3be810f06160bcc07080dd05de0bac4058829106e0514171884910960ec421e80010256203a061c0d10a1a0c9c34b811301a21f5c112898b08a209741438111108e04543b0810f11660c8c0828327038a0ec4061808f018203148b8800102a22392061c1130fae04543b0810f1166038406e82ef05d610f4491894f00022f64472408f81be0ec40e2869b061a030c063866d0ce6011406d808e81bf071407280e301be0c3433686731275089614380d102261f5c08881150ec2043c45980470a1213ac112825b04a6095c472894f12860514171898910160ec4269892f02261f5c0888847021e22cc08285870b2e16544c08507094e112c5c6428781a2143419386550d2d089606884ed09d6089408987d70222211c08a8761021e22cc02385090646041418686930ce6254c27488e500021b0c4c082870bcd13a606884ed09d6089408a8761008e051427483b1131113b608788b302220bcc175880b05c6253a275c11101a2211c08788b3063a140c16182cb12861acc28344e982261f5c0888847021e22cc2848105061a1a4c3398953125e0a1c4c084a70896015c34d80df011d0a1e2c385930a0e12b430d4225822a1d840e28145131103460238115021e04140888533044a027c15e873901a213a427684eb0896111422888c91196234c0e18309101616dc2dc8287074516e6284810f04b6095c43c88970b2e24ba2dbc5090646043c37886e90c7216942f185870b261a52184c509064616dc2f241c3821e044417082e7113e0b8c40540d1821e089404f81150e720af42998323020a044418e80d110f200040e1825b0612202c0a288d10caa0ec42dc82e1113e0b8c469865d22e2012402a8669112e1b4c48885dc8cbb043c088831d064e003c0c586588b73096c0e18001061a1aec3368866861314cc12d8115021e027c39c81c300020af4082850d064e193c17386bb061a02fc336804907621972068c10f044a027c08a87390a66011c0828111063a140c41d80d10612094c12e8257113e234c44b814511a20ec4171880b0b7216942df88cb099e18e437786c10f3e1ace2ca86328b73142419185e485c7142419185b90bc90346112809f021e044406882e305c20b9c448889f101604ae09586db09f60c9c18a86b28db713ec18e8503062a18c431985f90c9617148a146b38c9619240d785790a5a183a068c225013e0454087873901a20a1e0e286b281a3089404f883b021e0af40238509020a0e8c37480d1112e0a1c469892f0b0e16543cf86958c362352143c225013e043c082883b057a051446885d30d1e0e8c37486db063a140c14386330b1b161c2ee4287844a0af404f8047021e044418e83270f3e235435f861b0b1a14e42c388970cb21a540ed818302a60a1a433c0bf009120ee08786550d67051446840d1821e089404f850d064e034432a865d8ade2342068c225021e027c29981150e72015415e810502220c3433d80d10cba14342818380844b14cc1918115021e0414088831d0a060c9c401872305ca089443486330d6616542c9883510ba0ae412b80590896) (ReplayFast.packedGroup 6 0x125a04fc523048a04da049c5770b3d023e259862e80b335a46be83891ad9011e30184d90c91011629083528087011c0228115021e0414088811301ca161c8b3804300b2038c3298093013e22cc3eb8761030e114440584d3011e0b1c16180c901820b2c47d8943131a16642a4898112ee197c7a7408f80b2043c04f88b30222011c02280e522ce061c40582f30086038c08987d704ba114408a87610ca6161c082808f11f607042ed408f80b2027c0828047021e22cc08a87610126044c3eb804301c6194c12e8111008a03948b3818710160bcc228808f1312134c2c385310a8a151c0a28977095a187c1d68316813f024c021805901c601140729167008e14c408a810f020a044428683270a66027c15e825d0e72061c40582e7044a15b414342258ca6070e0e283b10acd024e021805901c6194c02280e522ce161c0238115021e04140888113108e1c8c3c3880308a209740c3880b09a6024c15d82bf0572208443488350a921664429885d15323d3a049c1c3021e044402c8803008e01140729167030e202c269884705ca010c07181130f0e097422881150e46194c2c38531020a08940e081c50126208414381450a8e18644298953075a12a435c42258ca61a320e1c10f0222011c02280e522ce01640c3880b108e200c172804301c6044c3c3825d08a2194c2c3810504f217b42ed8093822204543918847008e01140e081c5104215141434059808a03948b3804709f6043c088831500b2024c2f886491015024e02280e522ce2eda02cc043008a03942c380470a620454088877d1096114412e80590e36024c0e188410bba1b4436b89530d921dc442485430f2a127c30b41c3821e04443fb84cb022a1c6c3be825d08a2194c08283ad093a2d5a049c10f022201643fb84cb022a1c6c023877d0086212c2288653008a14c4082847f08de024c42083ad0d721a8c1bb4093808e11bc087811100b21fdc26581150e361df4021884b08a2194c0728587008a14c408280930da21b644a986c1076221242a185470f2a206c30f4093808e1df4021884b04ba11442c680e480b3011c3be8043109609742288653008a14c408a810f020a0284250872f00b21e54049847f08ee070c4558543116a081e1d886e10ee1070e1d680110d721a8c1bc4093821e0454397804501ca459c2c380470a6204442ee86d70d921dc445a85430a8a22ac32c801314590166023877d0086212c12e8451008a03942c385310d95010e02280e522ce011c08781110386081c3be80590142061c40580430bd6024c17788ae8127043c2cb889500aa2a1a021c10f0222011c0229167040e016405081871016132432781150e5e12843be8587020a164c2ca88af112a112c02b82570085016602382070efa01148b385870a620454087810502221c6c3fb81870996202c32782250b26165442188330936112c12b805900872a1c23e83ef0d5e44bc50686750d72010c0494225821e04443fb82f30996142419187950bd6127c1128616840f01148b38587008e14c42848323021e044405180a5030e202c2f884c905ce081c40482bf0c32089636e86eb0c7216942f24207821e044c08887750b2616543ff87f300b22a1a0e1c509064617940238225044e0a1c32a8533008a03948b38587022a043c082811105c6027c15e8739038607140c3880b04a617b414185930b2a232444b805704ae081a129c10f0222011c0229167013e061c40581c3057a169429985870a62041418481450f3e187c36e86e90dd60e8c31c8253099e227c2df88ca8613043c2c988c905df015c54342e381ca011c1128227050e19540229167022a044439181c5176e043c0888047008a459c0c3880b10060b942998587020a09e42f682830b26165442e883504ae0164103c6930d16081a143c10f0222219404f88d0844b043c0888047008a03948b381871016089c1128988844f1434193856c844b2edc5d38b790aaa29020c3c4fb062a1922071c04701c6262a0a2c047021e044445040e581ca2eaa095c40911f1039628e8ae881c7043c088888081c3043c089807a81bf148c28b40dd8aea28ea068c18d02d5031e08a810f118a1da4010892c818b15ec21383e2818718dc2d84045808a011e0878111016e2aea022c10f0222030c06280a50146044c3ba84fb062a0114023864b0b86171403e88010fea01ac54d4047808a1444023831d0a062e6c5db4045818e044406180c5014a045408780a30e26051440283b1038a19540898775008e0c7428180450c66202424f82bf01a2202c30582e7178614dc3fd80dd0896113c3ff832f0ff10376087811302221dd428481050d321a6c375825304ba18e43fa88070b4a0e72068c11101860314052810f0146140c18e863310120afc24f80c7022a1c4c0a288050762195402381050a1a034435c89530c3a14dc1c087fa81a3044408781130eea111422888010612201a022c0c70222030c06280a5022a043c0518713028a20141d881c50caa044c3ba8047020a161c0228809093e0afc30d86e70d82112c22284510ffe2004403859706121fcc405825709dd01160638111018603140528115021e028c3898145100a0ec40e2865502261dd4082831d0a0618c42b980450b2a166440387ff0a2e446412e8451093617e4360880b05ce0c3413b8b2a808b140c18e8631018e)))) (q (q (q (ReplayFast.packedGroup 6 0x12e44e94d2b8726158a694c135039204da658c52913952f663168ba507f218c246bc64b11ae137c0a64bd788b2117c1ef459388ae164a275c57d09d52f0e0ea8052976f0bf417b8311061e0854106857703ed03f617f807f01f92eae03f80fe973f0a444be4879973e3b3c43c9040973f2e7c826847f1da12e7e23d84791da92e6e288854a971b07440c04b6585ea093a5abc47b01512cae123824b0a4604ca58ac4bb0801253616b897087f30fe44a64b13832a04922f6c3eb21e9159e12f85ed0ace4422568c6210a52459c30484d9095e1242555c27f0ca62a8608e81e2953715dc0fa4a9989da08e42898134951b160c4c2821703e607e40304a819a5a35ac23f8d7894d328ec75d8eb108f23aba51dd12b08fe11f479d49dd836e2c4c2728b6116b125d64ba840b1e6d203e4078fa31d7e11fc7c7480f901e11f423c8ebc901f203c76249d38b060f824cac4b10929256e11485431312256a4c6c57d0476148c2ea498b87ae463c0c342db85b602ca4c4c22b04d201e24c1c439086e11541a74981830e25f4060497f81661a5e17f81f6857300cc34b803684ab0ae412a49798b0607ca4bbc18b0a5605aa4adc51303e5095612a85d292af08e4098494f854a058a323c299054e191a4a6c57507c101860428060883b107404d80789287153c2a582dd097218ba4a0c25f04ca167249fc19303323e7249dc47d1009248e0e38922925f14847ad492d8a423fea1d8c2eb0761081e0868206838719540e1439d8c9e0e721bbc65106ed090629182408bc7148c2f142318a4608c2492c57b09d517b629685ec88ef148423b492381760c0c0da491d805e119c13a891581b202ea488c467017523ee354917f10da22ec17a897e91ab064c8a948d38a4a1b62468c57322291fa654087e8919342ec2a090b0859f0b3c15646078c42181a45dc523034e2a0411888ba915b087420583d3115a2082462c52b10d922ee8bf81a704822c7a45cc621224d22de10f8a14916b14747e448b38c421532458c389155d20de2b98836915f088c50a48ad814a01d2455c1f921e922a62d081f903c12286291866a913f06542b14241848206ac09b45f38c9e19442f9489787122a7a44ac52321791e560f187950be9037e2b880de912308842068806910b11ec702488187122b3243cc47d208d21a6204918090cf18842a54865881a214a0bfc52b02fe0a4c0b4485d89be190a429c2230185213e20183d2909b144c31091670c12267418988d6909705b40ac48498a22059c0d0899c908f0c1c325484584fe2082421c40d04420f4c03a80a515d521060cc858a907715942b047f58c421fd48b348378c42168241ac0db033a2222419c21f177d20a624880428a8314ac2a048258a3a429a410c21d03c91ac610e850a88271ac42094451862a140c18e82b108a1206e23c8afe901f11ec7cb480d89be1922405c21d04423e82403c0db00e9201606d80ac9007193c4ca46f18562010a31ec63d01d6199e33386f08fff14b40b547fb8b0244623fcc223024d1fde29691428feb181c3f9c2fb0c951fa60d383788faf16842cd879f84d6255a3cac61303f216823c9c16d02c51df6290866a8ee3080c79a4769833a00ba3b0c20303c11cbe0c6871b842e2d62377c17302ad1b860cc89d68db70e5c1ca82b6885b10b41cb83528db311ec47c840321dd1b5e05e80628da7196401b46d1a2ee059a367c27f21991b3623981288d970884061441b88360d42364c3eb07a11b0e17c80fe8d7f0e2c1b646bb881623e2359c38b13ad1a8e140815a803b05d400e467381b619ca34bc4e501fd1a561c18a2e8c6b18d42ea4693840a43d2069c0d305a20b6e16d81688d1b3ddc0bd8cb08d17080c2774675872606744eb4673881e01d2336c18d024919a60cc815a8cbf10241e7465d826e0984099465983aa187231ac6350ac5194e13f8158846308c409b463b8106018230fc1a7013d1876099813704c2054230dc245026918668af83d08bf3116404b45ed854e05a22f5c4f309fe0e622f1c23b0d51177618180fe8bb711ec1e645d988160d022e1c2b514d2142421a45b988060af22dbc42906a116ce09f8be08b2f2c74059459384d6179a21ec107087916461088215054e097c1eb458d847a45822b3c2fd009d155646b860881ab141421d40af815e03522a4c13712fe04ca2a3c30f06360c64125894081ab0b4406a45458bfe0b4c3174543845e2d9409a453b9a5634c41c48d288a6f01b403587928a670e245204507860a1922278c39b09ae13740a644ef84fe078a276c23903e513ae11d81f289d3071c0da44cf8402132611081e089830a9c0c3449f88ce053224cc47b06d5125e15281f488ef10c41a8447384ea0342237c40b230111462498042889f0a0c0f144458a5622ea21ec64f10490ec60859192840f195410341c3821a070a1d6c2f521d50e76083884e86f32b445ac4377859614ea185c57512f10c260d28aaa85df45d44ad414d8b060f8a0a5c14d0642052a11bc57b046d0b9e26a893e852b14b414a42e5854a02ea171c4ad0d7d011e17d804685870bfc8bd42bf88ba45e215ec52506a50a1e183915884f314941a8427184e2203212ec3c51239095e138891484a70bec5cf4225897a24920c3c58303e9051625d89d281cb13043f440e388ce100c1f140c9851a4552060c49909e6) (ReplayFast.packedGroup 6 0x236574813f021e044c82381268117085c093400181d60284551810f0226000436f807b0806022c0468a49146a0f4c8c0846714ba0a9c021408d8b820002045c10f022603ac0008079042e01ec20187ef0dbe0284551808b156e2b2c53083d308ce0f3c2d7804307ca0fac2eb81ed03ce167c563408b814203ac089810f000201ec20186df011629dc1e9846708fa010c1538a8681170284075810f0226000403c821700f6100c36f850106460c7419383150116288450b83d3025211f40c691091459022e342810f022603ac03c807b0fde1b7c0508aa309f604540888503007e02fc38986f30e3a022c04683450e3e002c00b8019074a06fc24880430e46191c0f3849d0e4a2944160843c8003038407580a1154628745588a73017e03ac28080e100011a1607089f5021e044c36f807b080603ac0508aa313d627ec1e9846708fa282402145c1821e044c075807900f61b7c0508115226e00cc1a5892103da4682250c3e5141d0386070834081d746145a640cd87222b32050d1850142286c08780eb0a0202840218275022601e410b80cc837704fc09340cd942e286459d8b05141502860758043063a0c548cf82ad0a022c440878113231e03ac0218275014228dc8b58a3c81431b54075806506460454087810502220c74193831502262d240d681470b82277c57e89f115aa04fc01f87410e2a1bdc393873d0e76128416380a1099606ec0cd80cd01ce022c34245c1864e0c8c5a48147062a06b45bc86d5022a170456989ed032600fc415873c8b830454087811102e21d2c4f781930e8621fc40c80110b811d2e08a874b03262c425a4d1850a022d32479c82b1621236646c9128905704fc574474b807e05c43a14731822a043c3a54729822a043c08887290e622d24479800f10552d260108025117903ae5a484fb021e044428180eb09224574247514188ce0dac1b683830e5103ae5bc86df021e044c0758b21234628f48a086eca3470c54191831d169214041938afd021e044c8c7c079042e2c1608a810f09e345dc01940eb969214040758327062a06bc33b40eb8dbe2d2436a85010a1a0c9c18a84f1035a03ac36f846704fa0dac3948a1c93b7085c13a83d684fb119c35f40eb960a2d2436f8a43146a276c03281051462282c23380bf06d60db487f80a906e60dc41c3827504fa03ac4c0867f03f21a6487a844b00b92c165a48b05231e085c5a485011472049c4f1813f146d2c16087850108ce044405982750dbe1afc59d8b04a33709d48b540e1880603825a4d18523362d24233810f0226213c03d519ba30a119c36f8b41168a1afc7628a3ea33307fc87a5185a332461436f810f0226466c03c82172346085c0f2801f04ea010c23391a596d22d6a8d1c1db022a043c5218a2516420abc8748ab0a343058428b519f821e044405a519d9706147457047a7864e0c8c0a3831d041a04440898b0914ea2b844fb9171027e1e9a8cdd18503b60c8c08783150226038403c842b049146668c286df021e044c03c807b042e100c76281e1232646640ff86ed15c146663768a74a32728c40ff8a368f7f0c9c18a81b509f614341cd912713fe464c3df5185a30a2e428cbc4510cd62c328c2c10f022601ec03c8403042e0f4c23391850085465609f8124a32706745d3518f821e044c03c517b842e07828bcc46707a1411e10b807894a30454088803f017e1c62228c4fb08a1248627d810f0222140c4908042902328f44f08a508fdf043c08988108e53045408790470fde45e400a8729004e1d0a8bcc115021e044438b80270e251fbe08781110026008c00887eea08f1d1400890468e8b04540888745002a1c7a8bac579221d45c65a28a7504062e0a8afc36d14e945661c8819916ed2556205840f173924ae4fb808514e91d9e27d850d073604540878327062a06cc8938766918713ec286839b021e449c511895500ce230a3b3c8c30ece0084495513b9466278c4c28a3096d3290c57f8b688fa31f443e685a70fa92d5610e822316a944ce1918327029d204611e8078800314241918115022214341938113029e0d8c4fa871d0efe0004408512b85521234021512983262cd2893d12716b63e8c5b4512787160e4c5bf50ef8d7e43ae1b68fa314a52d4e5298a3d16a628e2868c06b00da1e42826c10f022202ca823c10f022220b401087fc922f13ec18e8503062a411a3a5c9170e96008c4444b0d89f60c74281831516190abe0878111063a0c5432d82ae8d9f28f451c8a3f0d9e28d2823c2b3092a010a490c0b309212366191831d064e0c5446c46d5863a0c9c0c046ad8d5a1efc4ff46ad86460c541278115021e0e4436a8b870d5a2482820c5090a1a0d8a46cc199033a2bf23dfc11502261efc3a7800111b13f2606d8755821e44ec44d40c7822a043c3aa80c69f470e241c88a4294ff28c457f8a7e961b0ab44144a8994722a245538b01161a224458d4a09854e2822508ca1914362844509827f10093e5e4c58f4f8a424412249c0b309253b562ba850909f6166c1ef85bb08753b3e0c98124972f2c3459290cd172d3b1627d8115021e14341cc80349d7f119c13a80429d7b0bec1594ebb88be025a757c4ff06c504b6289812d03e526f629189bc8d2f160c17c86969a5b13640a64633829a274c22984dd087518b6291823b1a5112e631686330906)) (q (ReplayFast.packedGroup 6 0x1794000831d062a14947cb824f0bfe25e486e8214808b1424191831d008a15f4063815f086a1484213814d061608540c386030b9510d602280c702be0c8c18e84350a0208542be830b07f60f8430285fb0ef20f5a280c4fb008a031c0af850d086a0e64296857d022a043c193831512f2249410b81af0b8600e45a988d9025110d6022815f06460c7421a89d3029a0fec20182150a0110d60af8045018e170439f857d0a120c8c18585e70eb6085c2338435063a175c2c884c08baf04540878327062a06bc01c85c3025223648758a448b8704540878327062a06bc01c87771471170602280c702be0c8c18e84030a0208541ea800122863b542e485ff07ad140602280c70afa057c21a82c1022a043c193831512f224942608217035e00e45a988070bae1dda21ac4fb0a1a0e620afc15f156e0b045598ac3086a225c558443582be011406384fb0a06124402182a7155209d40ad818d0c8e2a9c11d8b5882bf031c02280010a1213ec281815f0922010c13a82a7164a2e5c291843482bf031c02284fb022a043c2868503064e0c54248804304ea0a9c28085230a4206bc1cc803902be2914591866916fd140602182a704ea000428484fb0b822c8c5bf90cd161210d611d8501086a27545ac45c188f643b402182a7226e057a280c23b0a120c8c4de898d0c02450c2f3415f8582010c13a847b100a0004191831d064e0c540d98a3d14a6433451c823b16b2170c7d18a430816269a063c045058213ec18e850d062a057c24982750566140488281610cee0e7c06387231492291435d86d91485031e5678ab71566031c51a450182be148455d8b6317220b042059181179e433c5c5415f808a15f427d8323063a0c54280804313a6053415983fb0c92057c2e485a882bf011402189d3029a109c201857d058213ec2869105064a057c0b083990cee170410b8a4d100e449c5608abf0dee284a2e0c57d0b9a0afc0f9450189f6140c24a4451864e0c540d782c1022a043c08880db11b21cac3f8800f10fd0d9e1938315035e00041918247058228d45538aad0c8e0874398404580020c8c18a85c1048e0b0428484fb008a1144586808d0cd6148421a8755147228d45218a49115a28fa0a4c6cf14a5011618e831502920ab402185c109f614342818327035e19dc1cf8367227a011432b4367863a0c54156804308ce109c28083670e7a2aca1b3d0ef16d105262bd85c109f60c8c18e8503064e0c540a48467092a0234296832b036a148432b816b041a41042ff83370b420dbc52687a7224e0d9a32bc00106460c5412382c107f6195c3aa8a39146228fc52b821d0ec1052618a831d00860ac404685c1065614841938323029229343df8b108b8313ec18e8503062a170445086f08f03109c15e45c1922e148c8cb857b0a2e14a42e08729884e1faa2e0c50d063a0c54156804322c61b5423384fb064e0e6476281b30b821ca44088a35147a09fc51f46f1892a1bc23aad12709f614341cf82c102261d54461806d00d21f223bcc5bf0b351dde1608323021e0c74193831516122a9c57e8b170722036c0cc888a8ec7088c52c475b89f60c540fb85cf0c061922381c88f00ce1f0200ac7030e96004400a86f88e97045408881130e061de400986f28e87043c088915c81570054055417b86ea05ec47a4741a19a065413a90e703ed1cfe2bc898d04762662381c11102261e0408a81130f62003c381473d858229d452280bf01b6029c75f86848b97179c2e5473b8a42443a396ca4508fe2972391c2c10e462dd438e8ba08e470b04402893b08f62e2a38ec47f10091c6608a810f02b606341b6838300711c5623c91448dfb009c0ad46f7822a04443b188ff001e214236fc115021e245c50f919f120a00d2342c0db0151191e55481951585175e5548a151469124e02184fb021e04442818492818f13ec28183c908f2123c06345c18002284450545019436284c50c8a27141609fc33444ab82e2055a160c00105810d1e08a811102261bf402b871880a3000c289834900a20c9c18a8525011a06d429e852100020c8c255824700060d241a385c1151213c406385011575170627d8503092114060008501152e11ec5494501822a043c5aa8fc901b61cc4012872c89e300045198a3f146a29644218a48895702341938315221212ac3fd4003800609e4292843d8002142427d866b09e1000e4ff800106460c5421e831d064e14040018a9c887b02341938315036a4422001d13311e600041918315048e000c5a6800106460c5412388f3087a08843be8b1a8b5f148488c4003822a044c001443d822a043c10e843d10ea1cfc01188e08a03023452640038eb61cfc00187a889e30cac21b408d822a043c512808d162107b62908540811b04540878a25011a07b4019443d80020c8c08a810f062a044c0ed821d048e1ea443a873f00d2000c47183450eb50b06191831d064e0c5454e41ed91e619b20dfc221163503ae2c082a703ed028615383d6811b04540878a2513de0284153808d1609028600089e9022a043c51289ef13e60874278408d800227a410b8223043a281c8c889f2800327fc00080eb0a02028455181150222044c04681bf000a001c0f686f2837f000419380eb0a020c8c0a381bf01422a8c04681ed94d6285a0dfc1150222044c38a80030eed0386506803f1461) (ReplayFast.packedGroup 6 0x32e0228aa305820db41c180cb13e62bac4108a070f0227ba065c2c1010a261410b80cb02be28fc5808a23084e2d520afc2c1043a060c51c84271445038653f8a74818f0454191831d064e0c5436a80c714da27940af8a0d01c21d1c0b88a6482bf031c36a8a0d14ea0c9c18a815f0a4a06ca0afca31064e0c540d69140818f1b540638a451646287c089811513ee0b04495803f0df2051e0b88ae081d3045408881130f0e1c2c3db800f143d031e16080c7010a261410b808d0daa0b041b68383019603a4213849315fe1d8c51c40e9822a044408987850e121ed4511800f1415032e0008323064e0af40a89116818f278c1b683911409016e1608115021e016c49590ed0069016e7628045011a41348cf801f013a14241918115021e0414088831d0a06044c01a8033008e016c18587850f3a1c243f3862f0bce268c32782f301d21f943f187e10cfe0b2c10a81c50f8609642e9405b808a045408780350706467c8268047003e000421382e707b20d141a580c70daa457c02d80cb0dbd016e1e48045013a0c8c08a810f02220c7408987070e221c0437a86f3094e111c02d834701d208543408587225e0fb2065c045013a043c0828113028e032c007878f0f761ecc3d7864f09a603a422383af063d051e022809d021e0414088850d0a06044c3c587750f061dfc3a5864f09a603a422383af070219fc34c8517094a14fc3c440c7808a04540878035233e0d2c1ec803323424132046c4fb0a06123c02ad19f008b0b04000850909f60c742818315008a031c21d808d092a010c158814d00aa2dbc43c914516bd015616084fb0a06023424a80450a120004063843b062a0c7402182b1029a255402a8acf15662e1455b405589f6140c0468495008a142400080c708760c5418e804305620534160895504ea1c8c0a3805482931dec41c4147818e13ec281808d092a0114284800108760c5418e80430562053413a87231d8a1cb202ac315063a023427d8503092a010c1588917008a142400080c708760b041918115021e044408987df1196217c033895f049e079c512894700aa28c2046c0c7008a0b040468acb15622acc207834307122b0a046c0c7011a0524022814707f60f940af8ec5037d057e515815f17a506fe0df83671462282c3498a3686cf0b0420786ed233906fe160840f17061bb452b415f95061a4c57b4149818e2d8a046c14707ca031c02282c1011a2dbc5af8ab116b610342ed408d808a0b044aa84fb0a061244021827502920f3c08a810f06860e0c3768a49011a00e44ea8b2482930f3c5ba4147808a142400084fb018e10ec0a38149008609d4160815f037e2dbc5af8ab116b6089e20688f8837f01140df822715962e7459e8b8708f61c62113c2c1022a043c46f90f2837f01141608955037e28d452486bb148906fe06380450a12000427d843b0ecd057e0228509000213ec063843b028e05240218323062a0a9c046824b0eaa10d20a4c57f07b5051e06380450a12000427d843b0a0644f2063c43d063a031c18a81bf064e06041918001008a092c1608115021e05242928147035e0d2c01983670b8629342288b5510690526191832702a210f418e80c7062a06fc156804300020114125850909f604d42c4817b086e0b9c1ec8149068a145c28685030a5226c20a4c43d063a031c18a81bf055a010c27d80010a120114191824b022a0c9c0a881350b1205ec21b83d905ce17940c0820d021e00d40d685170b3e192c1138451029214a40af81990d5910f648b81bf862a00040228323018e092c27d831d0a061bc4191832700a205440df4435808a13c20dfc1350b1210f40bd418385822d540df417b886a14020a3c0450a4a01440c140c7808a000428484fb06460c9c063843702f6051c2c88589086b10d4160417b82f613ec0008509008a031c21b8115021e1434512839f0579164627d80010a1210dc1918327062a093c0a385010b1323cc4ff417b89f600042848045018e10dc0bd81828a030b0408781130b1110d621a806d00d6443221ac2c1021e044c3d5806710ed060e19183150002093c27d83270c9606bc11384350b22140424985570305164618a84fb0c960b042c888cf1236155c5d345918a120c8c2f2831509f6192c08785911112229c45185570b4e2f2a2c8c50906461794160811300d21f445d844358582043c08984350f9e23320c1c2c1021e044c0c1870289270b042498b168a030b040878113119e01b403587a488a3289c5618b1708a2294a249c223179510d6160810f02262334036806b0f41060e160810f022643420bdc4fb018e140c41480c70a4a0c9c1918151026a060c2c081e7222609d429283230a1201142f285fd0b3a05ea0c1c31d062a0acc24940c7818e060c48b41b3836618720c1c1830a22031c022800109f60c8c18e8503064e0c5424a804313a605841fd821512f20544099824e8307031c2c184fb06460c742818183042a0fec24a83e08307160c022800106460c544bc9113049d031e2c1804500020c8c18e8315018e010c4e9814d04ea0a9c1fd821512f2093c888911302f70c9c294861d031a056c0afc5030a1a0e04193831d03060c8c10a831516462b5459c8a1914de2cc4102817a818f160c022850906460c7406386050bf6260410a83fb0bca166a063c583008a145c28483230b06))) (q (q (ReplayFast.packedGroup 6 0x10841fb808c864715d42ff83228d3b08ec8b046958a26167a1dac3b5078600d2349c5790a2e14841b1468187f615d4560833685a3456c88e82d112e1041e084810716ad19fe03f891f0ba119ee2d3821721d119de0d58bb48ccf135424a466187162c2a32bc3bf0a9d107e03c841f01351926578869522ad191e1c986e08c7b14148964605807e00aa2fec0d9080602022fdc5210e51179e1ef835322de135c2578bcd0119175628a852106a6175427182fb21f9096612c8ba88bb714ac45f45d789ae0ecc04645d383920c84189852d028d172e1b784988b87068c09845c1817602d416884be83d3079c0f489ca8b4f149409a459196c2020219ec033067a00ea081c0b5020602e22c7c16d229516265ae848d0b560aac0a280b88acf07dc0f78515019e05a22adc23916b1155e0fa914d009d14e62c091610002125a29bc1d704c20222287c2cd05ea1982286c1d70ad9134e26980270ab618f2284c3050c89140e26b839e8a030fdc19b83dd09fe13f41a2849289f7152c8b4854e89e3147480844e1827e12b610f812689270d8c19b445f89b2123a228d18b0a7a061218bc109095a0c5c171444d83ae2dea222c42907b910f626d8100886b07d412442f986420c6402984ff12e1040e17c810287a30f4421a87ab00da1ea221ac06700d2238a1e8c8770f1a01ac43a43ad85da18e21cdc3b307010de66a5893f1ee50d9e16682f701110d1e0f183d10b1e17d219ec3b917850cb618d830f036a058a193c393033a00b2191c3d50b410c7e790813f1efd0c7609f8be4862b391c72884091c9109ee13d84d304fe0a0407386670c710c3628e900481fb03f408043079b76080c7b642e79c0207fc80e42db85b607fc102903085b738541008de2859705c465c4049800a0122160c1d303010ade1348094856b149415e916f09ae0232008c07b0102117c00842af81da01ea151c4db09c2053212cc25909ce0c1c45d864a84b3139c18382478a5a19220e2c29305b5070614290cc837f07e408f40018002159a0d9c0010db506b6000917281930004064419780020eb20c1c00122a905ee00088ea829f00045e8414780022c7a08ac00106f1044e0008444809f000402741118002244a087c0011205041600082a281d3000434e40cf8002143a063c0010659023600082b68113000415a4087951611344b5405b847a464202ac0f516a101461c5833e808b03b48ab804380f60046131809a80030114021800106de140c286838100a20004008836f00aa119c1b58b23028e0562028c2c1008a2a8c29580e904ea01445a28aeb1042078c5c38b0901be45c2028c0450006467a00ac5232209004e2948bbc802300041b78045021e044450f80b50007119c1b5400180220114551810f0222467c059846704ea000c0098015000229d40f181ff15c10006022919f08ce1afc000401580021afc5a24013808a043c08880b304ea2a8c51f919303c5004600180111416004c4f14011802a000c0088087143a28644ec8045058213ec08a810f02221434089839b143e28341c5805108ce02dc1b4827502b6056401087050e3e016c04482c707561b1a043c0150022287450c89d90006011404e82c109f6045408781050222143408986d50736287c506838b117a220c02887330ffa0704163849d019e00bc3cc867b032e021c1864011802a000c008405b858201a419e401189f6143436a839b224e004200ac3390002119c02a40138582045408986d51462021400a4003808a043c08880030169004608886f70e8a004c008881c8007119c02d400180060004022810f022202345a08aa316422874059827502b205c456e408d8006000416081db0646043c18e811314e602340f0820d0a6d0236001800103fe2b72000c4030582031c034814f00020c9c18a81af022a0114191810f02220c742868327016a02cc0a88589030215b4023872710e621f43f6887b02f621c2000c04500020c8c1938315154602320a7c2bd07060b041b6892a818f13ec286805b018e0e7c2018045029e0abc5478a0e829f043c0888045080602cc05a8327062a0af40d686d509f6140c24785ff0c06100c1938353030626740a7418388060b04087811306a61b142908a49081a29620bdc00f0aae289a0a7c50d064e15bc08a81130e1a1be438886fb0e1e155c29c8bba818f031c07482750a4a0c9c0228aa30646054409a821703ca2d32074d04d0089031e0228aa3080600041918327062a0236123814f0b1205ea02dc115021e00d41c1836d16f101461b68a1e808709d48264003808a010c087805b0222196c07482c1011a014400180c706aa26145a78217027204d4479404380b6011408a810f0222010c32d803507060f4c1b68b74811b0f4c5af404380b6023402180e987a629da021c04505822bcc246912b14e6109c0218a711506032e13a8aea811b016c022810f0222023406583d30cb62d7a065c04505820004065913b147e0f4c1108a4914b203862138af28197032c5918aff1669032e36a80e104ea032a070c045022a043c0c1848d01d203841b6815b004a1ce2074c2c1125603a20c1c2c1018e021403880e107a62dd2070c6fd06d9032e0228043091a2482063c3d313f5023602d87430089016e02d91a505820234063804501c2413413a8aa301962d1457581e3170e45c40afc4270615) (ReplayFast.packedGroup 6 0x3c16a85730b3609ac10688370ae618842cd826b004600842f284f50fe6188429488370ae6166c010879f04d6179427a84fd0c1e283c294849100cf07a48b040238ae620dc310859b04d6003c29480210f3e179427e84f50c12181c0338023062605f41678a0f0921019e31085290ae6182441b800f05aa166c13582a90419015e3208609053a0832010c8370ae618842cd800f05aa09ac01080890c82008e007883705aa15cc310859b04d60224294860905420602010c00f038e07440e7817d062615cc310859b0bbe14a406f85a50a9620dc1bf837d011a18fc304860704ea119c24585d70082136c34482cf03ce441404082570a4200e403680230042042403580570fb644fc3cc405786f2015c4d240218292019c02b87fd0e3e008441640238072024404c81090292019c02b87f100461c5a04cc03900d602640a4805700cd026604c853a812300e40578091021102be0a48067004e009402b8712812300e40358091010a05246978099817e321a048cc2918da19a45f0406d858e0f44034cbe90e4e36d2024c651075612a435c89530c2d010625884d50119003e45c80690c0e12c423388370c4214a42b98609009215341de859b04d614c42c385e916e602642f285d7011a16942b6850d0a4216f42dd84c30916136c0dc81cd03b200e405782570102003c03681090292019c08583e707d2015c15686510c2e1b7437186e70dd619c436080410e260bcc392404180820ea4048825b1025019e03382531182008449442538046009444640678eca019c3a841498d8a1c1437a80270df5042668d8d2321c63462036c10907ce0fa4035805700da1f9c3f287db0e12193c0a4406d8e46193c129806d073a1bfc1d487c884a71bd43d1879902930ea418b406b82921d24036806b0ee9003e01c85e9058e042400781490816368c3428d0e801f09ac2f285a5077a17a41298441088e112c34987b50e12003c1bb4253811a130c129410982121c843cd806d0f950b1e6d08d9921c6366a156c85710de2024418883d05da134a129c2530ad6129c252880900da20f2129c3f10d4e1abc33286eb0cfa1b9c30b8253055a0b1c47e886f075a20f2163c773075a1d7a156c8f700da221a129c90d0eda23f443040998ae6188427a88b900d2181c25885290c1201241e480990552124204cc5730c42166c03488370a5202643044069917214a4310854d077a15cc2cd80690962136404685df04a6145a034c8b90a5218842a683bd0ae601a43a187f4809314a42b980490a2d01a627a8706809314a431085730b36012430786090b6a094a024c837059a15cc310859b0a521534024840311720ef413585310bd21d142588603015e0ab450781e705520a9c14e808903ae07340ec82570e6a01f41788039058e3a1c20183d100d201b403585e50f22037c16442c788061cd450784670ae618842cd883704d614c42f482e30e9201a404685e50986148416383790e461f2c37f87c90fa6193c1d48441062d0de602b872080d310fc230806885e312c426b849084af119412b808109b60232171ca0f0e6a00e403e8d1d1b3a3a2472b81990f7a246402b8826855b20dc2b986210b360266166826b041901a6034806d00d61e643cb877501321e8a034c749055a134403487230f8e1f243e9864f074e0c5a156c89b1132229404cc4cd074e194418b4049917214a4310854d077a15cc2cd883704d614c43a28467096201242eb810f011a122c26c84db09aa182416680af16e617942d280df0ada143429085bd037207340ec82ad007217a415380810132042416382e300ae218c417885510722004178877b09a50b8e3e087cd0f560b260918378858f382c6f690e31bf5012641b85730c42166c29487450a2e15cc310859b0bbe115c2308465087e22e425885290a9a0ef429885870bd2094c30480af0ada06e40eb81cd03b204242b58049132e24343f288e90eda218412d8007001e0b1c02b86788093194430b86e30dca1ba4355866307de01243c2881f102a20bc08582c904b60e8c17888628093015c3ec87b50e121eac00783af009104264df81091382242c47389350fba216c32882c904b60bc457c82e28e8b09ac29485730c0e145c2da85e509ea1fd2349c26b132e1a4c41f456b894e129443042ad8ada0c4c2b582ac84a714a4129884c8e8716d428b473f8d8e1b7e244808c808f08f42158046857f249411d85230dbd011e4bc814d141e0afc023473d89aa10ec27e84948e73028400084c08aaf0a945c0855702d1175611e857d00b614842ea85168b8f08241058088860312345ae8939055245842cc860b0602171c46b473589b62eaa399c391138a2bfa398c57b07c51cb62338afe8e57021402e47298a4a04ca2eec0350bba00da393c13f1b811c8e3ea806d0f491c86034806b1139042608681090e411c1e31f85e5064215b2033c76b0e6a1c1c3ae82f100ce134a38cc13f18511c467d3870f827e31b2386c171133512f625e853f0c6118e62ff8ba485e70bcc31c44bf85ae12fa385cff50a363c42381c58304721b7c0f94701872a0d7c1a646fd88ba0afc5b881f2808f0f5c02385ce8df3135c26d803a8def091433f46078ae614a430346f38af617ea378c9790dbf1b541eb46db8ba2173417d880c8dab34a409b90f106cd1b3e2148011141d1b1e1f183e10d5b)) (q (ReplayFast.packedGroup 6 0x44a2dcc36d0b720f4a3adc281227225cc0ad46bd86861af41b646d58b0208e436a4721898223ea32cc7030e41142651281a70cb245fa260c52b034e2ed45998112814314b425c84c103d2028215bc2b71d81000600080ea856f1d7c2848571056e1d740a58765064a1d6a3b2c3c91dae1d9406082131d662fec7738ec71d9604fc23c828111c91d962b8910f0eb51d8e7698ee1112e38aa3adc7551d650ade284875d02960adc7598ed30e8a2fec76b875b1dce11e48718ee08eb71fdc7638ee1032a465215bceb307923b5c5fd813f0eb6030477384790e8a2fec2be85b51c560adc6d2475b8afa1d6a15bc0850f5a247c15b8ebb0b3d1d7676c875d0ebf1d14759475d8a121d443ae836287b715ec27e84f5092a0f6a3aec5091d6615ec3add10f0eab146c76f47519db23acc1af874486c7037418586810846105c1b1874b89fe12523a4c479220d1d1e0ca86a28db715f436d81f68e8743dc08c8b128c5b18b407545099d823b94759850917f604fc2568eca8a131d0c3a383c901823acc76b87450a363b9c76f84790e463b847638637032a052c5fd813f11b6142447647479d661d1476c87430ccd1a061fd868106160cdc26a89948ccf0fec18580dd0cfa199a3a1cee51dae3acc3a187458a3a3b8a3a1cb730fee1802393c72716e61cd628e8ef08e4f146c775435f86be0c2a392c11b03c11c8e2bb83248e43274c39e8a0e8e3f15d4192468788ce1752316c58100030a9c00081f48c033b1c1288ede8bab100c0a6424787ca003a0f8c079172a01fa00ac23b0afa148c2d3862d002a054418c90f104de091c0f8456ba24a15aa253c57d094d17360c6883a8b730e0c2dc43c18b8e2a6a123c3c1048d16d621885d485f70d9c0b540c981920a642da42478b9a0bec30082471d790d7e2138421082a0fec33e835f0119179e2ba85e70d0d1c5e2c187138852179c869432387f6037418585a109aa0c8c259c4b309291c262bd86168e0f120c1fc470588060c2a37fc2a500b51bee1b6896907a51bd628d8ffe80b30164375907507164142375c3930722410a374c3e5079d1b9e0ff86e58502078a371c21f043a3a0a36fc13f17d51b7620a81b289c7138c32146d78a36311a07ec0fd00f51b5627686d522451b1615286348d8710a402146c18136025c1318ae28d5f10c4040463987f60c2c074833688b7109407c8010856b160c15a43bb88b6115450743618022139426d86388087010c040432f89620eec19783610dbe0f7234ac6d701711a4e62980851bf909ae28984b70bca0c641358ba2896f144c34a86930b3512c625884b707b91aae2bd83e08d4f07541df80528d2f1a5c07f46a19aea35e431b8d768d270b643184689828e059c599831303151a1606c80388cfb15d43eb84b301b915be2b78b9903ae1ca2200c4ff0a0a10041afc35f066e0ecc3064091935202444cf4679832a25aa338c3fb0ccb08342cf4663830a462c3ff46578bba014c5a3831315910c560a283148ca32d2c578464187f6003a31fc57f011a043c21283e28c73434c214851306a518d6076911d016607bc16b90d4856b14941ef82b507c5185e29180c5084e0ad41ef460f85fa0bd4189830f12ee058a303c52b0fd1053e11c814e864f00fc19346038a3642422efc58316b246840fb4367834206a4027836702d1175e15186c28ba310bc26b83528b7b07d40fb898b04be0c3c10a44a1880612822dac28d0bb602222b6c383031a2bc22b5c5c707e9152e2c081f7178e182a25cc4b905b22e7a2a2c5c1066d14ee59d8893142914361c58aae84fb09f406e44eb81b6102c03a44a5894a07ca26fc26901350986130826712f101361df804c88bf0c4c26f443f887e07ca013c0750686009c0944375872643ca00ec375017e00721facb9f12da08a40444287850e02cc05d84b508bd0f6e1fa841707b5139e1b0841506a10256136809489bf075415c441b86c2106a136c26d21f1136623d847d2041092e09b865d0c3a0c4c12544d386220542268c3750931130e1f58060895f1c6c89c44a9842e18d222ec59d0b4211745b844a789d608ec252c6d503ed107620e80808923091404042b5895e2f3415a446595a2003a02ac4f700a911860328974878b14a41e2444b853625fa21fc26710450e6e258839a885b135c4ca42d385a618e2209c4b10bad0fc6259854487df139c42343d18a4210b21e2c5730fe90f062e884df0b990ef60cf85da875b08e403f4007800e0d021d4c1a902d5001e0398007024d0e8e28c8f42873b0dd4224435b89461a841ad437f82a2052c1308b5886f30efc1c042cf84220b3a1bbc393071641f218ecf5f1e7e0e24798431784fe056a0bdc17b0782153a163c203058d0c5616f855085ef0f1432b42f388aa0f0c04642f1843e088472642ed8a3a3f5a171c1951a650b3e0a58272837306e480888f11e350b2628e90b8858f07fc7b242ad8a3a31ba12dc31504b63e2c2058fa084b710342078f8284af3a3410f8e6684a7064c0cc8fa6837306e40ff82011be906e63b88db08293146c7e2410b88ce438a084c51d211502be0878962813307fc0f0405788261a62010c30505ee1822007c00f004220dc16a85730c42166c13581d3011214a42b6850500ae1792048c4df0fe501b66ca831d1b2501ae30784d90c11008e0f489cb05ea0922010c621106e) (q (ReplayFast.packedGroup 6 0x7a43108bbf0f491f9680b82070c0214e48b082171ada28547ef47df8a3a359a3dfc2ab0a7a248c2d547af8c4215cc29482ab0a7a01ac304864b0f4314a42b9862100411e3e28d851d217d152e28d851d20010c06579848d060224e48b082a90a96097c10a86270971009e20580268f1b146c69045af87220da2103c2070b5e1dc628e851b1afe19046bd463f87e618fa3aac3890d791b062bf90d30852121c1ef80fd0022460c188843c8c3339a43fc90328bfb00441ef45af8bfa081c30c87710f5e1b043bf87df0afe41443c785af21691b063ef87af0afe311461485af18e118662fe82070ee204840a582070c321dfc817877f027e15fc04e8bd520a21e843678e9301b602143c68bd70d8118662fe8c6d07222efc0f580a51872085c07587188bfb081c2fe86190eaa1bcc82146198f7e186461a47e3843e1c9425647e183fe16123efc21f106607843eec1ff1c251f6e0ff8dd28eab37f43aa90788f673f3c3868cd08ee30e2c35e46838a3a3a2a33ad10f0c05158685582512169081e33a8d730ee219d483380510dda110c1c5851b2126067457f8561005a11d42368206814b064c1b687b3014a056a33ac6751ada1a0c3c546758ee21f4c2fed0750726067433a8bbf068600bc2fe8e7a8fb3146c80c45fd842e17f23eac51d1fc91f4e23d86be8fa3146c7f047cf8a36147484e47bd8a36147483f46cd843e1b3454247718f7a1dc430147bd8ee21ef43c547c38a3635ba3dec7710f561ef426880cd21551ef63e1851b20f91ede28d8c548ee31edc6b987b70ee21ef439d90230f9b1f0425690968f8304fc62f47bd99d21e0c2c0873b001e188470383e50dfa22ac2ce477199a61ef48048771001e0f948cc8dec8f7b1dc42c08cd3013a1194153870d1fa11ede3db8d6d0d071a0c2e5c51d1afd0b0604e85cb05811ede3db873b0f821ef434187c90f97147485c84e118dd1f2628e90308f7b1f0406687bd0f491f0604e87bf0f821f1a39dc5790e751f1e28e90768f871dfc62947c18a5215cc8a184650a4209d43e0901b150a421a3e0d017106641e23dfd0750b022efc29d821701d63f7a3dec09d001e0cd416047b7a0861a0c3c4469f8ae61192341c00f07ca13e230cc77f203517b610285ec858316042328b730c4222e4153829105822e6a175c1ff0c3105be0ca899b0f663b3c5df816f05d604f48be81c300590d761ae869f0d051ed60b889b48f67064c0174183852a02240c185da8f6326cc6a047af84fe2cea3d6c92f1e5d1eae28d8cf48f53146c81647a78a36426a3d2c51d21651e8e28d90aa8f432fa43bf8e128f3f146c748479d8a3638423cdc51b215d1e66643817121ee35f23cbc51d19f11e4628e8ff88f1f30a46ab877f1fed1e2e28d8d7a8ddf064c37747898a3a414a3c3c51d0a36416208cc99b02323b3a3c2c51b209d1e0e28e90948f031474814477f827e07aa3bdc51b20491dc628e904a8edf3b840e6c1cd0ef23b5c3008ee7058b11e487141cd829e1ba43bc8ed706c61804060814f1d6607342d28744839b1d1428985111dce11e46d288651c56073457f8d2f058a3b2c3aac1ff15690b1623c87550242213c3b841cd9c563b9c31b81211d8e06540ad8aff04ea0a0476581f703ea08ac11a8645127a06bc02781cb039a243c3b789cf02e605c4162477986c63b623afc7791dd91d1676985211dc91ba676085251da518061b180011d963acc0a785130e8a1d542328275226a3692000c14f0a2600047598ed7029e0d8c3af86e90c011de62918ec28c033b647698ec10a461802374c75f029e149476046019dca102430086e90e891dde20486e98dd2003a3afceb30e8a3acc3aa814f0a260d8c770846504ea0a9c8668ec686c7053c3af85210eea3acc1b187448ebf1dd43af46d1843e03741fd86410da222a416e85ff0cc51dd675987450c821d523b9c4030ee31dc4307822b019210d40b4804f02d51dc60fb807f03e609a406442fb81920bec0c3476da296078a085c10b01b90ade08589d2829f053c15b8eb30eaa15043a24763834e092a15bc76d0d5e053c15b8ed70ec63b9c6978ee110363b623b1c75d0e4e1d543b18eb88edb1abc3afc6670ebd1d9e27390e513ba1b0a3b1cead1d6222c475b473584da0542393d17f034e1874189831b08be073c2ad82b102c508fe8bf88fb0d52069c117823f028d1abe759814f0a5a450c3a2414f856e1c9c76387510e6a1abc0a787631dad053e765814f056e0afc76c47359d8e1c9c0a782b70e6a1d463ad8ee68e6b00547654727829e3acc28d8579221e3b7a357c14f056e3b5c04f818d1d8e1abc39386a31dcd1c9e2538eca8d5f1abc04f818d0af2443c3aa8ead1d6a14d475b46af813e091446e86af09ca2daa32cc4091709053e15b8727029e3b1c773875b1d95053e39387510cb2053c3b8874507923ab453490fa829f19643a882b71dae15dc28b814f0ec519663a88727056e1d9c75c8edd0cb21cd23b3c75f0ea23b5c39382b70aee145c0a786591da238a487983891db519661fd86588ea33b5c39382b70ea21d9c3b647719de2147475c476d9de63b743b5c4790b711d9e38182b50de238b46d48403042e26145ff47518ebe1c9c3a88ed7056e15dc889814f1dce1c5471547279dae1d9c3938eb88ecf18045b9875e8ecb15fc389475d8a56069c3548b330c1e) (ReplayFast.packedGroup 6 0x18fe31f864f8a3a385231fc6410f39186628d90730bdb147432090768b1b18b428e870b0c823fe2160c2c108cb019c81142c180ce3a1c0338ce900ce039c3168feb0b0205c428e8603212a081c232827502b105260a482c11d2610142bf80e70852101e13b83de880b1e14320878885830524033909284ef15fc869848308521c0431f41498292019c073840504ee101c2bf858d0bda0b0473445ed8afe1d022c6c57f0e82402a203c0e700ce05242028277204616043a044058c5a408c734900b0afe0b0621490d307be119c1b68383151d09de7f58fc31cb23f4c2bf842921a6119c1b68383069a0eec38080ae8293405c2c0862d02923f7a033c06704ee04fc20281ff05811016202852d0bda019a160c0e700ce1014203851b0a3a38547088295001e0f9427c8601055614f486d818d22a6367a13bc2c1080e039c202851d0a3631bc6358295001e0f9427c8bad0c0209dc5f942c1880e101429680670a3a146c2c6813f058207fc2f6c11f0b1e078a160cdef1c220b0470a458d988a31bc63582c18e76003c3d782c0880f039c202806718a604fc28e851b20ee41cc3fb86211bfa07fc424816d023d101603384050e86047463644058b1a101407387190a3a1c2c7fc800f07ca2eb427c8e59080e18022c6c0671fbe0474629440580ce10140ff858d0e86095467b458d9fa61c2c39d87e31ff510166468dd305162fa21c3c1710ca50b061f284f90c0109de15590da81030f344c14067810218b40338065202e30e4336813f0a36180430c902d0e76402c09ec881205d020609e80810b021d0467b817102b209d44be818f83f21c3c08f408180ce3f7c0408fd308160d0c1c48ff681033304040860122c2085c083c719024d020623d84d1228a3fd439d8ffa80cf039c04080670582041c09ec6551f85041e073858d020e16043a08cf6820f039c083860122c2085c10381bb17e5041e0b8847b09320db4255837106e60e1c0c7819102b2041c47c827504ee10144be81f9023e04f409f8a010d35163672c858d11023fda160d01705823f7a2c6c2070c010b062c081498e8241d2033c06701ce020631690171cd230e4336851b0a3a1804816903108f60202033c06702920b0480b900b0e7639a446e83831996242481642c185821cec2da879e858317b4739858d00b6180413a83c919aa2784827851d0582414a2f6d0430b6a39ea0a4c0670bda3ef439d81488bdb019c7e9873b0b6a193a033c0670bda19563a1902e8bdb3f0c033c6550cb61a3c2f685811d2e0944748851d0a523a543d9800f0c42180437e80670b3917b607382070c0217b428e83c919f633e412882c119e917b607382070c0217b43d9c3c90f660b043a190b28f671d0c2b0468f8d1e367a386c51d1d291a3e70b80e704a214741e482071c22385416086008cb7374c72c8cc101ce081c30085ed07923fe4160870a8cab3f7c66f817121ee41d2327c51b1cb515761c4895d219e0db419f83ab098a11b422184110caa193c2ae465187de1822285c0bd043a2a4432d448b8a3a397a1d7d15b09760b4208ec13f0239046e4b3811b0b0904768ca8127075e04740ee8158880f15cc0768127042e455c03c891f08b2026c26f83190b3a167c86d8b890bfe456a145c13f02e209541458158879b03b432843af823e05540f1435d891603d405a428b83ba049a12ac17103c212ac091811e840f0aa449c80ed21b60b5c8ae41bf8a3a33620cdc16d037d02b628d9036810315cc1e4800f0c4211941f2827505420f340568183080603644a0808082df146c704413b8a3631da073c2070c02039c09d816f1ada146c28e8d7b1afa35fc0ca838921ee05b43f2416f8242355c29e85ab038e147428d8d7f0f4235ea09dc0e71ad204ec28d8d7b0e76360209dc7e30a15039e08c816f040e1804073813b02421bb42018af31fd61efc39690928277419c2c48fde81cf05bc28582070c021fcc09d838b00a21bb422184070336039c0ce8ff6833714f40c680e68277081c300850b02de04ec83c87f3067204847ef853d0b5619ac3df81c71cf6016424581b50686463407782430806173c48f807c81cf4654094802f005a086c07383af06b904ee204821f0bd212b40948ab5150a16c409d818d033607f4327853d05162ca412a416f8a161a3c0b787b28ddf1cec848416f8e1a22dc377880102de33ec404c73b21552006839873b20f11ece0a987b320a205be377816e8fdb1df484b468f8a16081c300868f100214b4155853d0a3a19b462288090af21fb2404d0b9228e1e6a400c2070c021a3c7e98ffb0e761c2a347c5e9043e2ad42568a85025207f409d818d033614f41458b29165a095634782548ffb0d5402847f581b224423d0c7a103691fce10e80268cdb04fc336853c8f4b436405d450b8a161e943d447f1827e30e23d2c78b040e18048b08217142a081c30085390e15142e28587a51ac51f96294883b11651e9628587e5040e180409087a51f8616ac0be853d036a1e843e447a58a6240bc0b7c39102dd142e3f287a5040e18048b082170a72142a3f7c6210c4e0852285cd570a1635f23d2c2070c02458410b83010a721e9450a8fea8f4b081c3009161042e0aa429c87a5004e285472c805b0a1a3fea3d2c2070c02458410b85810a521e945df90510fdb148428b47a58c02458410b89390a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454c5df8192888b3c9c2568f6680f71bcc03d84451a7e14742db8d7e888b01ec22285b78b06199c1fd835f0616077c3424445888a0b261648f5a888b01ec06284450b6e3d5c788849f1eb916de28e87912176127c85944458242057c1b084451c76088c34744458a3a31bc3bf90b282bf160c25d85110e2e19b203dc07b02be11146b1844500f6142c81745b384462efa222c4451a7e03146c0821f0b66049a281ce43106638fa222c07b018a0ce422285031eae20cc3d645038236140c214830a8a071f8c74b44ad833a454a222c35f00f7163403d80c507f214843e58f5710663d6a03dc58d00f61ab406283f90af61c4c30a852b088a38ec7ab86b11e21111628e870d11aa3fe203dc6ad018a048403d858d07f212b4377407b88521c4c8b785b721ca1454281839f179211142728ae300f6098c124830f062618bc52d8aa48ddf1c3471d419383263c4a256c21d095a2efc45787e31e261b0e295863a8d5b1ab4360842922de43941cf84f509ca1b0a360c6171c751ab62f780c50d5a08745df81e1058e384a356c6171a7d12b65df84ac8d1f2efc7ab463b904211cc8a946178a36147485644ada076431c4d58f6685b73c9c28e903e818b031416d863b0b06445425642d9845208cc1fa808905b207a2256c2db0c76031429282b50e120cac18086010b06129410b84030e2e1a3c25686ad0c2e094474b46ad84a23602347c5250e2e3b7c6bd86171d211a1620a834904d6094c33ec37d066d0d862148a0f0b06434c1b08b6c8cdb160c1528a7b0c1e262a16dc63b0e120b6a32dc5191ff10b6e31d82db0a4a0d7a16dc58d0c760314292876505b518fe2148af30d8118ee062861b9dfe14747d486410ead13260ff84c88a172bfc23380dc893f142c201849f15fd18661f284031519185e15a86f10806085c40343238aea0c8a0c7c3ab031d040e279810286c310a41b0445f87f619f20e4c1c908bd1836295872085f714ac17d45fb87860bba2efc3f30d59133e29285de87eb44941fa441b8a42106a223c52911650d6e29184a686a3148c30d402384be008a0c7c44706b5049629186f6818b04940628525099e10a41a98351031e1d9a267c52506be133c2c6c7c91e41133e292835f0e120b6a1fcc5cb1a7d0b6e16d8e3b1eb63d646da82210ec10b6e16d870d03c2088416440c5824a353477f80c508520fe2062ceff1efe392c7d38aff08ce03740628fa9099e3eaa13bc2771dfd0b961418aea824b04941728f751a9a3eb42c6836308fe179e57f8fa68b1b160c1528497229a12ec288835f0aaf085416a832c897729ec2ab82fd170112b66ab88071cb10b9629286f10452085c15a8b1d08061c24381835f0b120b941b184bb08ca030c25645898f223c42172c583054a125c17280b3064a0f5407282d70fae08522aec47f15fd12be4bd80b2824b04942578eff1a9a3eb41fc8403084e3eac7d3850b8186276c33444bb9d32201c6c144af8a4a1bc410b82b508061c243818465095a030c74c8c73130a3862256ce971c2e261463844659d2631b44c28e1284f30ad420a85250b061834129c73f090a1b1a081c4850206274a092c1250852094c15e838304f20d8c5208f5d085214942f3832e88c70634257427988520af413c8525031d0cbe28e90ba831f10a4273832f0d8613940c744319dfe0fe618582778a3a3ea2092c12504ee3bfc18bc5250eb63d7213bc12504a61c24292835f0e1a1d6c85e84cf2175094e0928d4d1f5a094c35141038976040a0efc48507f1063e06384850a0104960928f2082930a1438e4125824a05246b1903522b240ca0a4c57b0c2e3dfa092c12506be1f22092c5251f01039e2188477055e118c02240ab81560562033c3950c19018e031806720ce05246fe81ff0132085c10e821f1cf6049483c406380c6039c0a487550fba2ad42c28e9303c2085c70990b5024b10ac498807f07ca18ea031c0e700c605240338e071fd607fc0c786010a7a06343e08124831f2e3c55a85850aba424a073c0630292063c2bf80e7091a16247e98dd321a61192073c18f0afe018c0a480e7062e07fc0ef84ad21a610a4241848704ee44f2256c1ff03be2ad482a842b0a3a0c2c82943178afe374c6f7852d0d9a17ec70b41df8afe2ad42c28e730bf63a5a0c7c0630292019c8248e071fd607fc55a87ec80c7019c03190670292039c6fe818f091a2d743f083af1cf5063e0a4811795561802031c149022e2aac300806701ce018c16080670f822c4c8494063831e12345ae83e50eaa384c0ff8063017a02e413a81df043a3a4a0c7ce870d62424a08bc1170292019c073818f0c020b048248e0703fe2ad484b851b0ddd063e18b84ef032a1f7208bc149031e045c30084ad17d211965ae83e515e6100c0ff8ab500c6142c23244ad827e12b44b384659ce6038474b411784fe056427781ff022e259c6cf418f8292019c74387e11c0d0526232818f0292405c3aa902e88cb11940c7c1490c3218fa0a4c18f2016052403390230de640cc11187f1024d063e31f858d0b021d0467b85810e8205c40ac8275031e061a31fc0670c5a3fac2c0874121250b0624683af16b905260a482c10a3614748168641206105260a482c10c33039c18086010b1a186431f851b19ea19043cb463f8c7e05c405f86bd09560e0c0c690df002e0d9401e86850151) (ReplayFast.packedGroup 6 0x73476d42798dd2053a131c4030221095e155853d0b5614b43d7918b038a1894328425380820e841a9803501ea260a109d01d03da1f62048c0631e9101ee4b0869e8097202c12b8e4880830104214830b0b6e012c020809106c20104048821300f50246020842901220c2c2c6424984ea43fa048c0910242092402580410de610a418582c906c6087c07087e3060e2ad2124c07b00821bcc21480ed055e455c131824906260bf401d8033072a014a109c0ed0d9d057e5b680ed00210446157915704c6183c1244091808210a4185827700f601042148525057a139c1c181b3096219bc280404b80f60104214857f080d0106379804b008218b430a85b70096010431686150592012c020862d0c2a1bbc025807b008202440af862d0c2a12a42eb81110a22084c1fb83f3066606cc1a6803b006a177c0c6815d05ee25ac1e342138096010403d809102be18b450789d308420d2c24a84ff0cad0446025807b008202440af85830c5a1854254828d05320bd419084e700ce1fac36380530842119c87685dc81230b9415a4041859e012c03d858300820c0430d861508061054129839504f212a4147829b05ea0c840d7803b12de274c1f28e970b0602442f08a8d1c2d02466e48a8d18410106025858300820acc10983490952175c14e829105ea0c840c081af0122121c241835f011a0fcc088435f80f60e5401d4041809601ec2c18525056a139c033842100810b3e025807b0b0617bc1598511059e0d7c180861509520a3c14d82f5064206040d7861b080610541a58253007600dc06c82f714fa1b0230dc58300f6283c38083f304a50d7e16785ef0566012c2c183630426018c1a484a904ea175c14e829105ea0c840c081af0122119c1af8d9321fe323a1afc7f900d243fc65240918a22160c03d89d3029a0fdc2ef842106960d7c04842cf8bde012c30d8301059d186e2f782b30c36084e02586150425186e1a4827686bf0bdc01c434980f60fec383830b02221b7421083490bba0efc19b42b38096160c03d84e706be019c25482530d8e043c15945ef809601ec2c18525056a139c033842104a6010636385df00820cdc1a286568bc330bc3a08c7c899f08240f942e580f614940d384cf22fe142430e82c3039e253a16dce05130a3a12109c583056612a2025c2131e42012c109806305c9012e109807b0096109c7bf421385b6084c30a86ee8a8f06343c942db85b6012c36185468b6f1f1c79e454d99f21474652454784261854271c6171eaa14647ac44278a4a1d8a1e3c9331f490b6e109804b00f60b6c288876306be09da16dc07b0fd20b3a109c04b04260b6c0318e3a85b714b431d4213809601ec29687e90c35064e0c981ff084d041e42e84e306a5012e109810705b6012c172c6150b190b6e1728213020e0f1c30a8f7f205e0b6c33c8e27038239c21e3c10704260f1c7c080631e490f1e109810705ca3dfc03181951c6625ac79342e59f86041e10983c705ca012c30a8107091a3a4c10e854c891b1ac43774107878e3fec10f81071e210b961e382e51fee3a4c4228ee085cb0f1c172848d0d623a5a246c9c706c50b962468e591ff63ff41728ec6891b0f1c0318f10878f084c2a3804b059f185413b404b80f609342bf8af3091a2d7420a84210bf2177c56080dd07ee0ccc2f081b3059e019c2888091062a02e4082856900960f1a2a3c2131c96084c7ba8fab0b6e3b02109c213205e084c74982131fee149403d806709ce151c129857f216a08842a6c1e5050242da2a3d075216a14941af82210a8e15343ad81e10406387a2a6d1392191151e292857f221e09442db8ee88427084c292835f0b19084e292835f0dde17bc292835f00f6019c273821304a61454125854703462f040c0854d0e160b2411091390c2e442a2a6c4fb139a1532109c5ef04263b1c29287508bdf084c2bf852500f6139c887806704a614941af8ee30a323b7a222c9851c21084e04e85ef088a084c72c8e691d2e3a6473d867b04fe18dc520838302b60af44d0855910ba11344c844458bde14942bf84448bdf14942f7835f0c860b242db9035202e378c665866d850a196e23f90fe8c873fec7e185ef05ca3ff22f7c5250afe443c1af8643059216dc2f746438afe1494887835f0cb63fd22dbc27f15d5118e140846302b501ee03d85b71e7918fe42c8b9a8b6f16dc379807b00c61f1c30ac35f07f60c2c22f841508420d24046867d04d516f6031907a8b6f16dc03d8f3c8b6f01ec7c8807b0a4a0d7c3e345b390ba34b432145a9850a3d1a29dc1ff089d140e140866889a735240318d3a895b34a42d384d316cd0bd612785a88567117417a824f06320aca254c5830b7911760f98189042a0c441594445a21e0d7c360442784063c0a0c9cdab0402371a070c28303c90316011845c814b14ac25d407b818a01ec0318d3f018a01ec0318193014a18fc71f40a58326038403d830117aa03143ba80630722029439c8e3115c6085c5df4193818a01ec07083010eea036c22280630afe14ec39c8f1281c3031403d80630afe064c29084270eca038471f8391033a12a45df40e181c21dd403180db1eae11161c887688327031403d80630326111431f8e32888b031403d819300c618fc281419380c611140c985b31e49064e11180630afe064c5df8ab50a5a1b441638db68327)) (q (ReplayFast.packedGroup 6 0x3d5a246c40f10a501360268f1087e73dac8798e40838709d4334407188561cc2026c1c3009a01c41b183f308d33c741c4836d0eaa11fc7944071838601c41f9cf3d07120db4233814d0806433a1f1c3f307460f5402243d1951a1a1c1b640719e7a070c0268c05071201c479383cd8af60d5e1b680e30685086e291857b048a10ac33f4071871243cc7198c9d043601c469b421b8712066450141c39e923cf4026861b038622c47ad805b04ea0e5410d431d959a073210dc6691a7d086611c80ed22ae256c58341c387120ce456681cd079a0ccc69b41b1832a1d040ad85810b51013678881b11e7a01340e182191b261ac46d5421982160e241b6834308ce100c1ee83e5091a3004717819300c1070e1c4836d06861d5423384030e620f8c289875b1c8a43cc7b741b19e7a01340d8804d1e7a070c038838906da0d0c3aa846708061cc419983d1113e34ca0e1c1c303620e241b683430eaa119c20183e30a261d6c1998d46838701c40d8c36307120db419f875508fe0d543408dbb0d163db2038c38906d20db419f836f08ce0d542344009870600ec01b80d9007a01c419d8008809b3d247888f3d112e38ec18e8f3d07120ce429a83950a6206dc0d885e1032a2d0c7ae8d3f06ae159450a90f70cd2086c10c816d0576070c890804d0e9d17861c48d3306ae2d0c2b28f07136a05b422382768a6b0e5429a86611ea914d66998b371a81147e57f8d34872b0e2419c83cc863b0c747a4434988ce0e8a18ec31d1e7a0d24009839511620b221e6c36d159a119c0e683a385a213fc2f583cc872b004c0078f5b07ca197a1a4cf3d07122d0c7ae431d8e160c741ca831d06920e8c7aa44719e7e2b343348ca70c0209d41834469875e0cda1d1c3a30a6a063412885e1013e0e244848614863b0c747a44357871245f218ec349067218a479f831d181e2bbc5768587067e0db428f835906ae11a423886b88c533cf41288535031a3d6c04f861b87122a7c71d4615953e323a1a4c52f0c2a0e5430a910b06920ce479f831d1685185606f86150502186c7a589e11945186e30a861b1e7e22c47b0461b8502278465088b1195918567a38f5311623dba1a4c51919563db40ba83488bdf0a0c26745e79ec2178628c8f6a88bb11740fb45df81b201c22ebc011066d17466dc8eb921fe32b22d1c2751295158620780c289df11741eb40af87e602ba267c47d21fd08b611684ce89630e4c19f44078a4e145a1e8cd470c6e35121e3c2f5069612c4290806707a21bec23c851d0a36113c1e3835f03fe1404203435f9c2a06b41af44b18a421bec23c851d0a36113c1e384ef0962202485b44ef9b061cec6bd44b18f6a101a227c66b11910e9623c86fa86bf385470c800f1c210bd617a80c50696018c19c8c71027e2ebc5d990bd08f22e148a8836d06d6110426683a50946259c02b42f58fc60312108c961060d03160628fab018a08441a541158a36045416442118a4a1bec23c851b059242f408ac8d1215d031608a80c5042207fc7d6844f0696031408a83390962084417a8fad08f2353449b82791452392c65b835f1eea1006140916a86bf05fc86d8fa705f309d42fb42f59f5a11e42f3422f8a261e52108cdc1022b0314258834b0672147410881ff0a3613bc08a88d3145209e43728d831d3203b4167835f19f90456292834b03b60ce417c840108f210a431b810704f2045417a822e877b088420680c2845f14945148e5901da150c8bd841c822b14940208d7f1af6355c1de817f0a5604540d2808904da43c43e28949010a347c2e8822f091e169c1ff862904de168a277c1ff0a4a0d2c26486fb03c211e410b8e990b4e04dc6948151031a33f42a1803f01b200a2200cff705ea35f217ccffd05ea360a108c34b018a149437d84791c310316258834b042210040ff856114520ce449b82771c9614a4310800f0ae63e9c0628cb707fa0ffc3da817109de35340ac8279036609d407683a101660be420e4561808224dc13b8f750f5e01ea273c7af0d3d10066e0821189ce07fc258834b067228a410888d304f2146c28e840119f21406255872f03c110064688e910a0233d407682cf06bf063425542118696076c28d851d0a4a17a402083c70a5a0bd43fb8211080235fc17786fb19f242cc23d803f072207341af875889cf1474273450191a235ec67a87b50ac1139e2928e1511a21fdc70882511ba512c660e84b109ce0d2c0ed8c7305ea11e45f08aff18d9139e6398c29050205640b88bdc8963307428e851b0a4a120e6378b7318d510a614185f688430a0420ac4790bed101e67c8cfd16e633d21e3cff91fea23447fe439593863d2a1afc383003e2bfc30283071792119c06c8293852619321a5c0411e920a2e145835f069601043e6434b85160d7c1a543618a5a1fa21afc52100821474159854121290d2e0208f9903b60a2c17a80410a3a0acc84a90971ae6424c29588d10722426408a818d16ed0bd621382e58a4a1fa48bf81a70a5a2ed430e831b039e07540b18a2501da0ac2145c04105163d22167c33d0e510a2e16782e500820d2c17a828b19d10d2e0208f9885cb0b3c28e82e5008233a484a817111a242641a4c28102b10cce57f83910332247433443078c0a1fd41b642f58082317a172c04105650b3e0208fea856b073476642b38c063d22157c041051f) (ReplayFast.packedGroup 6 0x3cf400382b707ca0e2402383cd1c860f4460a40478022001c023820282bb1694003804d0022057479e810b071243cc10184a91c8a0a945208e248407001c026801102ba3cf415b838906720c0c22d8b6d0baa0d0a0aec04d000e00442f1812d02ba085c11482fb06923d1c7a285611c6d05760d3858314f604c413081c902a1032e07680ca802300447ab41139c8618ec78240f78a56069c46280cb166603dc1584011800e00443aa8f3c80233cf4008800701df0e241e6401180223cf2065c1a70ea6289419e83b90266144417740118712001c026830900220d8c06586bf0dda0d64233847f080615d41ee8f291b763db41f2820321ea32ba065ca411a8d004600883bf0712042c2eb836d0806119c4ae83dd06de093428c80cb062a02e413a8eff1eb62a142c640cb81963c02008c3bf0712042c1ac85d706da144c201846712ba0f741b783f700220fcc28c80ef02fe0c5431780b90aa20a7c0ae811281df179c8798e3c8023004406c80ef07b205fc4a185cd02250f663d8802f031a19743448132877f14541ac40e381c61bb21acc38901c6175a184c007009a0c241b18359077e0e24234836d08fe3dbc3668f06877f069c138c86d166609c21acc52b06b1038e071836c86b30e24085836d08fe442a184c389000e013418483e307b20efc1c484130c760d62209ce430d9a38ba1ecc3390222149c28b83d907450f8e02683390c2a38ec8798f5a8613001c02683390a560c241a443bf9e4e43cc719434987120d248798f610a32042c7b54359a1e63c121a4ce3d219e1464201830b1c810c26288830901da0e8c1f1841302210c7620c83be861318543b1430588ae12da143c40f0d9509c61588311062605441844259864208ac134424389ea13742728042847b304471f8f25195208f46db88bb14523d9a11ec52d0a563da41ce8f5e800f001c7ab40218706272412c8752800f001c010804d0c5a001c790422188ce1efa010c0211e9104b609682428043008471d822104e201342be823d14f607344408f3c84e33ca41628f1c844309c43148221050e013419c8303039a29a487d865086070a9407686c507460714059822b046a145425a894d086909c602682710a46129c7948e331e3a187c23c86bf1a6d09c6314822104e204b4143c4d30bae10247a28b431edd04b646281a7098203244ab8267025909c612185d708123d147b78f61073a32b2121c239034e1aa44ab8511025a099c34442219e4e22c478e40f18aee3db2048c577097501f61108672800f001c7a48021912e3cf2003c007009a03c42968287004202442f040219c76013445084d3009a3cf418e85790a5a16ac29e81c7036a0d0c18783050606090c010840308a2173c03e862104e10a1e0788f49009a38ec2968f3d07122b340e682ab038903c61ac84d301e238e47228b431c6d03c67a484d301e20d2414340f189a603c4143c28709a62d0c79e40f1848a027c2eb8403092201fc078891f0a0e173a1acc3591c7239141628e3686b316943218ae715ca3cec6058ca3071225741b6833f068612741b884c506b21042321c6430cae07345668f470cc332842f78db28caf0ce41d1834308060114326c4fd09ea123a321c38307123d1c6508db30bde073430dcaf1074201545a384ff06a3123c16843498a46091404f83511a521cd40f840cb981e35040658ca6850f305c6a38caf01963c1a126cd431e0632ac60980cb833a280a003c04d0692032c126861b0816088454f838909a60a1c60480071df5134e1c483931a750a1e0d3853d0c99032e065824d9ea2279c79d40cb8672019421c81db0816186c11080cb049a0a1c53480c112bd0a1e03281db049a186c20584d304420ce403284390c6e2bac4b28275050d186e44b8f44819701940ed83750c361d8c28880cb10d9134e44b8f46869301341a4852d0c86134c0e686571ea21b3477e46578ca2102447c86cd1df5134e026852d0556134c7a88e391dfa071410f8bbf1a79134e02682ab0a5a134c7218f45038a1efc3968d4489a7013429e818d055614b432b81c5041e2abc1c484d28caf035c71741c581da44740e290d88c8701341a48f490c8619360e6864d081219464408f448c9b23e479e46438a5a0aac29e886d031a190c79d8c0b1a7a0e245018ca28c87175c2048f45195a30546a28389060d175e55c8343071234ea1a4c3490bae3d4c2998f3a8baf28ec04e90fb1ede0a0c2e8442988fa10a21a4c1cd0c52175c1a446298c5238e21a4c04d03b60d247a88efd1e7620cc1c48d3d145e044231ac4d5091e13f421945d7809a0ce431a8e3918163cec1c48ca30c2a34f41a1836d067e1814201846706aa03642e085d68c6b0d24314ce43116238da30dc8b11a7518560d383a30e9a03b401986f913710d261a48f6f058a3d121a4c339081222c410783d3069234ea2f5c4dd00a917865de8efc8b53274c5be814c8a072bac110840f04ea245403a43af875e0f820e1c23903860f5a1d6c915005d01e6581895b00f2106404d42e38a060b8c0ad42698b8e4402041c57d0e810036201823916060eb407b8083001a04e454c85c3026a09a4289818901110bf60c68008839703b401d83a1039606bc14d82fd0c6914d619e81328a631be434b803a8827109420c8485077f02341da8337077e104c1d040ab88f602ac24c404d809a))) (q (q (ReplayFast.packedGroup 6 0x3d8c2688cae844304842da8caf0db213441e985110a261dcc7b141ef881a46020bfc1cb043e020c0bf8efe8397020c10f807303823d741d28f3c8383144428984ba834b0a9411c855b0b4e06160d2856681e30e4418340839e9206140788083044201cc10f8309038211e414141c188f22bfc69940839e1a01cc0788eff038219e40418f44838303c40c28073043e3d1c77f81951a7638dc2da8f45194218dc5df8abd133619a43a082171e7e05b413a85150aee157c0f7856513a10616078821f030a072c7888a69039a3d740e0827f8a421b620e0c285038217dc78241cb830a03c47888f471df607040e64185843e03c40c281cb1e323bd423c827f1c62219418f8f1684ff09fc78c41cb830a087c07881cb00e60a24290857d074a1d047834289851211e414a88651eb50a568a28f0485133c1c33c8f6e8397061407881cb08f2087c039827f1c5e0a0e3a085130df509fe13f8329008909fe27e84f506a1072e0c2821f00e603c47838e45032a1d040ad851304ea26b437d41859e1a01cc0788185039615f4125c7411df5072e77d86791e89061610f8073030a16d471b41859e8a38dc0788f470c6e01cc0e58383113e3bea078c21f1e7a03c40c282219e32206c69a418580e60d6c0c2876b1edd061603981750a4a06142068309082a030c13a821703de2d645db8b66830b345c40d8e4481e33cf4078821f14d216e2078cf3d00e6087c10c835b0a4a0614101838301e20e947b740f1968603c2101c525057a01544c140f1881a36ec60b8985042e0f3c25283eb01e1061603982191c7505d62928239095a156a0a0c5290b024584154893904521fbc4e5402185623cb479c80731e5611e40108aff1a7100867968f391e5611e40a08f0b0bc63cdc31b8143018205d40328461087200845a14175825a38d20a1c1a7040614545c0414188f236c40a08ead050a43fc64f414184320d6c71a91451e6d01ce158829300e63c82089cd37180a3c240cc8f1d0722280c64e4097a2861632039c21f1e7a044c04b8073028234fc1a580cd15fe08840e64141843e3cf41a580730226025c69f83910b72033423381cd055614f40c683ac82273cf404b821f00e63c441a58c0d020b34fc1c88b0f136a16bc8be816d06de15948908470812f3c841588073043e025c082852d0fd2044c0e681411dfe1cec29682830d9a13e412382c8828314b43f48283020a11ec49b852d05061b343d686fa822714b43f482ab02821cec14a90db02261b3477f41418a5a1fa449b853d031a0aac2969153038a38ea082c52d0fd23bec366877d1e89025e08282ef012e087c0398283028236b47558f0d09f20f941f58f15001e1c2a0a0c105012e073413f90cd1dfd04160828f2082531c2c4688588820b087c03985250506025c06bc6af11a63cf204bc0730bd2027404b80d715b22b5c6028f091dee06540ad8b13025243dc0a0814305c20aec14440d7812e3c4410f8073020a1cec77f8f5b032a035a082cf3d1dfe1ac418b40979e4230347888db500e6087c1418f3d012e14a439d852500ce16e4233810504962d1c5e0825309f600c42e041058a4a03b42a1911d059e068c082409780e6087c1418f3d030a1494033856f062e01940428a29194a3d547ad8abd02ea242420d8559012e1ee218bcf551c7609440738f5a86070e4457f84670759091629180ed048a12442a1841e80e701cc17cc2b105270104797407380e63c82088c0bf102d01ce088807305070d2c79d40739eba01cc53481cd050619841498a6714c613e41e98acd093211042518347070a0e3489842e3817e3292149c5ef194905fe292872682230ac478d8db100e63ab464f82b11e7217bc796407385263cf4039817f1e520c5c78f847905c63bdc37d83d30a42100c793811110ca38ca171cf1f0c0e32741ce8f2284c7364c4328db882ff3cf4149807306963d7423c8aff1a7e0d2c1718f5d08f20c0c295817f063e11e417c863b0d9a0f4c1318e4285f33c141de8e2f05f2436a181c34b08f20c0c18fc5210df50c0e6528937069611e41ce86fb1ec2144436642e39eba1dac1a542939e7a01cc1588db11e363cb41588f3905263be464f847915be2b6c1b6839d07a60e141c68f310a560dac36691510c760dcc1f38056852711e457f8d39193e032c71a83bd073a3cdc798852b117508be14980ba843f0ac4797407380e608bc181821f05c60c5e78f8f29103634da171c34b1eba11e428f828105c5087e181822f00e6087c177cf09180a3bdc18f8b12843f3d7478882ef18021ac489c8bed043e039c60a42ef869611e418b85210e8e36ac7828a291c5e0a041774317874a0d2a184cd47182e0e440cc8a03195d0c0e117852500e60c0c78f83a51e510c0e117807306960c0c3b58f1886070c5c11742b7896a123a117c073056236c478d8f391e160adc1588f2d1e7245441f58f35050211e41f2822f0eb50bbe1b6856d02b501ce0398f0d1e3a3d1c3a38efa856f3c6c78587471df101ce1588f2b1e1a3c742318f4680c3021403984a100c10ac60238f56853f122425742598b060a9424b80ed223a02cc242894c849b0c4412c4203834e12ec53d8497129e144411980cf22fd011e008804d0c5a011a0aec2a5092e45342ab4047808e3cf400380110b060d6207dc58304720f5c53d80fb00f1011e6da815d0022) (ReplayFast.packedGroup 6 0x22ec2958690812b003430a87630a2221b4018c27520f2405c5758e7a801b00c470380311fd600c4849800d015200c40238095055e0304292835b020e075c0ca819719e211fc14286371482056c1c18559031a26844e7844d0e5106560ca8e8f19e631a40b880bf0a3a1cac85381f90aee2cfc0ac41958a4a156c11c8677034609a4412406f810a01ba04ac52506b6041c833821906b614941018095070642640e78cf102e20db40ca85f102b1073e31b819584320d6c292851d212a317c7438ce90aee02140b884a509561eec1148233032a06340e7872883af081c83840a9801a00c40548f0f1f820a2c7ee40a9801a00c4054834b204502a6018906b0062011c8389015050245ac66e4031801a075c19c8121006209e429280a90456234c1ad8fe71fd214747f28577094a08e40f78e5484570ce409082790a4a1b641ad822b08fa065c1238c91228a3392123c55b031a162a115c35b211e091c1158e84848f14942ad82390cee068c134851d211900c600681d706b602a429282190062091c6ed8dd71bba365c20680c3042e147425285771bb1091e10c835b0a4a091c1d2852500ce080c28d83970a3a0d7a123c21906b6380c6ff8e051b36103464584ab031a1c6c061403183ae003412380311ffa11e410c835b21da080a018c2190a4a0d6c0838e551fc63f9c7f4840d0c6e080c04a8c25072e021406187e7042e0d1421b8b5909fa2f34018848f0a89091e0eb800d0152091c3b5824b06b631cc85e8cfd16321cbc255424b84323a62123c24b06b6086412382030706314c83c907516321cbc5bb424b843239ea123ce85211e08ae2068ce718ba12ac39782da83af003429281d7045637841d28de88457075c006822b1b9e1dac6ee422b83ae003405483c7044f38142008c8a83af003429281d7044e3efc1d28fcc844f075c00680a904430f1c7ef41d7801a075c2929017074a40d20ebc00d01521b9c0ff83c70a02339a054c00d008e3da429283a51e8100360068fd3001a02a4010835b0a46075c6fc875b1bbd075e1ad852303ae04dc0c682210956089a110c137031a12ac66d41d786b6085c11081d6844f1d6c663422186b644e480541d78132404a054c00d209200347e9800d1e5e048405481d7044209e20ebc0a903ae003410c90431ce61c5482a41d7801a02a40eb8df31bee377c2108dea8443065c66a41d78152003479786e7201502a682b800d815200341ad8523029e08840eb8f0f1ba23fcc29d8fc083af0884054800d0a46053c003835b0a4642640eb847f0eb6438c81341d7a02a075c329422181520034291814f06b608840038ffd1fbe089c2998dd6844f14ec7e14221815200340038523029e08841138aab06b61aec1428acd071239b44ea809e844f0d6c0cb8aab1991088683d835b1556220481e400d801a3fac054800d051e001c83390990a66065c676420791de075e0b88cdc801b02a400681d71fbe04ac7fd41d7839a3b22006c0a9000e075c103876f025631c423d8acd0d760f4c1c4833b001a3a8a103ced7040e423c0cb8ce4840f21a483d41d783ae1dbc555812b110240ea0ebced71556136487d901e815302a47f581d7048a02a41108e551cc60b1472e41d78152081c10c8feb03ae08861108fde840f02a402182071fe23fb47f98fc1050e395a103c1d70816081c110c749112e400a103cfe31fce3fa43658fbe83af395473088b11cb9072e20790f3135e01d2054c1b10152001c0e5835b0a4642643ad902283973a1c84b8e0718be33a404284ab05fa43ca0d8c245008502a6054835b0a4609140eb81b1112e441c23c90b683633a6423c875b03960db2054c04303ae02a423c910703620e2474941d79cf62eb41f2910708ce102c2ec8355066e1a4c2ef85c083632abc74b40a98362225c85b404381da010c05482d083970e2473641b19d4a22c475441a9870600da0cbc17111dd00860108f32832b065c1e0410587fa0cda06bc241046204dc3698b2a819f147428d8e9c815318d424784f50089010e27984fd0866010a034c9630c32274a023c0690082011c797408384ce0544067821503ae111a034c0691e9101ce29287fa80d301cc041862d1e7a072c0e68069159a0e4469f40839e923c4406b80730152020c2c081950e8204146004195849601ca054cf11043e02a406b80830e7624dc0ca8ca5157a3d52054cf491e2206a402380730106035c05487ad036214441038221039a01cc115808284433bec33c8e36840f16048b0893904be008c12782df089506a6039808301ae0882054c073043e020c0d88581221e02a411381cc815302a48b082a9042e06a20d8cf4900e6020c10380d71e2201cc04181cd044206c4115c5810e8213e41238276836306c477d42218e1616043a08936802b1a7400a40d781ae01cc041821f0a4a160488782b281af020c10f85250442035a113c6d91e7908860398083043e149436a8581221e458434e82a9042e02a40d4cf5b02ff103403a87f5228902a671b8e431c62094471e406982fe072c039821f0106073453480c11e7a0884034827f04c61b64288836d07a60e0c201834d0bf600d406c82e3015101a60398221024216d40a586fb0a22144c06981a904ea0a6432285d10c6e23b403482e310d506a60b5816903ee07d40d4822b009d08861108e45044e3dbc290857d064a)) (q (ReplayFast.packedGroup 6 0x40208af316ba0b0422985eb0875001e00380010082402c003800d00021634085902e800f045400380f901961d8c288886d04ea032c89a8e1715d6367a07cc001020e1d8c284823f0d5203e41618515165d05065558362822b001c0008141035201043c4905120aa415c185811508061b2c73941a9828200340d480010b123fdc7fd8115071243cc72c41a9801a001c000851d03061b9c70a810b1c25060e85d810b216d05060038001013f14bc30b8575013e145a055c38916ed0036000800d015617b479e40aba02e00040068141000201043e380aa828301042ba80dd07f60c2c23384d5022a10ec22b859f0b36184c315867104be099c09881a71fbe41ec14085f4822b037418584d507f61064333845f01da02341da867c815b03b405940ab80223caa04fc57507f60f7c1fd845f060a09aa006c691000f000402080110405000600680070a5200042929103001a0004292800722ea001c04f800d0002025446882f50b19027e0068001012a001c46887c6812b011c7ab4007856600340008361000e025404f80150f51027e006800106c2001c04a87a90a4a160425282170a4a1b5428d81150a3a120c748840d08890256006800106c2001c010c3c70d21001e0038001001a008400a8083808e3c92010c00d008e3d7c7a08f1304a23d9a003c007031a011c7af8f13157a32a2003c00700021ca4006852503b60dfc18d8067178600dc1cb865d0836027c0d98021008e36dc7b28c111c7e0b1c26140218af206b4311820d0b41001e0008b59042e14940ed8095029e43a43854001801a000400380ad010600843c140838156001e0068001000e020c01081178f123cba041c001000e00340d3853d0c020ac4010851d20ee22048594021834e14b443682a103060084884823f0a262ccc31089410b3a020c09840078002003429688bb000e045c82d851b1e6d045e006852d11761e6c15840078002081c0068409034e14b40b38b33124e240401b4001800202b40068117000e06a43c14117815600060038001043e003408b81a90f11045e1038001800e087c006811703520d6c28e87c721660e245668141000106a6294835b224a16042b5800f0c420c6c37e859d03d2020c2e14117843e185c003821f022e146c0e48690822f00342b581a3128a255c00081d503522b343484007800e148c0068579221e06c2003c0072046001c08b8fea83df27e44fe8698822f001c05681b10f0600340f781168363001c055c6030159001e0d8900b036208ac003823101560034009823d207640e44ac8de6847b0e2454f851d072a39ba055c00d0a52037c0f786010d3e04ac13a8fcb0156333a118c1b1202d08ae0d887a9000f001c78d41b1801a08ac30081b11e5e2aac7e9422b84560034009800d036208ac10181ef0f1108ae0d882078f0a080e0238f3283af07fc4c780988363001c0d881d7001a18045558589001a180455587db00f5075e0d8800d0026075c0d880070406147416488b12165080e00681ef8c42003c2b98529066a0c5445c886706ba074c0c083c5061e0a5c2aa41d78362075c009800c83af06c4003800d0f8e1ddc83c41b18e16001c00681b1022e1a44122851b0393075c3d141b1800e003408b800703621e6c006825121f6119c28183a31d2106c6348800682df15341c3858882a3011c7a64147808e3da20a1c4090816325a096c51b19fd03de28d8d0281c3073477740ad800e3cb204ac09501da14d2054c4d700a9025609b854905fe14d2010c26f04ca04c2006c00d0062008430380a9012a406c81e9037204e0e746664095815200340188021012a0d2c8354095815200340188021012a03841e380ad1bfd0386018823d1e8102a6054800d0062008402386070f5102a6023800d0062008404a80a9084d02b600680310042069c0708b5881530f1c0544095801a00c417280208063069c0a1812d00621444289886d02ce2ccc14c82b903a20224114843f026100c60968143034e1aa48bf865d046607240a380890a2a0a340fa82d502c500860068021012a00c4083860d02de183407b877a806300340568095006205446f98da11b4e1aec6ff4151836200840a8852301ed06c68078e6d20361aec766415182a2418443c91451ce905460a881958a761dba0a8ceef1d4a1aec84440ad801a025401081070c1a053c05687a70c1a1dec07b8ded1c1e14cc6fd40ad801a0254083860d029e187c0108031015a03dc6f98e1f10d2387207bc6a901c3085c04c4095812a424c04a800d0042038445d852b0c0503860d8809520ce412484b89e71d0d025600680310042025445d852b0f4502560d88031012a41d485a87151d2500860038020812b42dc018c047001a025407b81cd00620384083c1a70a2209c2070c6a9042e183428d888101c2403207bc0470062069c07b81070482148c11882b922fe07540a841078a360654083875c81ef00c430f851b01ee065686288b120b900c60e6907b03de00c445d852b0a3641142378e7c8063146c0ca8031118907be83d861f039a146c07b8195a10210a480c4095808e003404a8615032a22ec295851b0f0a075e44b8e90832b02540ca800d0c2a1d8c288886d04ea105482a88971d2d06560068047032a22ec29581cf8a3642c20cac00d012a18543b18107912a415c4f38e98812b011c00680950153) (ReplayFast.packedGroup 6 0x4dc10b80991c3102d60068019016a148c2a08690816b41e410790748033172c0028019001a1f1c28e8e15071607fc1b686ed08ce100c0f183dd04ea0f9434a40198032172a024cceb007e318200cc51d00320034002833920ee0e2c1b4836d06de119c28d805102261bb41aa844304ea0a042628337017202ec0a282df162a036431e802b005e04340aa8049120d006628e8005001a006409e816f0a36031429587c7071601441b6835508ce261c1b78337062a02d406c86050a9905be7f78fe501fa401a062c0c520fe03f4861413d98b2319464180fd87162d0a00cc13d0032004c07e8fef1fca143480240198a36152c83f8d010a7a0aac1c5836d031a006209ecc5918ca30b437688a10812320207ec53d055606340788a0319c60c0c68240f187260e2c84240c5a0da33bc84e838b121100160028ecb000a003406280f11abe03f46b0810b1ac903f64408d6481e300143ef40c5800a003407880fd018a40ba07ed017027a408a078c7c9000b03c469780f1000a00345558d5301fa35540b78d0d0a7635720b7c7551ab103f66a988811ab103c6002800d005a03c407e8aab030605bc3fe86808307060c3aa86410de9060e0628fe281fb0034002802d01e22aac07e802c82df3fa429d8dce81fb3f7c07e87d31fd903f6594858709622ae44408aff0b5e110c1d58b2708ea11b435c8dd1225e07fc1f690f5197d03c6006802d000a05ba062c705157102f61c981990cd2083c54f856304f600ba041d06b00fa428a016c121029e3b5c1b181cd0ebe0a3c2868d30800b00b4689802d1b4a00b4002800d1bfa01f61c58a40805b0654002c0051c3200146c18005001a00b4291832f112a42dc333820f213100b60ff802d029e147428d81e103c6085c09b818d00fa0e2c4e286be80fb41c4846871f210500b63b787d320f500160028d13000a00b4037c51d0f1635fc3208d72805b00146978005079207fc0f182eb04ea0fac3c5869f1afd0016002806f001a00b403e85131c0e02f420185fd12c6136c21e80fd06222f5c04d407d8a5a0312016c00d00de0ce40ff81e304ea01641a1840300fa0c2c016407d81e21e0a002c601001a020c29180051c2e01f46cf40058a460ce40ff81e304ea0164002833e81e31a7c159402d8f061af43e3400583fe14b40b487ff02da063408f80f1005a00145f940f18d6613244eb8393210d020e037852d0106031628e832b2286383205ec6ed157237fa041c06f0a5a07fc28e832b03c2078c10b8137031a450c8368733213d01be006806f0c02020c13a83c90fa61f1c34f86908107078c0f281ff042e020c2918e17041e384a041c13703e209b404d84f508b21642037c00d00de18043e980831cf5028e2058e968107102c88384eb1572028c0ee8c570e5637fa037c601001a1f4c0f190d700de14b48a182e680df148c0f181ff1b36102c4488ab91c390036037820300de0034041402981e23d02006c00d00de149402380c501e20d2a00cc467007e280c014836501b2006405bc0bd016d03c61d28f68818b01bc0238f4080df01bc805806f1ad20314037800d20ae37bc28e8c45208614ec89a836304ea03c4285905081e3417c0788cd882830a04089caa102b10316062806f2092410c40d9050818b01bc006905680df01bc062804120461dac80b40c5801a40d4037c06f001a118c1e3907a80df146c11083c720e614ac6fe8525226a163c0eb400d818a0034037815302263c92062c0c5001a402a062c0c511a200343d440c5801a1632010c39103321f940b689b4801b00840068f2e804300346b4800d00de008466a400b807e002a010c171136a4142006c00d1a7e008446883c70f850086090851d0a3635c46c3873b01890036037800d181a3d5c0cc8f3d0722280c652400d801a234401040978a4a12b45ac406f80de402c03781290a4a14b404b406f80de025207cc0471b6d01be03781291fa501be03785250a5a450c00640d78a5a037c2b9825680df01bc6b4852d0f1215cc06f82570c02410c82480cd20a101be3c480118a5a15fc06e830b07f6190406f87d70c4a17fc3318168801b0f1c3e3400980120ac40008007001a01bc10d85230a3603e406b81a70c1a1aa410b801101b214d207cce530c1a39aa06bc0ef1f8d01be004800d01ae01bc80c40d7800e148c3ae8fbe80df146c15840119bca01bc61d40098002001c006800901de40ba004c00d00220004003821b1cca332461a8de1010a1474255901d031a0024517830a801b001c006801101ae180407c81410002148c195857b221e1d546eb8fff21c233120a0c0070a460004006832b01f200442bd910f0fa103e600680d70c022aac00840d7800e0034008801300022d741fd851d0a361e3c3aa907e8197146c670400d800e003415880cb0002086c29180f907060e247fb81a701ad03e600083cd000d032e291875b000214740c1400d8562001c00685231fbe1834348400d856241ec1409135044d001e0008041000e00348054007800e032c0068001008203e43208116801b0034003801100021d5408340f9834e1ffc13a852d02ce2ccc0c585d3148e170a065c0010082032c07c900a819703e40658001022b01047e940cb800e03e408a80010196050208ac293000103e600380f900020134083c51d0f46190485940f9801a00043aa80068197)))) (q (q (q (ReplayFast.packedGroup 6 0x66052862d0032172a04cc0111ad900b600a8011005901f6008878a805b01046b44019808202da008c099001a00540088019005a100c55c851d216609f483a4019802a003400c8099017a0e4c55c8403141e0534233851d06da0fec740402d84720f5c0a680b1160500460068015057e003400a801901320044016807d016a031405ece7f0a3a09f475040b58386010428e80b5016f037439e830a816b2104753407d8132004400680150032041c89288d7017a147405b8ab90e0a3a02008c00d002a2f5400c8099005a004405a80c51d4a01f473f40b5802a026400c80b5018a3954085848a816b003400a8099003203ec55c840306161bba008c0b5002201e472e40b5802201e43aa8e548033003400a82bf0132003400a80190806103c0a68467016a1afc84340b588060c2c2078aff0211006600c80988143003415f8014802314b407582a705b2067c0b2817d00220282051c3911fa9026600a800d01320afc0209054813300540209051016a028c00680150082026482b849f1fa503160068bd500f1026600a800d018a026406b40c5814600541b18391016a00342d285b3018a01040db80fb1cf218dc23f89b70e7a14741858e76818b003400a8041018a037c0518015001a02d406280db01c60d8c1998041057e3f62071c04101c6418c0a48fd481c701041c886e10aba3f6a06dc5830082036c53d8497042e08ec0fc8c4d00c237da06dc04106c6036c06fc2bf20c1036e020855d15fe419423389250a4608ec36d814d01ba164a062c06501460054020800d018a035c06d8fd5008237cc0208c4901be085c1eb827522d6335a06fc04100c2261410284030616417a06dc33300822bfc233851d01ba3f5a06bc583054a29ec24b8103129a0a7c05c40c5802a02d40068041014606dc5ea836301b616942d980c500824142062c391118e18dc0209056816b02d400a40b78b06066457f815b08ce09d44e981870c1618442cc8529097102d6020840480f308e403c40a3802a01be0209042809315dc3c14015809200540518d73001a0d6c0378feb212602d400687830aee3a1c2d18668816b02dc0168375066641ba037c06f0c063fac849800d016a3a1c05ec199158a254205ac00d0b02004c323802d22c20aa465886210f05028e0248015001a028c1ad80b51aea35ac6bb8389017a031404c90f31a3903163508d6b1aea0e246bb8339036e00340608a81219e26dc201840f07de2c0c68e40b5801a0d6c05a81c101321c8c341851d214a03c487940b5801a0d6c05a828f2126419c2ae9098816b0a9c4a880b51d0d02f66b58389001a0a9c4a8835b1a3a43cc6bb409983820a9404c40b7816e41ac1ba906e816f0e2c03e90f3215102d600c840f212d028e3018049801a0d6c00a80491b02003463883390032100c0518b0301b233ec85a86eb0c09012600a80b5009235b205ac4090031026611c8135030a04da00ccab90dda41d200ac0151ad2005404c80b51ae6006468f8097042e00341ad8d831b022f8458c876b1a2102d600685250f161c8c2e54099801a1604292910f0f1500fe1ad800c802b00fc00a90572092410c02c8b42807f00341ad8015007e026484b809920ce426484991591fd5026604c9079216a206c85e40998032026483a8e930e2a42da04cc0990ed633f43da8ffc81333f7c3da8cde807f003401f86030a4a1c8c3c1403f8a4a0054006803f0e4614743e3832f103642ca01fc691039e206c3d1402b8a4a00342ad81a50472067c0f887350b4d00660ba800c802b003400a801900561e14821802120a100ae00a878880331e247e982a70a721a7c3c24015801a006400a85810a4a19d200ac153012e085c00685810a4a443c36a80150f3e1604887851b1c2242bc58c8c6a8033149400c91430a5a04a200cc00d0b0214948878616801b003400282b0802f102c2048e82800b005c6b1800d002e001400c803f005609f404c902307162d0c81a409980261ebc81780211f8500fe00b90168057005c3d440198b1a005e01580170032003401f8051821635f201fc02b002e0064006803f00a2044c1408d8280a31e2c6ab852b01be01246bb8d91058a3632024c0491ae500fe0068017005600fc009806f1b0201264588d7c807f005c3c5402b9ada005e00c800d002e09f4015402f8716038a015c019002e00341858403157241d200bc019000a0034015802f0092146c1c5809d06d20db408980510dda119c24e82750502110c1d584c509021adc35a86a503de0dec0b8803f0c0a005c06c80b680930124089827507160db437683cb08f2119c70c81ff0d290126286838b06da119c1b4836f017a012428d8a9f0dda100c2b98e9b024a4302024d167117209d4425402f801a00ac00c9067017a146c0898281211241f4007801307ca197c85a402b8a36003400c8005005600bc1c58099184e37440248cbe81330e2c376840316862a7c55780991ff615c400981251cc502666158dd5198601260ff8210805f3f7c015c00d0032001404c80b507160144376836d06aa110c262846706d20eac24e838b06d20dbc28d833707fe08bc06c802b005e04340de8049031a14ac0b5827503c607940fd81fd03fe0ba453c869a816b419c04cc00d0032001405a838b06d20dbc1b6847908ce1bb4204805106aa0cdc06b83ff112a08bc06c802f031a) (ReplayFast.packedGroup 6 0x141588ef88287160c24b8323030d04a60948095024a172c09ec0410616037426a8137082e041c24a8eaf0d01041e18583fb0aea02941528106826f0c2c1fd85750fae199c16f8a7b054a165a094c1db001a353405b8d56824b00340848d4c8247048c000821b000d048e10c800c821f138485e40c9819205ac1b381f4821b043c1f040af8afe02bc1ef410b80c60ac2084c063012904162f480188207360c0a380ef03d642da077c13f18e5034628e8c82815703141e940199e5e018c82b40058156034400285230d52000400c8041034e00243c385230cba00042bd83fb061618742df831b0cc903467bf807b01561d5c0f6873b0a3a03442908f95074a3eea068c04106963e3a03dcf9101a21d5c7c2807b04ee392c007864107ca2eb4016407b8a5a09dc3208dc103fe01ec2d582ab0a7a05f40e287a081a33e9c06880ab1f0a03bc01688971c9503467d380ab1f5a3e14162802d085610c2055c0ab000e3dfa055c00701560bd47c840ab800e3eac0038f85000e02ac6e281ff01a20bc40f040d18a363ebc29581ff0a3a3ed47c980d11f3a10243768d4f03c609d40b581c5228e3b0c29d8fb881a314ac7c983fb0aea190418580dd04fa3ee420184671a9e0d043ca835504ea071434040ab800e3e44003851b0a3a02ac08180d104b604140f081e5018607fc13a8dc309ce372a082c389155e012a068c51d01a2040e4f38e4e81a315d41fd830b01ba135421d850508ae115408291630b3e166c295864103f208943b640ab8712001c28e80ab01a22abc7cf40d18a3603440818389021215cc12b8601155e36fc7cd8cb503fe003c1f290f482130e24021880f06d9034628d88b11b7e3e6c0ff852b0dda07840f185ad04ea034469540ab800e146c28e810b03263ec40f1852b04ea05ac3aa818d01563eea081c8b11a9503b67c4800f1f1902f613a81c4816f01b432a809480db01b404a40a9839a326a036c06d0a3a02a409f8b13216615dc05b40a98e8633da036cbdd02e243dc636401d803a01b408c809480db1e6404a401d803a1954790801d803a040c036821e8137146c63a4087813602f2036c06d19aa021c2bb8788810f028405b406d81da018c0438c8d02e2385c03685130aee02a40a788ef110a43ea054c743015101b6204806d00c60f4c05b80c50dbd01b60318043024212ac8b580b704ea01b4091817e810f03b403180870a2615dc3a1851d021205c4054814f11de423409590ca8153018c02180a88213338c68386591a11021e076806302421d04084808702e212ac8b580b7230e06440918275027e07dc0fa820904160434092840914be197c1e983430b620e9c24d83e7098e03144014125990a316c3368bfe821b010c54a87a4810f021c67d840907a633f4062c4790189021e021814306860e0c086808719222e1464c410d99ca342c3a48c968213153405b813f055903b63c185772092018c0848043021a04fc076410d97b631445f38c690cda2fe2084cc5f212e3a1c5278e068207087c2be81210e821c44093821703ee09d48b58cf681db1d0467680b7a2d6224c09340a980c6147475090c90e92421200ec10301da02dc1fd80a906c600740318666803b36bc64e8f1d0cda00740078f28815315d405490332016042473440b781da040c05b4109844645dc0e540b7843e054c03181210616037426a83fb0aea199c29380b708be1f5c28b853f0c720cdc1dd82f3074210ea076c58d02060424076858302a613bc10b810d037636d41b18f3d194a19b47ae410d855a3032076c0ed0b0602a4156870d0f1214741648a4f1c2903b62c1810d01530ebc07680a9090a17f41ea831c821b30347978e3b0592293c6da410980c6087a081c1030212195410f41098af61d041fd830b126233dc201821f22d609d41eb821708c9040e10f8103021205c428e90f72071040e2bd8741043e14746828c7b02e204fc08141098e863332083c57b07ae061c2df820b17b2166a038c931085601c422d815e820705644ed812681f7119c560401d9b5e3c7400e8f2281e33a641408e5881d70e9422740e387120d5a070c29d046a448a06fc4f309b625c405c40db854a05a205cc2a50171035e16884fd0089031623e8ed6817b436c076911a816f14bc20340b5843a2612050c13f188902661938ce2812f07345fe407d827e314a03cc1f316ca07d2039c1cd1dd1012e0ed804a80cb073c7ae40518c020382023c0410b5100fe2948866805b00047cc402b808218ca014c571045900663ae800c801300240064007800e0032000c001001900562be84ba801b005401f800c802b004417c400d801a004410f400d8022003400c8014801b00340158174802b005404b4019801a14940088073008e00a40a84015842e011c0a880f9182238fc58c8f668023028400c800d002a00440288065005a01f46b68153013201e4691851d0216349203cc5830e0608e427680790a220f5c0c480b113a603745608859042a154404fc32115f5026600a801900ca054c04f407d805a01940288011002a03141b18d231a3614cc6934051802200540168d6d0a3a01446c789e71b15019600a80110ee1006600880651aae004400680150b0603ec00c406580ca00446ab8011001a005407d878c80cb004400a804100fa02640328d511ab6279c6ac4065801a00542c180650022)) (q (ReplayFast.packedGroup 6 0x9e40028f9108f602ce49b8277016314ac2bb80c906220c84104826904ca292c2cf40a3812a001449b81c10e4609da049c0610059008615281c1004244740568397056d023e12680c8811b00040a240858212040a040c06301dd01ee007869e80ef00340ae4075823a02da02ac7e31c4100fe0018c80807b000c616403580823e12012c00309c5008e42c808f13a50086020825300aa0d3c1a983c30101006e1c1801b02ae00f4012818d006e3532007c0350a3a003c01a8023002604247c8803f05ea008403a8f8300f603b47b8403f8046004c0848f7e806b042401180131dfd0086085800f0046004c294833904ee149c8a1400f8046004c00781091a9a02547c88fa7000a09dc0108f74801f1cec0118013001e087c0318f84801f0ac40318023002601dc0078335117200fc0e983b704ba00d401b800501e606ba03bc02300260ac4031827680eb008c009810900c1004e00980068047008c1808000804724e48b0825f0a520aa42c0910f0fde008c2e2860880c309dc001c08500ea01840498003011a3df2001c07706de000c06e4093810a018402080092015021603b836f0616100c03a857507f6024c04280a315ea0dac7c88e551b9e02d461240a3810a024c03b836f00ea0fec49880dd08ce02541b58f910fc63f9a042c085050201dc2ba83fb01f61e52049c08500ea018402080091fa60a041498041226a45ac6444077861601d4030808507f6010406e833709aa024c004800d00ee077c8a482f3006e063410f80a30d463f4a051cfbd0956331a049c30b07f60cdc1aa80dd08ce100c03a8061010a15d402080a3012602dc7e140a38f2a0a041a08fd280ef0c2c1fd833708aa037426a807681270d047bd408d816e3efa03ac075011a01840208007028901d609080a3012615d41fd83df084a037404680850bd21f5c072807517b20b4c16e80ad0659024e04680410125028e09080a3011a02142f48666814702342ba83fb0082077c06e83df09aa10ec2828455066e0e04049c5270e3d0236030857507f6010404986ab03be12241ef8403082e087c04680a30e3e14ac1be85bb000a0cdc2cf835502f607e40b683410142047a051c3fb0082087c2ba893100c202c48a785a1041a45b416680a281630fec04285e90082087c355893100c22f6416982dd0147058c0c680050146454c3cf40a38082087c03087a8812702142f483db0d020c2c211833100ed021e16a82cd065901de04285e907f6010406e874b092501d604285e909660372030c0850bd2018403a8107012501d603080e90412082c1fd8a0f010a17a42ba87d708be18c417d813680c30fec507806106b60214074820b0aea024c4e984d50082048c21d85050732003486a844b0b8e068c01d80b107ae085c20180751d26030c74b407587f6283c20189d301d201841ad857504160104049812309aa10ec00690d50896171c0d18505073200ec06c80b107ae085c03a406183b602cc049806101d2082410583fb141e09f409480770832021a03bc06100ee0fec4e9809303be283c26a80f5082e02341be833706aa028a07ac0e904160fec4e98a0f09aa02142f4857500821f5c293843b0a2e0eec25e833681673e4405b8fde8147283c201834080ef0fec074820b141e02142f4857517b2166c05187d680c30fec074820b141e02142f48575012601dc0308bd90b36028e2dd852f0a2d024e1fd89d3141e135404285e90082199c340849507b63aba030c04103b603d404983fb13a603a410590d503f2119c50784d5010a17a42ba81df0896171c03b8931082e0234082837d0ad2144419b8061042e0f5c36d8275016216541da80a30aa501860ed80411fa602dc60c80611c8d01de1fd89d301d2082c86a85750896283c09283d7131601dc059412587f6283c2ba87d70c26274c233808504ea17d2082c5750a2e03a41fd89d30416435422585c703be01040ed80f508ce283c26a85271262105c2e4808d07ae0df42b4827512de0cdc2a783b5014705b4094836d02b2028a07acf91016e3f3a074c3fb141e15d42cf897908ae09942df85e4812701046f783fb141e100c6fe90cf1c2502162ba83fb008203a404280f501ba0f7c23384d5001a0414003873d087614141dd8457066e024c0fc84bf0732112c2e381a3006e1a9c2e18217024a050c09e8e18828731fc8718c5c827b03a407a808507f60414003857507be037426a80410876115c04981f9001a1cf41dd8337097e112c2e385050732068c01b86a70b86085c0308e98824b01046fc8e7900c2313a082c041057e002482b40f5810a03a41fd89310246199a042c0851f5a03a6042864107f62d7402083c901d204943bc800d1f2209f40a140e98c820fec5ae857500820f2406e83df0e0e1de4243810501d20bcc2ee8037126203d47c8813d02873e1c6598dbd21c23be2082c3fb066e1c1c320837901ba0e6c01b8b5d090e177449880f506de119c1b58f9081eb001c0d1856a810b15d41fd80f500c604141ef813d066e0dbc0428f3c827b100c1aa8340820b0104082410f87ae29ec13a90ff06c503d66398f5d01ea02dc81a8ffd028604f410482fb039d03d609f83fb021e24c4093821d1d31021657a836a80bf021402f40ed81da45ac65940ed9f5209d41408f8d01da459c1f291788177122407a80ba82931a340b982ca828b) (ReplayFast.packedGroup 6 0x310c63383890a6643cc3bc804317e1004e0018c50802300440098015186a310462b862d18ba3024246851b0a3a2fbc62a80b318b100560088013002a008c32c8c0500c630fa011c023056222c404d40238c5a14ac32c812b003a024406882b0803b0484293814e802b004400980151866301c62784790a3a312c05886d6802b18b40318c04802702dc00980631805004e05b8c23186219646124011816e30f46178c5b0c5a321423c8c150a3a3204058813a801b00147ba40098002000e0018024800f00446a640038006001c00682bf01d201b47d480f5001100360038023001a08e4017400d800e008c1e4802f0452003400980070b06462400e40138ef2002400a804d002603cc3e38533065d00360038023005e08a410a831b001a004c42c82d5133a002400a804d01d200ac30e402f800e160c009801512f2062422e86f1003a027c019400d8082001c01180e90012004c00a8a0f13a62ee406a85f90e7a1354006804d073200bc00e832104c208a4139818100661bc2017c31b00a600dc015c18d0a3a12ac6718d071a0a279c64a4023800e03a40368276801300240208015000e01b47e94009806a0024011827900de001c0c3801304ea0104001821f005645ac0df402b802a01047ed8cbd0cb63732011c0070082008c1058116804700d40018009000e0afc0098015004600ec88f800d171a060401881a30626074c4ab802f173600e4216802a807700cc87882148067004c0038023133a0c8410a4031801a04cc87880ee8013001c2c18013002a00240188321063208a413481810de225e4011899c8063001c2c1801d2312082c0208116803b001c2c1800d0432002415f8041011203bc00e8187006200ec019802b03a2122419e81330a220bdc1cc4031854625bc023401d800e003400e8219057e004c0f380bb006204cc288803d006e07440ec800313a100f60038013008226ec1cc80d5076618fc5074031800e003400e82bf03ce02ec2c1821900120054020911f0a6e075401b8399000e004c02080d50766283c42c8552803b086415f83d70b86075419e803712de00aa004c29b0061001e00380950006002400e8277000600f408c85ca807b005402082ec803b03b40048007012a000c00a8061020604643ea8003002a0e2c3f183cd0619002600380150006025400480f904ed00260038095002600fc004801d007a001c030403d80061f8c04681e30a3a0a04865401d800608040ff80551f5100260098070800f02540018041000e002410d803f09e1004e020821f003a004c034401d8afe443c001807900be00f4035832107ea076c00180150082162400e827680d7010410f851d0082087c031857f221e000c03c805f007a097c8a6827504c200547d48131031a056c7fc406980c6018202fc5290522189c0c4806b0c121714325403d800601e41e4800f0ef215fc8878041042a02240c3897904ea02bc20185c901c20034276812f043e035407d84f5090e04341f280690a3a00f470090cf1c3500f600a80e322d602fc01e805f1cbd01a600180410a3a39dc6fa8069189503ee02080d5008e0e6429840d589ee0352057c57f221e000c4b180af07e20df42b48b9a81c315fc88780410a4d01e62bf830f062244940708237042a01e207cc0b7116903d600a851d009903ce28e80032165023601f8063002a01c4046851d00790236001801509c20c3201fc1db011a002401f40e399c6038c68240ef834606ac044403f85f202340ed80070a4600fc09c8135042e1c9201fc00303b601040dc803f000601040df8171023d03a600180150b11023600180f904ee046c04a403f802a0452017c2a301fd0056001803f0b0603cc00280ef002a0be403180e9079200bc7538ea10a661de405280f4805f00fc017812905f202342c180f3000a03bc03180e9079209643bc80e318f64324682813f08fe022c087408d81e63852017c0e9007e160c01780ee807f00fc2ba80e901de00bc046403f800a03b407480ef011a0e2c07d80f30d9a0f3401f8e20811b0234081c0f3000635fa046c08d01f7145429580f301de0be407480030a36038c85f408d81f603b400282f900c601c4046803f81e6001417c81030d9a00fa081c005226a11cc8ca40fb802a03e617c80030e1903d600a82f90006033a079c51d05f1005600a80ef808203ba00ac00309c603cc07c80030b1a0be428e800500c603a41e4852b002a42cc07a832e81f3001408d82f881eb14cc3bc40f3800a0be428e80410006385485c8789149e31ba077c003022d03b6001858c81d3000c2db40e58a56032206ecbb70369036640290ff1925020662f808117ba133c5fd4093812637f2051d1570c92100c0b089ad07a5024e0468e0701f21e7407c851d1c26024c0518de308f22bfc70a80b11a2502ce2bb808f8a56023a051c0f90a36028c709809308f20bd405990e31bed02ce00280f901460bd470988b11be214ac366409381260012051ce130146036416280b281b303e428e80f9018737bc70a81ed0f3902ce0468e068147001407c809380c63862046c0030c9e03e2018c23303ed0016046800d006200040208005043d0236049806101460ce4046409381263e443168fad08f202cc6a68f91012618b47d680fd014502d60e68ec281473e440518279012602d46a680cd1f4d02d604a80930146))) (q (q (ReplayFast.packedGroup 6 0x2a00dc4f70382148400d8701080602ac049862d028e18b4032802120f5006e00281c10a26024c04a8085003e00aa00cc00d0002004400c8093003602542958f4f00460086002862d00420cbc63990bd14aa15dc0478e988043000c28e80050c5a14ac01286450242052c23c80b1217242cc63788650c6e04fc38688ed00420302011c52b0c5a1f1c83d8091018a02c200dc003001a000400880190c5a006c2da8021012a1a4431680650f56024c28d807309c615dc2678275004e0e9200dc00d0002004404a86910c5a019423c879f228a0e94290879a8033001404280950036008c01483a5003100a62898029004f009c0fa4029800a0214049851309ea09d4014842f005a07cc26f807e805b09d401680948047006c0498005012a0e7c00f80230a2600ae01581f503e609d4016c2170006049c09f808080530314014876e80570314049862d004e09d4287876f0052262420e402981b2133c64340278a2614440b4816b229a2edc0274023818a213c1a9401f82022d8414c860f02d614540fb401b800a048415281c10016006c043839f0f4a0d4c58e8a7b0a2a036c5c081c701b9006e0028121054a002c04380df0f4900666b68c530efe41d2008c00100221de400c800300920542008c0010006054400885770035004600181510022006e00187828023000c008815118be000c002813f024e180c10b852b0192082488040158006419a008c003000a35cc001801f010a424c001855d20cd003600180010c5a004c00680110aee005400d8779004e008c83385332131009e0018d6b1aea14cc6bc40238006020a00dc5770033029400182b2802b025400a8d6d012a0054009801900b22b3200cc0950ede029428d8d85112e22c469086ff1b110056009862d002a0e2c3e980fd0dda2a7c02884090a36029474f86ff2189005600280130c5a005476b80a514f6085c00c8bbf2111006600280270a3641f41bb8e7d033a2ddc37f9080802b004c00a847d08de21a483c8e7b0126016c13a90ff19bd0056316907a802316dc0088001001a0254009862d0a3a0fe400c80150edd006600183f9012a147403b857d18ca14346404011800200340098011000a0254316851d07f200543b780770a2a2e040c69194802b000c1c58acd0d7e11fc85340118026001404a851d07f20264842400d802600040068011002a14ac15887bd00060054158852b0a2200640a7878f11021f3a00cc003002a0ac42958515054a125c8a6821505ae1e3c3e780ad112e033a00ac005002a2e040c6919505610056001862d002a006479d8f431b6629a436440198f8e005600a82b10c9e1dbc002847f0a6646540c6816b0a3a09d487f8d04802b000c31680151eda36ec53486c91ea50056316832e8023004c31680930022006c00a802319cd00560128013000a0ac409f80150c5a00a40d085db003202a2014c08b04d1008e00180930022008c66e402585320ea2011c005056204fc00a80c501621a4200dc005056204fc00a8093002218b4288852b029e032c00cc2b1003214cc096401981ee0ac200ac57700320012008c0050aee0ac409f801f0c5a0044288852b002a053c00cc08b14f500562bb80bf024e146c10b910103ee07e413a811f00ba43fc053817702f2132c1d885f3178900461588005027e049c8ca8217031a44040cd8166801b00040ed8011000615f4009800d014a025c6298c5f110231b2006c013001a000c31682b10a36318463c82c518e900363db8c08801700140909165092e183c28a80db09d22e02000cf110006000400380631ffa000c00080070032002c031800d16521c647ef8cc11ba62cb47e18c29168645445c284490a7607fc3f1913503c2259c8ca83e907ce13341b88ec701e2085c0c6864900ad002e00a801b00060004003801916521c647ef8cc1165a30a46ab8b4322a21124005838f031d006e0018001000e018c7fe400d80060004003801900c63ff47fb800d00260b147ef400d8b1215dc00c800d1fbd00660018fea802b000c000800700c63f7c7f58ffd01fa355a006c0030002001c38c80631ffa3fdc23c8127074a085c49687370bed001e00380190019003e001861a800f3e440038013004a146c002800f002a3ddc65c81491f66102400d4015800e004c0128f910046220416280148047001401280070026003c7c88fb719763de4204817100370d0c1e983650035003e0128f91000e004c65b800d1f4e225c725919b00b5001e65b8dc1126e000c0128339004614747d48fa7000e3eb4007807b049202d2003cf91001a0ce42f4819704f2206c0038b85080600a4725840d063e3eaa014c003008a193406b40239f2211ec23c802304f10096001802c8047003c7d640199efe146c5558113016a0a047d6800f1f49004e001801300023e12009c013043e02dc01182810031008e8b58cd480273f4c00980050046414400c9043103635a2009c013000a024c011809501421e1400c852b19aa049c2f7821d0ede44d405e8e728027402c04a800503b6048400980230b4a15f408b8785208641443918029014a1d1407280cd1ad1008e00190488027149c80581170e461e12008c003002600440008c211832000c0008f911162307a00acfad001e02d2009c0030022002460d4011800602dc0088c270006004461b8003002618b4631800318d2) (ReplayFast.packedGroup 4 0xc002806321262e4c5c78ce921320e241b6833f068616144ae84c508d6110c1b88410801f000c0008095001a003c008834b0a3a41b428d81ed20d1004600180010016003c04a800d002207b43bd4011800602540058781001f003c000801b012a0034008800500fa005c23b88dd04862f24063401b800200140068521029e002c04a80e7001e01f400b851d0425005e4b38e7a801f000400680950a42147428d80ea801b002c007800d2065003e00b8001000a0254031801b002600340078023003e388c07e8d148047385c0ff8c5b004344d413a801c803f07fc0028063226a09d400e8c8501fa2f8a00ec005027e46542a3811e802f000c0008005012a018c00d8013001a003c00e804301260014031801702363a8c1628ea8802f005c62d86e3130a3a0a00dc095001a0bd483c400f8006003400580011dba40ac7a8800f05ea41ba007c003000a3d4403181210026319c09f8127009633c400780431aed003e001832721410036006800f0033000c0059022801f00040028095001a13840018c5e801b003404a800b056a002c000800500c600640088479205e2bfc4328d631cd243b40074019801640d2008c00b202d003604a80010fc60012005c003001a0004002862d0022006427f84f7091e006c033916f010a100c05580b9129a)) (q (ReplayFast.packedGroup 3 0x2c00085bd0009002e0068003001e0002001c09500060054000800d0016024c81690e11995005600587d88007000c0068011013a0004002852b01a6018c060800b09b20484049814b0fe2044466540118006002c811800302a2000c000800502124264000800d001f14ec049400d812a0004002800d0032003c0098063001640d480b82c5205d0036000800d001e02543b7801102360012008c01300220054002809303fe018c89a81e104ea085c00e801717ea2fdc1628bee802f028c0e24015812607fc0108be08023001404981ff00c644d413a801d18e603f4629400d802a0254000800d012607fc00780130b4a) (q (ReplayFast.packedGroup 2 0x7fc03a8bdf0002001400182550129001e0848002800b000c05b8000800700240038094800302540008003001a002c00980050a3a003c17a853b01850016005801300020014031907b0002000c17a85210a3a146c227400b80020014031801100060034456800b001e23e4566833b18e604fc4c98e98801f) (ReplayFast.packedGroup 1 0x12a001400081410012000404a8003000e01d45f54009800a000c0008095000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30214 : (runProg 6 (evenMask 217) (s30214,get4 s30214 0) p30214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h101 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s30214 := ⟨⟨⟨⟨⟨⟨Z158,Z5067,Z7679,Z158⟩,⟨Z1316,(R (R (R Z6007 u52 52) u68 68) u116 116),Z1316,Z1316⟩,⟨(R Z2185 u74 74),(R (R Z6793 u68 68) u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3146,(R (R Z7269 u74 74) u101 101),Z3146,Z3146⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5211,(R Z7810 u101 101),(R (R Z564 u67 67) u73 73)⟩,⟨Z1484,(R Z6224 u74 74),Z1484,Z1484⟩,⟨Z2318,(R Z6881 u68 68),Z2318,Z2318⟩,⟨Z3462,(R Z7374 u101 101),Z3462,Z3462⟩⟩,⟨⟨Z774,Z5476,Z774,Z774⟩,⟨(R u96 Z1605 96),Z6406,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R Z7028 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4741,(R Z7496 u82 82),Z4741,Z4741⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5733,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z6616 u101 101) u119 119),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u113 Z2937 113),(R (R Z7161 u52 52) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4912,(R Z7584 u119 119),Z4912,Z4912⟩⟩⟩,⟨⟨⟨Z308,Z5097,(R Z7711 u101 101),Z308⟩,⟨Z1376,(R Z6074 u70 70),Z1376,Z1376⟩,⟨Z2226,(R Z6816 u68 68),Z2226,Z2226⟩,⟨Z3189,(R Z7290 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z622,Z5254,(R Z7828 u119 119),Z622⟩,⟨Z1507,Z6290,Z1507,Z1507⟩,⟨(R u48 Z2352 48),(R (R (R Z6951 u70 70) u82 82) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3656,(R Z7392 u119 119),Z3656,Z3656⟩⟩,⟨⟨Z936,Z5531,Z936,Z936⟩,⟨(R u96 Z1652 96),Z6458,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2615 113),Z7063,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4761,(R (R (R Z7516 u52 52) u82 82) u116 116),Z4761,Z4761⟩⟩,⟨⟨Z1177,Z5813,Z1177,Z1177⟩,⟨(R Z2028 u119 119),Z6650,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2997 u114 114),(R (R Z7184 u74 74) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4933,Z7616,Z4933,Z4933⟩⟩⟩,⟨⟨⟨Z360,Z5139,(R Z7769 u101 101),Z360⟩,⟨Z1404,Z6128,Z1404,Z1404⟩,⟨(R u48 Z2243 48),(R (R Z6848 u68 68) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3250,(R Z7317 u82 82),Z3250,Z3250⟩⟩,⟨⟨Z677,Z5285,(R Z7844 u119 119),Z677⟩,⟨(R u32 Z1530 32),Z6332,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6976 u52 52) u70 70) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3762,(R (R Z7417 u52 52) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z995,Z5597,Z995,Z995⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6498,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2770,(R Z7090 u82 82),Z2770,Z2770⟩,⟨Z4794,(R (R (R Z7542 u82 82) u101 101) u119 119),Z4794,Z4794⟩⟩,⟨⟨(R u32 Z1215 32),Z5842,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z6684,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3041,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3041,Z3041⟩,⟨Z4973,Z7636,Z4973,Z4973⟩⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5181,(R Z7792 u119 119),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),(R Z6174 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R Z6864 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,Z7341,Z3333,Z3333⟩⟩,⟨⟨Z738,Z5355,Z738,Z738⟩,⟨(R u32 Z1573 32),(R (R Z6370 u82 82) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R (R Z7011 u70 70) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3875,(R (R (R Z7475 u52 52) u116 116) u119 119),Z3875,Z3875⟩⟩,⟨⟨Z1083,Z5694,Z1083,Z1083⟩,⟨(R u98 Z1846 98),Z6576,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7121,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4854,(R Z7559 u82 82),Z4854,Z4854⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z5956 u68 68) u70 70),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6742 u52 52) u68 68) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3099 u116 116),(R (R Z7240 u74 74) u101 101),(R Z3099 u116 116),(R Z3099 u116 116)⟩,⟨Z5043,(R Z7662 u101 101),Z5043,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5071,Z7698,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1337,(R Z6026 u68 68),Z1337,Z1337⟩,⟨Z2203,(R (R (R Z6798 u68 68) u82 82) u101 101),Z2203,Z2203⟩,⟨Z3153,(R Z7273 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z569,Z5223,(R (R Z7814 u101 101) u119 119),Z569⟩,⟨Z1489,Z6242,Z1489,Z1489⟩,⟨Z2334,(R (R Z6908 u70 70) u74 74),Z2334,Z2334⟩,⟨Z3510,(R Z7379 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5487,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),(R Z6418 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R Z7035 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4745,(R Z7501 u82 82),Z4745,Z4745⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5743,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1989,(R Z6624 u101 101),Z1989,Z1989⟩,⟨(R u50 Z2957 50),Z7165,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z4919,Z7602,Z4919,Z4919⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5104,Z7715,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1388,(R (R Z6088 u70 70) u119 119),Z1388,Z1388⟩,⟨Z2230,(R (R (R Z6823 u52 52) u68 68) u116 116),Z2230,Z2230⟩,⟨Z3201,Z7300,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5258,Z7832,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1511,Z6302,Z1511,Z1511⟩,⟨(R u48 Z2362 48),(R (R (R Z6955 u70 70) u82 82) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3708,Z7397,Z3708,Z3708⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5559,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),(R (R Z6469 u52 52) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2712 113),Z7073,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4769,(R Z7521 u82 82),Z4769,Z4769⟩⟩,⟨⟨Z1188,Z5824,Z1188,Z1188⟩,⟨(R u48 Z2039 48),(R (R (R Z6660 u52 52) u116 116) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z7200 u74 74),Z3006,Z3006⟩,⟨Z4940,(R (R Z7620 u52 52) u116 116),Z4940,Z4940⟩⟩⟩,⟨⟨⟨Z379,Z5144,(R (R Z7776 u52 52) u116 116),Z379⟩,⟨Z1408,Z6142,Z1408,Z1408⟩,⟨(R u48 Z2254 48),(R (R Z6852 u68 68) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3261 u119 119),Z7325,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z681,Z5293,(R Z7850 u119 119),Z681⟩,⟨(R u32 Z1534 32),Z6340,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R (R Z6984 u70 70) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3829,(R Z7430 u119 119),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5646,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1799,Z6506,Z1799,Z1799⟩,⟨Z2780,(R Z7099 u101 101),Z2780,Z2780⟩,⟨Z4812,(R (R (R Z7546 u52 52) u82 82) u116 116),Z4812,Z4812⟩⟩,⟨⟨(R u96 Z1232 96),Z5856,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z6692 u119 119),Z2083,Z2083⟩,⟨Z3045,(R Z7225 u74 74),Z3045,Z3045⟩,⟨Z4994,Z7640,Z4994,Z4994⟩⟩⟩,⟨⟨⟨Z519,Z5185,(R Z7798 u101 101),Z519⟩,⟨(R u96 Z1451 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2300,(R Z6868 u68 68),Z2300,Z2300⟩,⟨Z3394,(R (R Z7347 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z748,Z5406,Z748,Z748⟩,⟨(R u32 Z1577 32),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7016 u52 52) u70 70) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3879,(R Z7479 u119 119),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5699,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6586 u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2882,(R (R Z7139 u52 52) u116 116),Z2882,Z2882⟩,⟨Z4878,(R (R Z7563 u82 82) u119 119),Z4878,Z4878⟩⟩,⟨⟨Z1284,(R Z5966 u68 68),Z1284,Z1284⟩,⟨Z2143,(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),Z2143,Z2143⟩,⟨Z3105,(R Z7247 u74 74),Z3105,Z3105⟩,⟨Z5053,(R Z7666 u101 101),Z5053,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z5078,Z7702,Z262⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z6038 u70 70),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2212,(R (R (R Z6802 u68 68) u82 82) u119 119),Z2212,Z2212⟩,⟨Z3157,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z590,Z5230,(R (R Z7818 u52 52) u116 116),Z590⟩,⟨Z1499,Z6260,Z1499,Z1499⟩,⟨(R Z2343 u101 101),(R (R Z6924 u70 70) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3614,(R (R Z7383 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5505,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),(R (R Z6426 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2511 113),(R (R Z7045 u74 74) u101 101),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4750,(R (R (R Z7506 u52 52) u82 82) u116 116),Z4750,Z4750⟩⟩,⟨⟨Z1159,Z5749,Z1159,Z1159⟩,⟨Z1993,(R (R Z6630 u52 52) u116 116),Z1993,Z1993⟩,⟨Z2978,Z7172,Z2978,Z2978⟩,⟨Z4923,(R (R (R Z7606 u52 52) u101 101) u116 116),Z4923,Z4923⟩⟩⟩,⟨⟨⟨Z346,Z5113,(R (R Z7720 u52 52) u116 116),Z346⟩,⟨Z1395,(R Z6102 u74 74),Z1395,Z1395⟩,⟨Z2235,(R Z6828 u68 68),Z2235,Z2235⟩,⟨Z3208,(R Z7308 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z660,Z5262,(R (R Z7836 u52 52) u116 116),Z660⟩,⟨Z1515,Z6314,Z1515,Z1515⟩,⟨(R u112 Z2376 112),(R Z6959 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3716,(R Z7404 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5564,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z6474,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨Z2734,(R Z7078 u119 119),Z2734,Z2734⟩,⟨Z4775,(R Z7534 u82 82),Z4775,Z4775⟩⟩,⟨⟨(R Z1197 u119 119),Z5828,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2050 48),(R (R Z6666 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7206 u74 74) u82 82),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z4957,Z7624,Z4957,Z4957⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5157,(R (R (R Z7783 u52 52) u116 116) u119 119),(R Z404 u68 68)⟩,⟨Z1412,Z6150,Z1412,Z1412⟩,⟨(R u48 Z2261 48),(R (R Z6856 u68 68) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7330,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z697,Z5303,Z697,Z697⟩,⟨(R u96 Z1548 96),Z6348,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R Z7001 u70 70) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3859,Z7454,Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5661,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6520 u119 119),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R Z2785 u114 114),Z7109,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z4819,(R Z7550 u82 82),Z4819,Z4819⟩⟩,⟨⟨(R u96 Z1241 96),Z5867,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6700 u119 119),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3049,(R Z7231 u74 74),Z3049,Z3049⟩,⟨Z4999,Z7653,Z4999,Z4999⟩⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5193,(R Z7802 u101 101),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),(R Z6190 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2306,(R (R (R Z6872 u52 52) u68 68) u116 116),Z2306,Z2306⟩,⟨Z3434,Z7352,Z3434,Z3434⟩⟩,⟨⟨Z763,Z5417,Z763,Z763⟩,⟨(R u32 Z1581 32),(R Z6384 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R Z7020 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3886,Z7486,Z3886,Z3886⟩⟩,⟨⟨Z1101,Z5704,Z1101,Z1101⟩,⟨Z1928,Z6596,Z1928,Z1928⟩,⟨(R u113 Z2921 113),(R Z7149 u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4900,Z7569,Z4900,Z4900⟩⟩,⟨⟨(R Z1302 u81 81),(R Z5982 u68 68),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2162 u34 34),(R Z6772 u68 68),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3121,(R Z7260 u74 74),Z3121,Z3121⟩,⟨Z5059,Z7671,Z5059,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5088,(R Z7707 u101 101),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1362,(R Z6054 u70 70),Z1362,Z1362⟩,⟨Z2219,(R Z6809 u68 68),Z2219,Z2219⟩,⟨Z3180,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R Z616 u68 68),Z5248,(R (R Z7822 u52 52) u116 116),(R Z616 u68 68)⟩,⟨Z1503,Z6268,Z1503,Z1503⟩,⟨(R Z2347 u101 101),(R Z6931 u70 70),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3618,(R (R Z7387 u52 52) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u50 Z896 50),Z5525,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1648 96),(R Z6436 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7059,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z4755,(R Z7511 u82 82),Z4755,Z4755⟩⟩,⟨⟨Z1164,Z5785,Z1164,Z1164⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z6640 u119 119),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2991,(R Z7179 u74 74),Z2991,Z2991⟩,⟨Z4929,(R (R Z7612 u52 52) u116 116),Z4929,Z4929⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5132,(R Z7727 u119 119),(R Z350 u69 69)⟩,⟨Z1400,Z6118,Z1400,Z1400⟩,⟨Z2239,(R (R (R Z6833 u52 52) u68 68) u116 116),Z2239,Z2239⟩,⟨Z3234,(R Z7313 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5266,(R (R Z7840 u52 52) u116 116),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z6324,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R Z6966 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3758,(R Z7409 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z989,Z5574,Z989,Z989⟩,⟨Z1765,Z6482,Z1765,Z1765⟩,⟨Z2749,(R Z7086 u82 82),Z2749,Z2749⟩,⟨Z4779,(R Z7538 u82 82),Z4779,Z4779⟩⟩,⟨⟨Z1201,Z5833,Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R (R Z7213 u74 74) u82 82),Z3032,Z3032⟩,⟨Z4962,(R Z7629 u119 119),Z4962,Z4962⟩⟩⟩,⟨⟨⟨Z475,Z5171,Z7788,Z475⟩,⟨(R u32 Z1426 32),Z6162,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z6860 u68 68) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7337 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z724,Z5332,Z724,Z724⟩,⟨(R u96 Z1558 96),(R Z6359 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),(R Z7006 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3863,(R (R Z7468 u52 52) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5684,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1827,Z6532,Z1827,Z1827⟩,⟨Z2797,(R Z7114 u119 119),Z2797,Z2797⟩,⟨Z4830,(R (R (R Z7554 u52 52) u82 82) u116 116),Z4830,Z4830⟩⟩,⟨⟨(R u96 Z1247 96),(R Z5879 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,Z6712,Z2121,Z2121⟩,⟨Z3075,(R Z7235 u74 74),Z3075,Z3075⟩,⟨Z5015,Z7658,Z5015,Z5015⟩⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5203,(R (R (R Z7806 u52 52) u101 101) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨Z1476,(R Z6207 u74 74),Z1476,Z1476⟩,⟨Z2312,(R Z6877 u68 68),Z2312,Z2312⟩,⟨Z3452,Z7369,Z3452,Z3452⟩⟩,⟨⟨Z768,Z5453,Z768,Z768⟩,⟨(R u96 Z1601 96),(R Z6398 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4736,(R Z7492 u82 82),Z4736,Z4736⟩⟩,⟨⟨Z1112,Z5726,Z1112,Z1112⟩,⟨Z1948,(R (R (R Z6606 u52 52) u101 101) u116 116),Z1948,Z1948⟩,⟨(R u113 Z2930 113),Z7157,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4906,(R Z7574 u119 119),Z4906,Z4906⟩⟩,⟨⟨Z1307,(R Z6001 u68 68),Z1307,Z1307⟩,⟨Z2168,(R Z6786 u68 68),Z2168,Z2168⟩,⟨Z3133,(R Z7264 u74 74),Z3133,Z3133⟩,⟨Z5063,(R (R Z7675 u52 52) u116 116),Z5063,Z5063⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5068,(R Z7684 u119 119),Z159⟩,⟨Z1317,(R (R (R Z6008 u52 52) u68 68) u116 116),Z1317,Z1317⟩,⟨Z2189,(R (R Z6794 u68 68) u82 82),Z2189,Z2189⟩,⟨Z3147,(R (R Z7270 u74 74) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z565,Z5214,(R Z7811 u101 101),Z565⟩,⟨Z1485,(R Z6226 u74 74),Z1485,Z1485⟩,⟨Z2327,(R Z6882 u68 68),Z2327,Z2327⟩,⟨Z3463,(R Z7375 u101 101),Z3463,Z3463⟩⟩,⟨⟨Z775,Z5480,Z775,Z775⟩,⟨(R u96 Z1606 96),Z6408,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R Z7030 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4742,(R Z7498 u82 82),Z4742,Z4742⟩⟩,⟨⟨(R Z1143 u82 82),Z5738,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1977,(R Z6618 u101 101),Z1977,Z1977⟩,⟨(R u113 Z2939 113),(R (R Z7162 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4914,Z7598,Z4914,Z4914⟩⟩⟩,⟨⟨⟨Z309,Z5100,(R (R Z7712 u52 52) u116 116),Z309⟩,⟨Z1380,(R Z6076 u70 70),Z1380,Z1380⟩,⟨Z2227,(R Z6820 u68 68),Z2227,Z2227⟩,⟨Z3190,(R Z7292 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z628,Z5255,(R Z7829 u119 119),Z628⟩,⟨Z1508,Z6292,Z1508,Z1508⟩,⟨(R u48 Z2359 48),(R (R Z6952 u70 70) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3672,(R Z7393 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z941,Z5537,Z941,Z941⟩,⟨(R u96 Z1653 96),(R Z6462 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2616 113),(R Z7064 u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4763,(R Z7517 u82 82),Z4763,Z4763⟩⟩,⟨⟨Z1180,Z5816,Z1180,Z1180⟩,⟨(R (R Z2029 u101 101) u119 119),Z6652,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R Z2998 u114 114),(R Z7193 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4935,Z7617,Z4935,Z4935⟩⟩⟩,⟨⟨⟨Z366,Z5141,(R (R (R Z7770 u52 52) u101 101) u116 116),Z366⟩,⟨Z1405,Z6134,Z1405,Z1405⟩,⟨(R u48 Z2247 48),(R Z6849 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3258 u119 119),(R Z7318 u82 82),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z678,Z5286,Z7847,Z678⟩,⟨(R u32 Z1531 32),(R Z6334 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R Z6977 u70 70),Z2401,Z2401⟩,⟨Z3763,(R Z7419 u119 119),Z3763,Z3763⟩⟩,⟨⟨Z997,Z5603,Z997,Z997⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6500,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2774,(R Z7092 u82 82),Z2774,Z2774⟩,⟨Z4799,(R (R Z7543 u82 82) u101 101),Z4799,Z4799⟩⟩,⟨⟨(R u32 Z1218 32),Z5849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6686,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3042,(R Z7222 u74 74),Z3042,Z3042⟩,⟨Z4985,(R (R Z7637 u52 52) u116 116),Z4985,Z4985⟩⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5182,(R Z7793 u119 119),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),(R (R Z6177 u74 74) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R (R Z6865 u68 68) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,Z7342,Z3335,Z3335⟩⟩,⟨⟨Z739,Z5357,Z739,Z739⟩,⟨(R u32 Z1574 32),(R (R Z6372 u82 82) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R (R Z7013 u70 70) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3876,(R (R Z7476 u52 52) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5696,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z6578 u52 52) u116 116),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7122 u52 52) u116 116),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4868,(R Z7560 u82 82),Z4868,Z4868⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5958 u68 68),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6746 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3101,(R (R (R Z7242 u52 52) u74 74) u116 116),Z3101,Z3101⟩,⟨Z5044,(R (R Z7663 u101 101) u119 119),Z5044,Z5044⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5072,(R (R Z7699 u52 52) u116 116),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1340,(R Z6030 u70 70),Z1340,Z1340⟩,⟨Z2204,(R (R Z6799 u68 68) u82 82),Z2204,Z2204⟩,⟨Z3154,(R (R Z7274 u74 74) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z579,Z5227,(R Z7815 u101 101),Z579⟩,⟨Z1490,Z6244,Z1490,Z1490⟩,⟨Z2337,(R (R (R Z6909 u70 70) u74 74) u101 101),Z2337,Z2337⟩,⟨Z3564,Z7380,Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5488,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),(R Z6420 u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R Z7036 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4746,(R Z7503 u82 82),Z4746,Z4746⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5744,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1990,(R Z6626 u101 101),Z1990,Z1990⟩,⟨Z2958,(R Z7167 u119 119),Z2958,Z2958⟩,⟨Z4920,Z7603,Z4920,Z4920⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5106,Z7716,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1389,(R Z6094 u70 70),Z1389,Z1389⟩,⟨Z2231,(R Z6824 u68 68),Z2231,Z2231⟩,⟨Z3202,(R (R Z7301 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5259,(R (R (R Z7833 u52 52) u116 116) u119 119),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1512,Z6304,Z1512,Z1512⟩,⟨(R u48 Z2363 48),(R (R Z6956 u70 70) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3710,(R Z7399 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z967,Z5560,Z967,Z967⟩,⟨(R u96 Z1657 96),(R (R Z6470 u52 52) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2714 113),(R Z7074 u101 101),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4770,(R (R Z7531 u82 82) u101 101),Z4770,Z4770⟩⟩,⟨⟨Z1191,Z5825,Z1191,Z1191⟩,⟨(R u48 Z2041 48),(R (R Z6662 u52 52) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R (R Z7202 u74 74) u82 82),Z3009,Z3009⟩,⟨Z4946,(R (R Z7621 u52 52) u116 116),Z4946,Z4946⟩⟩⟩,⟨⟨⟨Z389,Z5145,Z7779,Z389⟩,⟨Z1409,Z6144,Z1409,Z1409⟩,⟨(R u48 Z2255 48),(R Z6853 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3262 u119 119),(R (R Z7326 u52 52) u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z689,Z5298,Z7852,Z689⟩,⟨(R u32 Z1535 32),Z6342,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6986 u52 52) u70 70) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3830,(R (R Z7438 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5649,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1808,Z6508,Z1808,Z1808⟩,⟨(R Z2781 u114 114),Z7100,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z4814,(R Z7547 u82 82),Z4814,Z4814⟩⟩,⟨⟨(R u96 Z1235 96),Z5857,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R Z6694 u119 119),Z2084,Z2084⟩,⟨Z3046,(R Z7226 u74 74),Z3046,Z3046⟩,⟨Z4995,Z7641,Z4995,Z4995⟩⟩⟩,⟨⟨⟨Z522,Z5186,(R (R Z7799 u101 101) u119 119),Z522⟩,⟨(R u96 Z1452 96),(R Z6182 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2303,(R (R (R Z6869 u52 52) u68 68) u116 116),Z2303,Z2303⟩,⟨Z3395,Z7348,Z3395,Z3395⟩⟩,⟨⟨Z749,Z5408,Z749,Z749⟩,⟨(R u32 Z1578 32),(R (R (R Z6380 u52 52) u82 82) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),(R Z7017 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3880,Z7481,Z3880,Z3880⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5700,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6588 u119 119),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7145 u101 101),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z4888,(R Z7564 u82 82),Z4888,Z4888⟩⟩,⟨⟨Z1287,(R Z5970 u68 68),Z1287,Z1287⟩,⟨Z2146,(R (R Z6763 u68 68) u74 74),Z2146,Z2146⟩,⟨Z3108,(R (R Z7257 u74 74) u101 101),Z3108,Z3108⟩,⟨Z5056,(R (R Z7667 u52 52) u116 116),Z5056,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z5080,Z7704,Z263⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z6042 u70 70),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2214,(R (R Z6803 u68 68) u82 82),Z2214,Z2214⟩,⟨Z3158,(R (R (R (R Z7279 u52 52) u74 74) u116 116) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z591,Z5231,(R (R (R Z7819 u52 52) u116 116) u119 119),Z591⟩,⟨Z1500,(R Z6262 u101 101),Z1500,Z1500⟩,⟨Z2344,(R (R (R Z6926 u52 52) u70 70) u116 116),Z2344,Z2344⟩,⟨Z3615,(R (R (R Z7384 u52 52) u116 116) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5508,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),(R (R Z6428 u52 52) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z7047 u52 52) u74 74) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z4751,(R (R Z7508 u82 82) u119 119),Z4751,Z4751⟩⟩,⟨⟨Z1160,Z5751,Z1160,Z1160⟩,⟨Z1996,(R (R Z6631 u52 52) u116 116),Z1996,Z1996⟩,⟨Z2984,(R (R Z7174 u74 74) u82 82),Z2984,Z2984⟩,⟨Z4924,(R (R Z7608 u101 101) u119 119),Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5116,(R (R Z7721 u52 52) u116 116),(R (R Z347 u67 67) u69 69)⟩,⟨Z1397,Z6106,Z1397,Z1397⟩,⟨Z2236,(R Z6830 u68 68),Z2236,Z2236⟩,⟨Z3210,(R Z7309 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5263,(R (R (R Z7837 u52 52) u116 116) u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨Z1516,(R Z6318 u101 101),Z1516,Z1516⟩,⟨(R u112 Z2377 112),(R Z6962 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3719,(R (R (R Z7405 u52 52) u82 82) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5565,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z6476,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u50 Z2745 50),(R Z7082 u82 82),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z4776,(R (R Z7535 u82 82) u119 119),Z4776,Z4776⟩⟩,⟨⟨(R Z1198 u119 119),Z5829,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2058 112),(R (R Z6667 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,(R (R (R Z7207 u74 74) u82 82) u101 101),Z3026,Z3026⟩,⟨Z4959,Z7625,Z4959,Z4959⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5160,(R (R Z7784 u52 52) u116 116),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1419 32),(R Z6154 u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R (R (R (R Z6857 u52 52) u68 68) u101 101) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7332,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5304,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1549 96),(R Z6350 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z7002 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3860,(R (R Z7455 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z1042,Z5671,Z1042,Z1042⟩,⟨(R (R Z1817 u67 67) u97 97),Z6524,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R Z2786 u114 114),(R Z7110 u101 101),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z4820,(R Z7551 u82 82),Z4820,Z4820⟩⟩,⟨⟨(R u96 Z1242 96),Z5868,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6702,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3050,(R (R (R Z7232 u52 52) u74 74) u116 116),Z3050,Z3050⟩,⟨Z5000,(R (R Z7654 u52 52) u116 116),Z5000,Z5000⟩⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5194,(R (R (R Z7803 u52 52) u101 101) u116 116),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1463,(R Z6198 u74 74),Z1463,Z1463⟩,⟨Z2308,(R (R (R Z6873 u52 52) u68 68) u116 116),Z2308,Z2308⟩,⟨Z3437,(R (R Z7364 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z764,Z5422,Z764,Z764⟩,⟨(R u32 Z1582 32),(R (R Z6388 u82 82) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R Z7021 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4733,Z7488,Z4733,Z4733⟩⟩,⟨⟨Z1102,Z5706,Z1102,Z1102⟩,⟨Z1933,Z6600,Z1933,Z1933⟩,⟨(R u113 Z2924 113),(R (R Z7152 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4903,Z7571,Z4903,Z4903⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z5986 u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2164 98),(R (R (R Z6773 u52 52) u68 68) u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7261 u74 74) u119 119),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨Z5060,Z7672,Z5060,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5091,(R (R Z7708 u101 101) u119 119),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1371,(R Z6058 u70 70),Z1371,Z1371⟩,⟨Z2223,(R Z6811 u68 68),Z2223,Z2223⟩,⟨Z3181,(R (R Z7287 u74 74) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5250,(R Z7823 u119 119),(R (R Z617 u68 68) u74 74)⟩,⟨Z1504,(R (R Z6270 u52 52) u116 116),Z1504,Z1504⟩,⟨(R u48 Z2349 48),(R (R Z6942 u70 70) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3619,(R Z7388 u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u50 Z898 50),Z5526,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1649 96),Z6442,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7060 u101 101),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z4757,(R Z7513 u82 82),Z4757,Z4757⟩⟩,⟨⟨Z1165,Z5788,Z1165,Z1165⟩,⟨(R Z2025 u101 101),Z6644,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2993 u114 114),(R (R Z7180 u74 74) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4930,Z7613,Z4930,Z4930⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5133,(R Z7728 u119 119),(R (R Z352 u67 67) u69 69)⟩,⟨Z1401,Z6120,Z1401,Z1401⟩,⟨Z2240,(R Z6834 u68 68),Z2240,Z2240⟩,⟨Z3235,(R (R (R Z7314 u52 52) u82 82) u116 116),Z3235,Z3235⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5267,(R (R Z7841 u52 52) u116 116),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z6326 u52 52) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R (R Z6967 u70 70) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3759,(R Z7410 u82 82),Z3759,Z3759⟩⟩,⟨⟨Z990,Z5576,Z990,Z990⟩,⟨Z1770,Z6484,Z1770,Z1770⟩,⟨Z2750,(R (R Z7087 u82 82) u101 101),Z2750,Z2750⟩,⟨Z4784,(R (R Z7539 u82 82) u101 101),Z4784,Z4784⟩⟩,⟨⟨(R u32 Z1203 32),Z5836,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6674 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3033,(R (R Z7214 u74 74) u82 82),Z3033,Z3033⟩,⟨Z4965,Z7631,Z4965,Z4965⟩⟩⟩,⟨⟨⟨Z478,Z5172,Z7789,Z478⟩,⟨(R u32 Z1430 32),Z6164,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R Z6861 u68 68) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7338,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z735,Z5335,Z735,Z735⟩,⟨(R u96 Z1559 96),(R Z6365 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),(R Z7008 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3864,(R Z7470 u119 119),Z3864,Z3864⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5689,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6570 u101 101),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2807,Z7116,Z2807,Z2807⟩,⟨Z4839,(R (R (R Z7555 u52 52) u82 82) u116 116),Z4839,Z4839⟩⟩,⟨⟨Z1254,Z5883,Z1254,Z1254⟩,⟨(R Z2130 u97 97),(R (R Z6724 u68 68) u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3077 u52 52),(R Z7236 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z5030,Z7659,Z5030,Z5030⟩⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5204,(R (R (R Z7807 u52 52) u101 101) u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨Z1477,(R (R (R Z6212 u52 52) u74 74) u116 116),Z1477,Z1477⟩,⟨Z2313,(R (R Z6878 u68 68) u119 119),Z2313,Z2313⟩,⟨Z3456,(R (R (R Z7371 u52 52) u101 101) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z771,Z5459,Z771,Z771⟩,⟨(R u96 Z1602 96),(R Z6400 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7025 u52 52) u70 70) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4737,(R (R Z7493 u82 82) u101 101),Z4737,Z4737⟩⟩,⟨⟨Z1114,Z5727,Z1114,Z1114⟩,⟨(R Z1950 u34 34),(R (R (R Z6608 u52 52) u101 101) u116 116),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2933 113),(R (R Z7158 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4909,Z7579,Z4909,Z4909⟩⟩,⟨⟨Z1309,(R Z6002 u68 68),Z1309,Z1309⟩,⟨(R u98 Z2170 98),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3139,(R (R Z7265 u74 74) u101 101),Z3139,Z3139⟩,⟨Z5064,(R (R Z7676 u52 52) u116 116),Z5064,Z5064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5069,Z7685,Z160⟩,⟨Z1327,(R (R Z6014 u68 68) u119 119),Z1327,Z1327⟩,⟨Z2191,(R (R Z6795 u68 68) u82 82),Z2191,Z2191⟩,⟨Z3151,(R (R Z7271 u74 74) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z567,Z5217,(R (R Z7812 u101 101) u119 119),Z567⟩,⟨Z1486,(R Z6228 u74 74),Z1486,Z1486⟩,⟨Z2328,(R Z6883 u68 68),Z2328,Z2328⟩,⟨Z3465,(R Z7376 u101 101),Z3465,Z3465⟩⟩,⟨⟨Z777,Z5482,Z777,Z777⟩,⟨(R u96 Z1607 96),Z6414,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R Z7031 u70 70) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4743,(R Z7499 u82 82),Z4743,Z4743⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5741,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1980,(R Z6620 u101 101),Z1980,Z1980⟩,⟨Z2942,(R Z7163 u119 119),Z2942,Z2942⟩,⟨Z4915,(R (R Z7599 u52 52) u116 116),Z4915,Z4915⟩⟩⟩,⟨⟨⟨Z310,Z5101,Z7713,Z310⟩,⟨Z1383,(R Z6084 u70 70),Z1383,Z1383⟩,⟨Z2228,(R (R Z6821 u68 68) u101 101),Z2228,Z2228⟩,⟨Z3191,(R Z7293 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z634,Z5256,Z7830,Z634⟩,⟨Z1509,(R Z6296 u82 82),Z1509,Z1509⟩,⟨(R u48 Z2360 48),(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3675,(R Z7394 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5540,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z6466,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2617 113),Z7065,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4767,(R (R Z7518 u82 82) u119 119),Z4767,Z4767⟩⟩,⟨⟨Z1185,Z5817,Z1185,Z1185⟩,⟨(R u48 Z2032 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R (R (R Z7196 u52 52) u74 74) u116 116),Z2999,Z2999⟩,⟨Z4936,(R (R Z7618 u52 52) u116 116),Z4936,Z4936⟩⟩⟩,⟨⟨⟨Z377,Z5142,(R Z7771 u101 101),Z377⟩,⟨Z1406,(R Z6138 u101 101),Z1406,Z1406⟩,⟨(R u48 Z2249 48),(R (R (R Z6850 u52 52) u68 68) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3259 u119 119),(R Z7319 u82 82),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z679,Z5287,Z7848,Z679⟩,⟨(R u32 Z1532 32),(R Z6336 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R (R Z6978 u70 70) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3764,Z7422,Z3764,Z3764⟩⟩,⟨⟨(R Z1014 u52 52),Z5631,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1796,(R Z6502 u101 101),Z1796,Z1796⟩,⟨Z2775,(R Z7093 u82 82),Z2775,Z2775⟩,⟨Z4805,(R (R Z7544 u82 82) u101 101),Z4805,Z4805⟩⟩,⟨⟨(R u32 Z1221 32),Z5853,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6687,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3043,(R (R Z7223 u74 74) u119 119),Z3043,Z3043⟩,⟨Z4990,Z7638,Z4990,Z4990⟩⟩⟩,⟨⟨⟨Z512,Z5183,Z7796,Z512⟩,⟨(R u96 Z1446 96),(R (R Z6178 u74 74) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z6866 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,(R Z7345 u101 101),Z3337,Z3337⟩⟩,⟨⟨Z740,Z5368,Z740,Z740⟩,⟨(R u32 Z1575 32),(R Z6373 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R (R Z7014 u70 70) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3877,(R (R Z7477 u52 52) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R Z1090 u81 81),Z5697,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1873,(R (R Z6580 u52 52) u116 116),Z1873,Z1873⟩,⟨Z2840,(R Z7124 u119 119),Z2840,Z2840⟩,⟨Z4876,(R (R Z7561 u82 82) u119 119),Z4876,Z4876⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z5962 u68 68) u74 74),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,(R (R Z6748 u68 68) u74 74),Z2136,Z2136⟩,⟨(R Z3103 u116 116),(R Z7243 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z5045,(R Z7664 u101 101),Z5045,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5075,Z7700,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6034 u70 70) u74 74),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2205,(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),Z2205,Z2205⟩,⟨Z3155,(R Z7275 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z580,Z5228,(R Z7816 u101 101),Z580⟩,⟨Z1497,Z6246,Z1497,Z1497⟩,⟨Z2340,(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),Z2340,Z2340⟩,⟨Z3572,Z7381,Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5497,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z6422,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R Z7041 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4747,(R (R Z7504 u82 82) u101 101),Z4747,Z4747⟩⟩,⟨⟨Z1148,Z5745,Z1148,Z1148⟩,⟨Z1991,(R Z6628 u101 101),Z1991,Z1991⟩,⟨Z2959,(R Z7168 u119 119),Z2959,Z2959⟩,⟨Z4921,Z7604,Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5107,(R (R Z7718 u52 52) u116 116),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1390,(R Z6098 u70 70),Z1390,Z1390⟩,⟨Z2232,(R Z6826 u68 68),Z2232,Z2232⟩,⟨Z3206,Z7305,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5260,(R (R Z7834 u52 52) u116 116),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1513,Z6306,Z1513,Z1513⟩,⟨(R u48 Z2364 48),(R (R Z6957 u70 70) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3713,(R Z7402 u82 82),Z3713,Z3713⟩⟩,⟨⟨Z971,Z5561,Z971,Z971⟩,⟨(R u96 Z1658 96),(R (R Z6471 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2725 113),Z7075,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4772,(R Z7532 u82 82),Z4772,Z4772⟩⟩,⟨⟨Z1195,Z5826,Z1195,Z1195⟩,⟨(R u48 Z2045 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R (R Z7203 u74 74) u82 82),Z3018,Z3018⟩,⟨Z4947,(R (R Z7622 u52 52) u116 116),Z4947,Z4947⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5146,Z7781,(R (R Z401 u68 68) u70 70)⟩,⟨Z1410,(R (R Z6146 u52 52) u116 116),Z1410,Z1410⟩,⟨(R u48 Z2259 48),(R Z6854 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3264,(R Z7328 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z694,Z5299,Z694,Z694⟩,⟨(R u96 Z1546 96),Z6344,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),(R (R Z6988 u70 70) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3831,(R Z7440 u119 119),Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5652,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6510 u52 52) u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R Z2782 u114 114),(R (R Z7101 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z4817,(R (R Z7548 u82 82) u119 119),Z4817,Z4817⟩⟩,⟨⟨(R u96 Z1236 96),Z5864,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6696 u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3047,(R Z7229 u74 74),Z3047,Z3047⟩,⟨Z4996,Z7642,Z4996,Z4996⟩⟩⟩,⟨⟨⟨Z531,Z5189,(R Z7800 u101 101),Z531⟩,⟨(R u96 Z1456 96),(R Z6186 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2304,(R (R (R (R Z6870 u52 52) u68 68) u116 116) u119 119),Z2304,Z2304⟩,⟨Z3397,(R Z7349 u119 119),Z3397,Z3397⟩⟩,⟨⟨Z761,Z5411,Z761,Z761⟩,⟨(R u32 Z1579 32),(R Z6381 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R (R Z7018 u70 70) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3881,(R Z7484 u119 119),Z3881,Z3881⟩⟩,⟨⟨Z1095,Z5701,Z1095,Z1095⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6592,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R (R Z7146 u52 52) u101 101) u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z4892,(R Z7565 u82 82),Z4892,Z4892⟩⟩,⟨⟨Z1293,(R (R Z5974 u68 68) u82 82),Z1293,Z1293⟩,⟨(R Z2157 u34 34),(R (R Z6765 u68 68) u82 82),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3109,(R Z7258 u74 74),Z3109,Z3109⟩,⟨Z5057,(R Z7669 u119 119),Z5057,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z5082,(R Z7705 u101 101),Z267⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6044 u70 70),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2217,(R (R Z6804 u68 68) u82 82),Z2217,Z2217⟩,⟨Z3163,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5236,(R (R Z7820 u52 52) u116 116),(R (R Z612 u68 68) u74 74)⟩,⟨Z1501,(R Z6264 u101 101),Z1501,Z1501⟩,⟨(R Z2345 u101 101),(R Z6929 u70 70),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3616,(R (R Z7385 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5520,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z6430,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2515 113),(R Z7051 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z4752,(R Z7509 u82 82),Z4752,Z4752⟩⟩,⟨⟨Z1161,Z5752,Z1161,Z1161⟩,⟨Z2010,(R (R Z6632 u52 52) u116 116),Z2010,Z2010⟩,⟨Z2985,(R Z7175 u74 74),Z2985,Z2985⟩,⟨Z4926,(R Z7609 u101 101),Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5122,(R (R Z7722 u52 52) u116 116),(R (R Z348 u67 67) u69 69)⟩,⟨Z1398,Z6110,Z1398,Z1398⟩,⟨Z2237,(R (R Z6831 u68 68) u101 101),Z2237,Z2237⟩,⟨Z3211,(R Z7311 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5264,(R (R (R Z7838 u52 52) u116 116) u119 119),(R (R Z666 u69 69) u73 73)⟩,⟨Z1517,(R Z6320 u101 101),Z1517,Z1517⟩,⟨(R u112 Z2378 112),(R Z6964 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3733,(R Z7406 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5566,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z6478 u119 119),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u50 Z2746 50),(R Z7083 u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z4777,(R Z7536 u82 82),Z4777,Z4777⟩⟩,⟨⟨(R Z1199 u119 119),Z5830,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3030,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z3030,Z3030⟩,⟨Z4960,(R Z7627 u119 119),Z4960,Z4960⟩⟩⟩,⟨⟨⟨Z471,Z5166,(R (R Z7785 u52 52) u116 116),Z471⟩,⟨(R u32 Z1424 32),(R Z6156 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),(R (R Z6858 u68 68) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7335 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z5305,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1556 96),(R Z6354 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7003 u52 52) u70 70) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3861,Z7460,Z3861,Z3861⟩⟩,⟨⟨Z1044,Z5681,Z1044,Z1044⟩,⟨Z1818,Z6526,Z1818,Z1818⟩,⟨Z2795,Z7111,Z2795,Z2795⟩,⟨Z4821,(R (R (R Z7552 u52 52) u82 82) u116 116),Z4821,Z4821⟩⟩,⟨⟨(R u96 Z1244 96),Z5870,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,Z6704,Z2110,Z2110⟩,⟨Z3051,(R Z7233 u74 74),Z3051,Z3051⟩,⟨Z5001,(R Z7656 u119 119),Z5001,Z5001⟩⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5196,(R (R (R (R Z7804 u52 52) u101 101) u116 116) u119 119),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1466,(R (R Z6202 u74 74) u101 101),Z1466,Z1466⟩,⟨Z2310,(R (R Z6874 u68 68) u119 119),Z2310,Z2310⟩,⟨Z3439,(R Z7366 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z765,Z5434,Z765,Z765⟩,⟨(R u96 Z1599 96),(R Z6392 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7022 u52 52) u70 70) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4734,(R Z7489 u82 82),Z4734,Z4734⟩⟩,⟨⟨Z1105,Z5707,Z1105,Z1105⟩,⟨Z1934,(R Z6602 u101 101),Z1934,Z1934⟩,⟨(R u113 Z2927 113),(R Z7154 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4904,(R (R Z7572 u52 52) u116 116),Z4904,Z4904⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z5994 u68 68),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2165,(R (R Z6775 u68 68) u119 119),Z2165,Z2165⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7262 u74 74),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨Z5061,(R (R Z7673 u52 52) u116 116),Z5061,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5094,(R Z7709 u101 101),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1374,(R Z6066 u70 70),Z1374,Z1374⟩,⟨Z2224,(R (R (R Z6812 u52 52) u68 68) u116 116),Z2224,Z2224⟩,⟨Z3182,(R (R Z7288 u74 74) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z618,Z5251,Z7824,Z618⟩,⟨Z1505,(R (R Z6272 u52 52) u116 116),Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R (R Z6948 u70 70) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3620,Z7389,Z3620,Z3620⟩⟩,⟨⟨(R u50 Z901 50),Z5529,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1650 96),Z6444,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7061,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z4758,(R (R Z7514 u82 82) u101 101),Z4758,Z4758⟩⟩,⟨⟨Z1167,Z5807,Z1167,Z1167⟩,⟨(R (R Z2026 u101 101) u119 119),Z6646,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R Z2994 u114 114),(R Z7181 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4931,(R Z7614 u119 119),Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z353,Z5136,(R Z7729 u119 119),Z353⟩,⟨Z1402,Z6122,Z1402,Z1402⟩,⟨Z2241,(R Z6837 u68 68),Z2241,Z2241⟩,⟨Z3236,(R Z7315 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z671,Z5277,(R (R Z7842 u52 52) u116 116),Z671⟩,⟨(R u32 Z1522 32),(R (R Z6328 u52 52) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),(R Z6973 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3760,(R Z7415 u101 101),Z3760,Z3760⟩⟩,⟨⟨Z991,Z5580,Z991,Z991⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6486,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2754,(R Z7088 u82 82),Z2754,Z2754⟩,⟨Z4785,(R (R (R (R Z7540 u52 52) u82 82) u101 101) u116 116),Z4785,Z4785⟩⟩,⟨⟨(R u32 Z1209 32),Z5837,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z6676 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3034,(R Z7218 u74 74),Z3034,Z3034⟩,⟨Z4967,Z7634,Z4967,Z4967⟩⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5173,Z7790,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z6166,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),(R (R Z6862 u68 68) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7339 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z736,Z5345,Z736,Z736⟩,⟨(R u96 Z1560 96),(R Z6366 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),(R (R Z7009 u70 70) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3873,Z7472,Z3873,Z3873⟩⟩,⟨⟨Z1070,Z5692,Z1070,Z1070⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6572 u101 101),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7117,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4842,(R (R (R Z7556 u52 52) u82 82) u116 116),Z4842,Z4842⟩⟩,⟨⟨Z1255,(R Z5887 u74 74),Z1255,Z1255⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3078 u52 52),(R Z7237 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z5036,(R Z7660 u101 101),Z5036,Z5036⟩⟩⟩,⟨⟨⟨(R Z561 u73 73),Z5207,(R (R Z7808 u101 101) u119 119),(R Z561 u73 73)⟩,⟨Z1480,(R Z6216 u74 74),Z1480,Z1480⟩,⟨Z2314,(R (R Z6879 u68 68) u119 119),Z2314,Z2314⟩,⟨Z3458,(R Z7372 u101 101),Z3458,Z3458⟩⟩,⟨⟨Z772,Z5463,Z772,Z772⟩,⟨(R u96 Z1603 96),Z6402,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7026 u52 52) u70 70) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4738,(R Z7494 u82 82),Z4738,Z4738⟩⟩,⟨⟨Z1125,Z5730,Z1125,Z1125⟩,⟨(R u98 Z1962 98),(R Z6612 u101 101),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2934 113),(R (R (R Z7159 u52 52) u116 116) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4910,(R Z7580 u101 101),Z4910,Z4910⟩⟩,⟨⟨Z1312,(R Z6003 u68 68),Z1312,Z1312⟩,⟨(R u98 Z2176 98),(R (R Z6789 u68 68) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3140,(R (R (R (R Z7266 u52 52) u74 74) u101 101) u116 116),Z3140,Z3140⟩,⟨Z5065,(R (R Z7677 u52 52) u116 116),Z5065,Z5065⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5070,Z7686,Z161⟩,⟨Z1330,(R Z6022 u68 68),Z1330,Z1330⟩,⟨Z2200,(R (R Z6797 u68 68) u82 82),Z2200,Z2200⟩,⟨Z3152,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z568,Z5220,(R (R Z7813 u101 101) u119 119),Z568⟩,⟨Z1488,(R Z6230 u74 74),Z1488,Z1488⟩,⟨Z2333,(R (R (R Z6895 u52 52) u70 70) u116 116),Z2333,Z2333⟩,⟨Z3467,(R (R Z7377 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5486,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z6416,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R Z7034 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4744,(R Z7500 u82 82),Z4744,Z4744⟩⟩,⟨⟨(R Z1145 u70 70),Z5742,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1988,(R Z6622 u101 101),Z1988,Z1988⟩,⟨Z2946,Z7164,Z2946,Z2946⟩,⟨Z4916,Z7600,Z4916,Z4916⟩⟩⟩,⟨⟨⟨Z320,Z5103,(R Z7714 u119 119),Z320⟩,⟨Z1385,(R (R Z6086 u70 70) u119 119),Z1385,Z1385⟩,⟨Z2229,(R Z6822 u68 68),Z2229,Z2229⟩,⟨Z3193,Z7296,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5257,Z7831,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R u48 Z2361 48),(R (R Z6954 u70 70) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3707,Z7396,Z3707,Z3707⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5541,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),Z6467,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2626 u116 116) u119 119),Z7067,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,⟨Z4768,(R Z7520 u82 82),Z4768,Z4768⟩⟩,⟨⟨Z1186,Z5823,Z1186,Z1186⟩,⟨(R u48 Z2035 48),(R (R (R Z6658 u52 52) u116 116) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,(R (R Z7198 u74 74) u119 119),Z3005,Z3005⟩,⟨Z4939,(R (R (R Z7619 u52 52) u116 116) u119 119),Z4939,Z4939⟩⟩⟩,⟨⟨⟨Z378,Z5143,(R Z7775 u101 101),Z378⟩,⟨Z1407,(R Z6140 u101 101),Z1407,Z1407⟩,⟨(R u48 Z2253 48),(R Z6851 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3260,Z7323,Z3260,Z3260⟩⟩,⟨⟨Z680,Z5291,(R Z7849 u119 119),Z680⟩,⟨(R u32 Z1533 32),Z6338,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R Z6983 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3776,(R (R Z7428 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5638,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1797,(R Z6504 u101 101),Z1797,Z1797⟩,⟨Z2776,(R Z7094 u82 82),Z2776,Z2776⟩,⟨Z4808,(R (R Z7545 u82 82) u101 101),Z4808,Z4808⟩⟩,⟨⟨(R u96 Z1229 96),Z5855,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z6688,Z2079,Z2079⟩,⟨Z3044,(R Z7224 u74 74),Z3044,Z3044⟩,⟨Z4992,(R Z7639 u119 119),Z4992,Z4992⟩⟩⟩,⟨⟨⟨Z518,Z5184,(R (R (R Z7797 u52 52) u101 101) u116 116),Z518⟩,⟨(R u96 Z1450 96),(R (R Z6179 u74 74) u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,(R Z6867 u68 68),Z2295,Z2295⟩,⟨Z3339,Z7346,Z3339,Z3339⟩⟩,⟨⟨Z747,Z5397,Z747,Z747⟩,⟨(R u32 Z1576 32),(R Z6375 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R (R Z7015 u70 70) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3878,(R (R Z7478 u52 52) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5698,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6584,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R Z2866 u52 52),Z7125,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4877,(R (R Z7562 u82 82) u119 119),Z4877,Z4877⟩⟩,⟨⟨Z1281,(R (R Z5964 u68 68) u74 74),Z1281,Z1281⟩,⟨Z2140,(R (R Z6757 u68 68) u74 74),Z2140,Z2140⟩,⟨(R Z3104 u116 116),(R (R Z7244 u74 74) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z5046,(R Z7665 u101 101),Z5046,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z5077,(R Z7701 u119 119),Z261⟩,⟨(R Z1355 u82 82),(R (R Z6036 u70 70) u74 74),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2209,(R (R Z6801 u68 68) u82 82),Z2209,Z2209⟩,⟨Z3156,(R Z7277 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z588,Z5229,(R Z7817 u101 101),Z588⟩,⟨Z1498,Z6252,Z1498,Z1498⟩,⟨(R Z2342 u101 101),(R (R Z6918 u70 70) u82 82),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3589,Z7382,Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5502,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6424,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R Z7044 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4749,(R Z7505 u82 82),Z4749,Z4749⟩⟩,⟨⟨Z1149,Z5746,Z1149,Z1149⟩,⟨Z1992,(R (R Z6629 u52 52) u116 116),Z1992,Z1992⟩,⟨Z2965,Z7170,Z2965,Z2965⟩,⟨Z4922,(R Z7605 u101 101),Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5109,(R (R (R Z7719 u52 52) u116 116) u119 119),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1394,(R Z6100 u70 70),Z1394,Z1394⟩,⟨Z2233,(R Z6827 u68 68),Z2233,Z2233⟩,⟨Z3207,(R Z7307 u82 82),Z3207,Z3207⟩⟩,⟨⟨Z654,Z5261,(R (R Z7835 u52 52) u116 116),Z654⟩,⟨Z1514,Z6308,Z1514,Z1514⟩,⟨(R u112 Z2375 112),(R (R Z6958 u70 70) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3715,(R (R Z7403 u82 82) u101 101),Z3715,Z3715⟩⟩,⟨⟨Z980,Z5563,Z980,Z980⟩,⟨(R u98 Z1749 98),(R (R Z6472 u52 52) u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2731 u101 101) u119 119),(R (R Z7076 u52 52) u116 116),(R (R Z2731 u101 101) u119 119),(R (R Z2731 u101 101) u119 119)⟩,⟨Z4773,(R (R (R Z7533 u52 52) u82 82) u116 116),Z4773,Z4773⟩⟩,⟨⟨(R Z1196 u119 119),Z5827,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z6665 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7204 u74 74) u82 82),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨Z4956,(R Z7623 u119 119),Z4956,Z4956⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5147,(R (R Z7782 u52 52) u116 116),(R Z403 u70 70)⟩,⟨Z1411,(R (R Z6148 u52 52) u116 116),Z1411,Z1411⟩,⟨(R u48 Z2260 48),(R Z6855 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7329,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z695,Z5302,Z695,Z695⟩,⟨(R u96 Z1547 96),Z6346,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R Z6990 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3858,(R Z7453 u101 101),Z3858,Z3858⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5658,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6512 u52 52) u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R Z2783 u114 114),(R Z7103 u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z4818,(R Z7549 u82 82),Z4818,Z4818⟩⟩,⟨⟨(R u96 Z1238 96),Z5865,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6698 u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3048,(R (R Z7230 u74 74) u101 101),Z3048,Z3048⟩,⟨Z4998,(R Z7652 u101 101),Z4998,Z4998⟩⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5192,(R Z7801 u101 101),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),(R Z6188 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,(R (R (R Z6871 u52 52) u68 68) u116 116),Z2305,Z2305⟩,⟨Z3433,Z7350,Z3433,Z3433⟩⟩,⟨⟨Z762,Z5414,Z762,Z762⟩,⟨(R u32 Z1580 32),(R Z6383 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2467 48),(R Z7019 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3885,(R Z7485 u119 119),Z3885,Z3885⟩⟩,⟨⟨Z1100,Z5703,Z1100,Z1100⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨(R Z2892 u116 116),(R Z7147 u101 101),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4897,(R Z7566 u82 82),Z4897,Z4897⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z5978 u68 68),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2159,(R (R Z6771 u68 68) u101 101),Z2159,Z2159⟩,⟨Z3115,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3115,Z3115⟩,⟨Z5058,Z7670,Z5058,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5083,(R (R (R Z7706 u52 52) u101 101) u116 116),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1360,(R Z6050 u70 70),Z1360,Z1360⟩,⟨Z2218,(R (R Z6805 u68 68) u82 82),Z2218,Z2218⟩,⟨Z3179,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5242,(R (R Z7821 u52 52) u116 116),(R (R Z613 u68 68) u74 74)⟩,⟨Z1502,Z6266,Z1502,Z1502⟩,⟨(R Z2346 u101 101),(R Z6930 u70 70),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3617,(R (R Z7386 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z894,Z5524,Z894,Z894⟩,⟨(R u96 Z1647 96),(R Z6434 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7054 u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z4754,(R Z7510 u82 82),Z4754,Z4754⟩⟩,⟨⟨Z1162,Z5777,Z1162,Z1162⟩,⟨Z2021,(R Z6638 u119 119),Z2021,Z2021⟩,⟨Z2988,(R Z7176 u74 74),Z2988,Z2988⟩,⟨Z4927,(R Z7611 u101 101),Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5127,(R Z7723 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1399,(R Z6114 u82 82),Z1399,Z1399⟩,⟨Z2238,(R Z6832 u68 68),Z2238,Z2238⟩,⟨Z3222,(R (R Z7312 u82 82) u101 101),Z3222,Z3222⟩⟩,⟨⟨(R Z668 u69 69),Z5265,(R (R (R Z7839 u52 52) u116 116) u119 119),(R Z668 u69 69)⟩,⟨Z1518,Z6322,Z1518,Z1518⟩,⟨(R u112 Z2385 112),(R (R (R Z6965 u52 52) u70 70) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3738,(R (R Z7407 u82 82) u119 119),Z3738,Z3738⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5572,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6480 u119 119),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2748,(R Z7084 u82 82),Z2748,Z2748⟩,⟨Z4778,(R Z7537 u82 82),Z4778,Z4778⟩⟩,⟨⟨(R Z1200 u119 119),Z5831,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2064 112),(R (R Z6670 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3031,Z3031⟩,⟨Z4961,(R Z7628 u119 119),Z4961,Z4961⟩⟩⟩,⟨⟨⟨Z472,Z5170,(R (R Z7786 u52 52) u116 116),Z472⟩,⟨(R u32 Z1425 32),Z6158,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z6859 u68 68) u101 101) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7336,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5306,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1557 96),(R Z6357 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R (R Z7005 u70 70) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3862,(R (R (R Z7462 u52 52) u101 101) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5683,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1825,Z6528,Z1825,Z1825⟩,⟨Z2796,(R (R Z7112 u52 52) u116 116),Z2796,Z2796⟩,⟨Z4822,(R (R (R (R Z7553 u52 52) u82 82) u116 116) u119 119),Z4822,Z4822⟩⟩,⟨⟨(R u96 Z1245 96),Z5871,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2112,Z6708,Z2112,Z2112⟩,⟨Z3052,(R (R Z7234 u74 74) u119 119),Z3052,Z3052⟩,⟨Z5007,Z7657,Z5007,Z5007⟩⟩⟩,⟨⟨⟨Z557,Z5202,(R (R (R Z7805 u52 52) u101 101) u116 116),Z557⟩,⟨Z1474,(R Z6206 u74 74),Z1474,Z1474⟩,⟨Z2311,(R Z6876 u68 68),Z2311,Z2311⟩,⟨Z3451,Z7367,Z3451,Z3451⟩⟩,⟨⟨Z767,Z5452,Z767,Z767⟩,⟨(R u96 Z1600 96),(R Z6394 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R (R (R (R Z7023 u52 52) u70 70) u116 116) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4735,(R Z7490 u82 82),Z4735,Z4735⟩⟩,⟨⟨Z1107,Z5720,Z1107,Z1107⟩,⟨(R Z1945 u34 34),(R Z6604 u101 101),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2928 113),Z7156,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4905,Z7573,Z4905,Z4905⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z5998 u68 68) u101 101),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u98 Z2167 98),(R Z6778 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7263 u74 74),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨Z5062,(R (R (R Z7674 u52 52) u116 116) u119 119),Z5062,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨Z300,Z5096,(R Z7710 u101 101),Z300⟩,⟨Z1375,(R (R Z6070 u70 70) u101 101),Z1375,Z1375⟩,⟨Z2225,(R (R Z6814 u68 68) u119 119),Z2225,Z2225⟩,⟨Z3184,(R (R Z7289 u74 74) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z621,Z5253,(R Z7827 u119 119),Z621⟩,⟨Z1506,Z6288,Z1506,Z1506⟩,⟨(R u48 Z2351 48),(R (R Z6950 u70 70) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3654,Z7391,Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5530,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1651 96),Z6448,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R Z7062 u52 52) u116 116),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,⟨Z4760,(R Z7515 u82 82),Z4760,Z4760⟩⟩,⟨⟨Z1175,Z5809,Z1175,Z1175⟩,⟨(R (R Z2027 u101 101) u119 119),Z6648,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R Z2996 u114 114),(R (R (R Z7182 u52 52) u74 74) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4932,Z7615,Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z354,Z5137,Z7730,Z354⟩,⟨Z1403,Z6126,Z1403,Z1403⟩,⟨Z2242,(R Z6838 u68 68),Z2242,Z2242⟩,⟨Z3249,(R (R Z7316 u82 82) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z676,Z5280,(R Z7843 u119 119),Z676⟩,⟨(R u32 Z1523 32),Z6330,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R Z6975 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3761,Z7416,Z3761,Z3761⟩⟩,⟨⟨Z992,Z5585,Z992,Z992⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6492,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2768,(R (R (R Z7089 u52 52) u82 82) u116 116),Z2768,Z2768⟩,⟨Z4787,(R (R Z7541 u82 82) u101 101),Z4787,Z4787⟩⟩,⟨⟨(R u32 Z1212 32),Z5841,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6680,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R Z7220 u74 74),Z3035,Z3035⟩,⟨Z4971,(R Z7635 u101 101),Z4971,Z4971⟩⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5178,(R Z7791 u119 119),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z6168,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,Z7340,Z3331,Z3331⟩⟩,⟨⟨Z737,Z5353,Z737,Z737⟩,⟨(R u96 Z1561 96),(R Z6367 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R (R (R (R Z7010 u52 52) u70 70) u101 101) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3874,(R (R Z7474 u52 52) u116 116),Z3874,Z3874⟩⟩,⟨⟨Z1077,Z5693,Z1077,Z1077⟩,⟨(R u98 Z1845 98),Z6574,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7120 u101 101),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4847,(R (R Z7557 u82 82) u119 119),Z4847,Z4847⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5907,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6730 u68 68) u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3081,(R Z7239 u74 74),Z3081,Z3081⟩,⟨Z5042,(R (R (R Z7661 u52 52) u101 101) u116 116),Z5042,Z5042⟩⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5208,(R Z7809 u101 101),(R (R Z562 u67 67) u73 73)⟩,⟨Z1483,(R (R Z6218 u74 74) u119 119),Z1483,Z1483⟩,⟨Z2315,(R (R Z6880 u68 68) u119 119),Z2315,Z2315⟩,⟨Z3460,(R (R Z7373 u101 101) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z773,Z5473,Z773,Z773⟩,⟨(R u96 Z1604 96),Z6404,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),(R (R Z7027 u70 70) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4739,(R (R (R Z7495 u52 52) u82 82) u116 116),Z4739,Z4739⟩⟩,⟨⟨Z1130,Z5731,Z1130,Z1130⟩,⟨(R u98 Z1967 98),(R (R Z6614 u101 101) u119 119),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2936 113),(R (R Z7160 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4911,(R (R Z7582 u52 52) u116 116),Z4911,Z4911⟩⟩,⟨⟨Z1315,(R (R (R Z6006 u52 52) u68 68) u116 116),Z1315,Z1315⟩,⟨(R u98 Z2179 98),(R Z6791 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3141,(R (R (R Z7268 u74 74) u101 101) u119 119),Z3141,Z3141⟩,⟨Z5066,(R Z7678 u119 119),Z5066,Z5066⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30214 ok30214)

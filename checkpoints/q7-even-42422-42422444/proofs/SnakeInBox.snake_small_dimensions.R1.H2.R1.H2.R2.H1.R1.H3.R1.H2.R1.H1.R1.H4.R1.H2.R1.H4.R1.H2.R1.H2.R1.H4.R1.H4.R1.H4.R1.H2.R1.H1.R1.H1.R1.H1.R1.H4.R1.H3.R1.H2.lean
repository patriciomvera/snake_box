import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s14422 : Store4 := (node (node (node (node (node (lf 1138823) (lf 12819325111) (lf 69826975031351) (lf 1138823)) (node (lf 14497022105) (lf 61028197556239) (lf 3506559) (lf 14497022105)) (node (lf 61026049810471) (lf 135804250415303) (lf 135249997512726) (lf 61026049810471)) (node (lf 105015642841255) (lf 16980353181) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 13624270987) (lf 1515697) (lf 16711876792) (lf 13624270987)) (node (lf 14832607389) (lf 8781650092566125297862) (lf 8855364995867386429492) (lf 14832607389)) (node (lf 131404458746023) (lf 5973401685) (lf 115459861659686) (lf 131404458746023)) (node (lf 16711622839) (lf 1827037) (lf 16711622839) (lf 16711622839))) (node (node (lf 7600842271574581174406) (lf 113263121064070) (lf 69827243729007) (lf 7600842271574581174406)) (node (lf 100617059377319) (lf 8855378520966094717072) (lf 2015350) (lf 100617059377319)) (node (lf 16174686381) (lf 67626072694859) (lf 137450899849266) (lf 16174686381)) (node (lf 103916399648939) (lf 8389238829) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1237015) (lf 113263389532298) (lf 3375425) (lf 1237015)) (node (lf 102266259734699) (lf 6241820755) (lf 108861181181966) (lf 102266259734699)) (node (lf 434227) (lf 138003407790235) (lf 434227) (lf 434227)) (node (lf 9224218816401005428890) (lf 1974385) (lf 9224218816401005428890) (lf 9224218816401005428890)))) (node (node (node (lf 10134610055) (lf 12819292335) (lf 69277219209270) (lf 10134610055)) (node (lf 50031738724379) (lf 114912858300615) (lf 8043492070646436053020) (lf 50031738724379)) (node (lf 91277957943850287122169870) (lf 122609976631447) (lf 97866870046746) (lf 91277957943850287122169870)) (node (lf 105015642742935) (lf 8523604055) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 13758734493) (lf 1745097) (lf 140204578660539) (lf 13758734493)) (node (lf 87421577519247) (lf 8781650092566125265038) (lf 1228822) (lf 87421577519247)) (node (lf 8781442908838841073806) (lf 14564384969) (lf 97867943788586) (lf 8781442908838841073806)) (node (lf 16711622825) (lf 1810641) (lf 16711622825) (lf 16711622825))) (node (node (lf 14027202705) (lf 5436416071) (lf 140204578889951) (lf 14027202705)) (node (lf 100067236438150) (lf 6040485971) (lf 135251071254566) (lf 100067236438150)) (node (lf 1466419) (lf 121510733439179) (lf 135253218738246) (lf 1466419)) (node (lf 138001394393243) (lf 8322121772) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 47282624118807) (lf 5436448843) (lf 3457353) (lf 47282624118807)) (node (lf 1417261) (lf 120960776315090) (lf 135249460641806) (lf 1417261)) (node (lf 1499191) (lf 9224371956382669815962) (lf 1499191) (lf 1499191)) (node (lf 12685107381) (lf 132507191877809) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 13355901063) (lf 17114325167) (lf 136356019486902) (lf 13355901063)) (node (lf 102815008776339) (lf 131405666967695) (lf 6862999530218191224862) (lf 102815008776339)) (node (lf 131403519221927) (lf 135804653068487) (lf 130852219371546) (lf 131403519221927)) (node (lf 9076626847213796245654) (lf 14967070879) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 112161730035856) (lf 47834058006599) (lf 138555311210682) (lf 112161730035856)) (node (lf 999903581552459926) (lf 14027448525) (lf 1261594) (lf 999903581552459926)) (node (lf 3288719401) (lf 16711885013) (lf 130853293113386) (lf 3288719401)) (node (lf 33539064487979) (lf 8120770601) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 14161207443) (lf 118761216090310) (lf 1148555360443547838) (lf 14161207443)) (node (lf 12349415590) (lf 119861130461395) (lf 137450362978346) (lf 12349415590)) (node (lf 102816485367955) (lf 138003542139035) (lf 135253487173706) (lf 102816485367955)) (node (lf 138001528610987) (lf 69276749652046) (lf 138001528610987) (lf 138001528610987))) (node (node (lf 6715326495144419672198) (lf 1679563) (lf 3440993) (lf 6715326495144419672198)) (node (lf 12684992683) (lf 65426781003847) (lf 9076491721079005593622) (lf 12684992683)) (node (lf 30239992635415) (lf 8389369933) (lf 30239992635415) (lf 30239992635415)) (node (lf 12685058221) (lf 8120868917) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 1400971) (lf 1564857) (lf 8121147449) (lf 1400971)) (node (lf 8043618171440365453450) (lf 131406606491851) (lf 9150548917749667250206) (lf 8043618171440365453450)) (node (lf 131403384971431) (lf 9076798002144061571222) (lf 93469628776486) (lf 131403384971431)) (node (lf 8120639513) (lf 17114587343) (lf 8120639513) (lf 8120639513))) (node (node (lf 113809185431687) (lf 118211393167559) (lf 139105067049149) (lf 113809185431687)) (node (lf 30239724216359) (lf 14027432137) (lf 1622086) (lf 30239724216359)) (node (lf 11879702673) (lf 16711884953) (lf 111062620389426) (lf 11879702673)) (node (lf 67623924949035) (lf 8053653544) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 945853788618670227) (lf 6040420427) (lf 3547567) (lf 945853788618670227)) (node (lf 3087368235) (lf 119861130453138) (lf 84671925010446) (lf 3087368235)) (node (lf 102266796662930) (lf 138003676356811) (lf 137453047332946) (lf 102266796662930)) (node (lf 138001260109979) (lf 139654084813006) (lf 138001260109979) (lf 138001260109979))) (node (node (lf 7896026205551489900678) (lf 1695823) (lf 3482023) (lf 7896026205551489900678)) (node (lf 26941189349391) (lf 65426780905495) (lf 108861718052886) (lf 26941189349391)) (node (lf 65424633159703) (lf 14832853149) (lf 65424633159703) (lf 65424633159703)) (node (lf 4228341807) (lf 8322187316) (lf 4228341807) (lf 4228341807))))) (node (node (node (node (lf 1204359) (lf 12819325103) (lf 69277286588502) (lf 1204359)) (node (lf 1269787) (lf 52232104501263) (lf 8043492068447412797464) (lf 1269787)) (node (lf 61027123585067) (lf 135804250415255) (lf 137449020801046) (lf 61027123585067)) (node (lf 100617327796375) (lf 9298154428528259072156) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11476885643) (lf 104466222612656) (lf 2056315) (lf 11476885643)) (node (lf 120958896808090) (lf 8191291231262545068174) (lf 1163278) (lf 120958896808090)) (node (lf 131403384938639) (lf 5973401673) (lf 130853024677926) (lf 131403384938639)) (node (lf 12416622761) (lf 1827033) (lf 12416622761) (lf 12416622761))) (node (node (lf 7600842271574514024582) (lf 117661167575174) (lf 69826975227967) (lf 7600842271574514024582)) (node (lf 100067236446375) (lf 1728595) (lf 2048122) (lf 100067236446375)) (node (lf 11879653521) (lf 50033349713947) (lf 111063962566726) (lf 11879653521)) (node (lf 103916399648923) (lf 8322416716) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 47830836387863) (lf 119860459298954) (lf 3473729) (lf 47830836387863)) (node (lf 95669055742090) (lf 696403) (lf 111060204470286) (lf 95669055742090)) (node (lf 12349513906) (lf 9224371956933029675162) (lf 12349513906) (lf 12349513906)) (node (lf 9224227823600260169882) (lf 925807) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 11208351879) (lf 12819292319) (lf 140204310192311) (lf 11208351879)) (node (lf 50031738740763) (lf 131405666967755) (lf 6862999529118679597084) (lf 50031738740763)) (node (lf 91277957943850287122137102) (lf 135804116164807) (lf 108861986488346) (lf 91277957943850287122137102)) (node (lf 135802505322663) (lf 14967070935) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 112160656195722) (lf 1745101) (lf 139654890217690) (lf 112160656195722)) (node (lf 122606218043535) (lf 8781650092016033906830) (lf 111060741341206) (lf 122606218043535)) (node (lf 8781505959783715651726) (lf 16711885015) (lf 108863060230186) (lf 8781505959783715651726)) (node (lf 16711622809) (lf 1777873) (lf 16711622809) (lf 16711622809))) (node (node (lf 114361021636750) (lf 1477229061658452038) (lf 140204578824415) (lf 114361021636750)) (node (lf 1384489) (lf 6040502355) (lf 137450094542886) (lf 1384489)) (node (lf 3624304691) (lf 138003542139091) (lf 137452242026566) (lf 3624304691)) (node (lf 105015911276715) (lf 1957999) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 118208171532435) (lf 6241755211) (lf 3359055) (lf 118208171532435)) (node (lf 3288703019) (lf 1761367) (lf 137448483930126) (lf 3288703019)) (node (lf 65424767508531) (lf 6241869909) (lf 65424767508531) (lf 65424767508531)) (node (lf 12685107373) (lf 16175186128) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 13356032135) (lf 17114325151) (lf 139654554370230) (lf 13356032135)) (node (lf 102815008776331) (lf 122609439695047) (lf 8043591150937750011934) (lf 102815008776331)) (node (lf 131403519221903) (lf 135804116066455) (lf 135250265948186) (lf 131403519221903)) (node (lf 9076653869361651826838) (lf 14967038159) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1171471) (lf 5235081287) (lf 139654822838458) (lf 1171471)) (node (lf 999903581552459918) (lf 14027448521) (lf 1359910) (lf 999903581552459918)) (node (lf 3288703017) (lf 14564368537) (lf 135251339690026) (lf 3288703017)) (node (lf 33539064422427) (lf 8053981256) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 12013756563) (lf 1663051) (lf 1148555359906676926) (lf 12013756563)) (node (lf 12349472937) (lf 981902380739747986) (lf 130855172161606) (lf 12349472937)) (node (lf 837769598330101906) (lf 122610245066955) (lf 137452510462026) (lf 837769598330101906)) (node (lf 138001528610971) (lf 69276749652014) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 7895918115861830975622) (lf 14832738507) (lf 3473761) (lf 7895918115861830975622)) (node (lf 103365905588394) (lf 47834326425623) (lf 91269531746326) (lf 103365905588394)) (node (lf 65424633258023) (lf 14832853205) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980091061) (lf 8322482260) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 1663115) (lf 1564849) (lf 136905775325369) (lf 1663115)) (node (lf 8043618172539877081226) (lf 131405532717199) (lf 7600869301964008489006) (lf 8043618172539877081226)) (node (lf 131404458746027) (lf 9076770979996205891734) (lf 97867675353126) (lf 131404458746027)) (node (lf 12416639157) (lf 14966972575) (lf 12416639157) (lf 12416639157))) (node (node (lf 113810124955783) (lf 118210990497927) (lf 16980590780) (lf 113810124955783)) (node (lf 3087335463) (lf 16174948557) (lf 1654858) (lf 3087335463)) (node (lf 16174686383) (lf 1794139) (lf 115460666966066) (lf 16174686383)) (node (lf 67623924949019) (lf 8389533773) (lf 67623924949019) (lf 67623924949019))) (node (node (lf 237593) (lf 6040436811) (lf 3359023) (lf 237593)) (node (lf 3892674603) (lf 1744981) (lf 91268994875406) (lf 3892674603)) (node (lf 1482805) (lf 138003407855819) (lf 135255903092846) (lf 1482805)) (node (lf 138001260044443) (lf 139654084812974) (lf 138001260044443) (lf 138001260044443))) (node (node (lf 7896026205551422750854) (lf 44535523139599) (lf 3449251) (lf 7896026205551422750854)) (node (lf 61026184060971) (lf 103367511432038939215151126) (lf 111060741341206) (lf 61026184060971)) (node (lf 101717107957927) (lf 14832804045) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523341883) (lf 2023543) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 1204363) (lf 12819325087) (lf 69277286588470) (lf 1204363)) (node (lf 32437673631771) (lf 61028197523471) (lf 8855392002071987912728) (lf 32437673631771)) (node (lf 61026049810447) (lf 122609976631495) (lf 91269800181786) (lf 61026049810447)) (node (lf 135801968418983) (lf 6376087639) (lf 135801968418983) (lf 135801968418983))) (node (node (lf 13624369291) (lf 14295867593) (lf 68177976049722) (lf 13624369291)) (node (lf 1302559) (lf 8781587041621250719886) (lf 108861181181966) (lf 1302559)) (node (lf 131404458745999) (lf 8120901717) (lf 135251071254566) (lf 131404458745999)) (node (lf 16711622837) (lf 1827025) (lf 16711622837) (lf 16711622837))) (node (node (lf 1187857) (lf 117661570228358) (lf 14093884496544365527102) (lf 1187857)) (node (lf 95668787273862) (lf 50033618231379) (lf 93469628776486) (lf 95668787273862)) (node (lf 16174686377) (lf 67626072694811) (lf 115462009143366) (lf 16174686377)) (node (lf 138001394393267) (lf 8322416684) (lf 138001394393267) (lf 138001394393267))) (node (node (lf 47832447049751) (lf 119860593516682) (lf 3522881) (lf 47832447049751)) (node (lf 102266125508746) (lf 14564368595) (lf 115458251046926) (lf 102266125508746)) (node (lf 12617949362) (lf 9224371956933029609626) (lf 12617949362) (lf 12617949362)) (node (lf 4094124085) (lf 925777) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 13355835527) (lf 17114325175) (lf 139654621749462) (lf 13355835527)) (node (lf 49481915809819) (lf 114912858300559) (lf 8043591149838238384156) (lf 49481915809819)) (node (lf 97318524510375) (lf 118211661586583) (lf 111061009776666) (lf 97318524510375)) (node (lf 135801968320663) (lf 14967070927) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 112161729937546) (lf 14228750536) (lf 139654890217658) (lf 112161729937546)) (node (lf 855771350710796430) (lf 5436465229) (lf 130851950936086) (lf 855771350710796430)) (node (lf 8781505959783715618958) (lf 14564384921) (lf 111062083518506) (lf 8781505959783715618958)) (node (lf 9150418326558640242840) (lf 122060556402896) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 10403111059) (lf 14027399367) (lf 140204578824383) (lf 10403111059)) (node (lf 3288670247) (lf 120410953392339) (lf 130853293113386) (lf 3288670247)) (node (lf 3892740147) (lf 121510733439131) (lf 115462277578826) (lf 3892740147)) (node (lf 105015911276699) (lf 69826572574767) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 100615985488007) (lf 14027432139) (lf 3424599) (lf 100615985488007)) (node (lf 4094009387) (lf 65426915254355) (lf 84672461881366) (lf 4094009387)) (node (lf 65424767508519) (lf 6241869901) (lf 65424767508519) (lf 65424767508519)) (node (lf 12685107357) (lf 16175186096) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1171595) (lf 1441185969646010416) (lf 2039929) (lf 1171595)) (node (lf 120409073901723) (lf 131405532717255) (lf 8855392005370522796062) (lf 120409073901723)) (node (lf 105015105904807) (lf 9076798002144061571270) (lf 137449289236506) (lf 105015105904807)) (node (lf 9076653868811560468630) (lf 17114587351) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 42884040622095) (lf 5771952199) (lf 2072701) (lf 42884040622095)) (node (lf 999903581552427150) (lf 16174948559) (lf 1392682) (lf 999903581552427150)) (node (lf 11879702701) (lf 16711885001) (lf 137450362978346) (lf 11879702701)) (node (lf 34638576115755) (lf 8053981224) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 14161240211) (lf 50033081294923) (lf 1148553160883421374) (lf 14161240211)) (node (lf 1400875) (lf 117661972979858) (lf 137455463252086) (lf 1400875)) (node (lf 100067639189650) (lf 138003676356819) (lf 130855977467986) (lf 100067639189650)) (node (lf 102816351084699) (lf 61580100878382) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7896026205551489900690) (lf 1712333) (lf 3490145) (lf 7896026205551489900690)) (node (lf 1433647) (lf 65426781003799) (lf 93468555034646) (lf 1433647)) (node (lf 65424633258007) (lf 14832853197) (lf 65424633258007) (lf 65424633258007)) (node (lf 12684992669) (lf 8322482228) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10403045515) (lf 1548473) (lf 16712122584) (lf 10403045515)) (node (lf 12684861595) (lf 131406606491847) (lf 8855419035764380090414) (lf 12684861595)) (node (lf 131403384971407) (lf 9076798002144061472918) (lf 108862791794726) (lf 131403384971407)) (node (lf 12416639145) (lf 17114587295) (lf 12416639145) (lf 12416639145))) (node (node (lf 113811198828687) (lf 118211393151111) (lf 16980345020) (lf 113811198828687)) (node (lf 3624206375) (lf 16174948553) (lf 1720402) (lf 3624206375)) (node (lf 11879686313) (lf 51133398278219) (lf 130853829984306) (lf 11879686313)) (node (lf 67623924883483) (lf 8389533741) (lf 67623924883483) (lf 67623924883483))) (node (node (lf 696345) (lf 120410416455883) (lf 3457327) (lf 696345)) (node (lf 3892690987) (lf 5973385299) (lf 93468018163726) (lf 3892690987)) (node (lf 3825639475) (lf 120410684874907) (lf 137454926381166) (lf 3825639475)) (node (lf 9224227824150620029082) (lf 131957436039342) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 1253401) (lf 61028197556295) (lf 3359103) (lf 1253401)) (node (lf 34637770743847) (lf 119311441748167) (lf 115458787917846) (lf 34637770743847)) (node (lf 101717107859607) (lf 16980353237) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523341879) (lf 69827109511255) (lf 8523341879) (lf 8523341879))))) (node (node (node (node (lf 9799024774) (lf 17114325179) (lf 65978684325942) (lf 9799024774)) (node (lf 50029859676187) (lf 100949364644900102929432590) (lf 6641539521041959993372) (lf 50029859676187)) (node (lf 61026049777679) (lf 135804653068499) (lf 93468823470106) (lf 61026049777679)) (node (lf 135801968418967) (lf 6376054863) (lf 135801968418967) (lf 135801968418967))) (node (node (lf 13624500363) (lf 1679561) (lf 69277487677498) (lf 13624500363)) (node (lf 17044242358287) (lf 8781650092566125297806) (lf 130851414065166) (lf 17044242358287)) (node (lf 7010555477762724118670) (lf 14564384981) (lf 137450094542886) (lf 7010555477762724118670)) (node (lf 12416524441) (lf 1810649) (lf 12416524441) (lf 12416524441))) (node (node (lf 14026940559) (lf 1646665) (lf 140204578889967) (lf 14026940559)) (node (lf 100066833784966) (lf 5772050515) (lf 130853024677926) (lf 100066833784966)) (node (lf 16174686353) (lf 67626072629275) (lf 130855172161606) (lf 16174686353)) (node (lf 138001394393259) (lf 7516815404) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 47282624069655) (lf 1679437) (lf 3547567) (lf 47282624069655)) (node (lf 102266259726474) (lf 14832804051) (lf 130851414065166) (lf 102266259726474)) (node (lf 12617973941) (lf 9224362949183415074970) (lf 12617973941) (lf 12617973941)) (node (lf 8389107771) (lf 925745) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 11208417415) (lf 12819226783) (lf 139654621749430) (lf 11208417415)) (node (lf 120409073885339) (lf 131405666967751) (lf 6715425577628246376478) (lf 120409073885339)) (node (lf 131403519221931) (lf 135804116164759) (lf 115459056353306) (lf 131403519221931)) (node (lf 9076653869361651925142) (lf 17114587355) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 112161730035850) (lf 1630279) (lf 1144052860663316666) (lf 112161730035850)) (node (lf 999886538786652302) (lf 5436448841) (lf 135249997512726) (lf 999886538786652302)) (node (lf 8781505959233624260750) (lf 14564368585) (lf 115460130095146) (lf 8781505959233624260750)) (node (lf 1531963) (lf 8121098281) (lf 1531963) (lf 1531963))) (node (node (lf 12013723795) (lf 14564270279) (lf 140204310388927) (lf 12013723795)) (node (lf 11812544678) (lf 120410953375891) (lf 135251339690026) (lf 11812544678)) (node (lf 3892756531) (lf 138003542139083) (lf 130855440597066) (lf 3892756531)) (node (lf 138001528610995) (lf 69826438094895) (lf 138001528610995) (lf 138001528610995))) (node (node (lf 118209782210711) (lf 14027432139) (lf 3375457) (lf 118209782210711)) (node (lf 11879686315) (lf 65427317907539) (lf 6125012669280108625942) (lf 11879686315)) (node (lf 65425170161715) (lf 6241820749) (lf 65425170161715) (lf 65425170161715)) (node (lf 16980091067) (lf 16174940336) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1269899) (lf 1564861) (lf 991351) (lf 1269899)) (node (lf 8043492070650799079562) (lf 113813078204559) (lf 8043744273325080887326) (lf 8043492070650799079562)) (node (lf 96218744414351) (lf 8191327264458147414166) (lf 9076545766473557393434) (lf 96218744414351)) (node (lf 3825639465) (lf 14967038111) (lf 3825639465) (lf 3825639465))) (node (node (lf 42884040736783) (lf 5772001351) (lf 1024123) (lf 42884040736783)) (node (lf 1368103) (lf 14027448465) (lf 1458226) (lf 1368103)) (node (lf 11879702697) (lf 14564270233) (lf 108863597101106) (lf 11879702697)) (node (lf 32439015923739) (lf 7516782632) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 14161436819) (lf 5235114059) (lf 3514795) (lf 14161436819)) (node (lf 32438747504683) (lf 119860996235410) (lf 82472901722126) (lf 32438747504683)) (node (lf 102266662445202) (lf 122610245066907) (lf 135254024044626) (lf 102266662445202)) (node (lf 138001260109995) (lf 69276682272814) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 7896026202252887867526) (lf 1810637) (lf 3539297) (lf 7896026202252887867526)) (node (lf 26941189349415) (lf 65427317907479) (lf 97866601611286) (lf 26941189349415)) (node (lf 65425170161703) (lf 16980353243) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980091037) (lf 8053751860) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 11476787339) (lf 1548465) (lf 16712122552) (lf 11476787339)) (node (lf 14832345243) (lf 131405532684431) (lf 8043618184630142189620) (lf 14832345243)) (node (lf 105015105872015) (lf 9076798001593970114710) (lf 111061815083046) (lf 105015105872015)) (node (lf 12416639129) (lf 1585318752055656528) (lf 12416639129) (lf 12416639129))) (node (node (lf 7600842263877932630150) (lf 117661570236615) (lf 2089087) (lf 7600842263877932630150)) (node (lf 3624255527) (lf 16174948497) (lf 1949806) (lf 3624255527)) (node (lf 11879686289) (lf 52232909905995) (lf 135251876560946) (lf 11879686289)) (node (lf 94905178124558541550665754) (lf 7583932461) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 696373) (lf 119860593524939) (lf 3359035) (lf 696373)) (node (lf 102816082665643) (lf 5973385299) (lf 97866064740366) (lf 102816082665643)) (node (lf 4094074931) (lf 138003407855771) (lf 137455463252086) (lf 4094074931)) (node (lf 9224227824150619963546) (lf 139654017433774) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 14496768150) (lf 43435743043599) (lf 3383707) (lf 14496768150)) (node (lf 25841409253391) (lf 135804250415315) (lf 130851950936086) (lf 25841409253391)) (node (lf 135802102669479) (lf 14832803997) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523341855) (lf 66528440148023) (lf 8523341855) (lf 8523341855))))))
set_option maxRecDepth 524288 in
private def p14422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14420d8c0db01b203d40fc80c9018a05a4065860d05d60bb417a82ef0486091427f824704f2060c1dc83b704b614f420c83e707ca0cf40d8810a85570aac009800f08c211ea233c4d9075e142a230c2f105ea13e2155c5c708c217ec07a80dd055605a406380cb082e0f8620183b5087e0f841df846707b117ee06480c502d2102421f83df07b6172615a85c888c3171c23045f384f2102421f83de8b9b101c0b480c701960ee41da8247077e119c12043bd876a0ef41fa45c9828a0fba2e3c2f105ea171c27c85c901ea03740d785d70a1606dc23985368b93032406281690196105c2d145c785d6090c122824704f2095c2e383bf082e0eca2e3c0db01b206bc07a80c908ba05a421f8405882e10122d1c405076a10fc31f458d80260912230c0db01b206bc07a8461019115f622d825b09030bac1dd447f8b1a090223ec123018911ee17182c688f3091c13c824088ef0b6c1164473809e060c0ac4471830616f222bc0cb01ea0312192c45709010aae0d782aa854b0a942e680f50be506fe19281be88df10d4217446d88060ecc21f83e107b10eee13c8244862b105c1f983bb076503e612982c30846148c07c83150a0a0d0c22d825b05d60bc417a82790a3a171c279431583b216f40b482ab04a60c52233c27904ad1196029815688c700742fd405f80be052a230c1690555117e027815888bb10cc1ef833b0b19116e1a182ca88b300442eb43af84fe08da1cfc0250c150dae0d185a2864b11e422e42df88f611b213dc473073d0976238839e842b11bc1cf41bf88c608520dac38d04b905be00885c882d7009c132410b842a0e7c22c846481f3148428d852301f2037406c81af036206d40db80eb0a0a0c5416382cb06d60cec19f864302ea05ac2798215037e119426d846708ee0b7c13d839e81f3148c1d7816f02ea05ac27980f901d603b410a846108ca11fc233847d08b611dc085845f058e0b2c1b5833f088a100c192827b84f609a412b40f982ea13cc0b5816f0a46036c0d781b1036e14140df84db01f20854230846508fe119c23e847708be0b2c19f8445082e100a22fc2eb05de0bc417683ff0a3a0044122824304f2091c12d857d067a0e7a0dfc1bf0c1217321d7c14f035e06dc28282ab062b0bac17882f5037e14742798011048a090c0268279053a096c19d80170b62027c04c41bf85d60bc42fa851c81fb03f429c85f101fe05cc2a7854d09c615dc0d781bf05571024165843f067610ca0dfc2eb05e217d42a140fd875e14ec07e80d901ba03ac07680bf02ee05b410a846108ca11fc233845f08ee06fc1a182cb0592096417782ed06de09a41cf40fd81fe03f407b80f50a7a137c15582cb06861424324816902f213dc004804d015217f41528071065a0e4c14f83148c93102420384190c8f10fc19d833f086611140d7847d01b611fc076864588c20852155c2eb05e20bd429b84f700220aaa321c409087e10ca1d7c3af097917d614f800d04890ebe0b98577075e035c05f43af8aee06bc0b9814b0bea0cec219843f080a02f41d783c50c8310d4218463f87c20f6a31ec4f90a16173602680a90b9917d602f82c885570a7c12242a5803a17d2097c2ab074a0a92094c129043604ba31dc0f501cd18e61a0825a8c6f007c08b800b0085178e00f85e28c6b06bc0a74633804607540734631804e039a317c2f3046d18b614285828c570d0c12d4629850a08da313c60904c9189608b800b0191188e0ea81588c43008c0ed80e68c3f183c131461d86820b2a30dc16902a9186600f856a8c2f007c021461582ce055a309c1bb0ae9184613c82368c1f08ac16b460d882e101a305c35d04c9182619d82ca8c0f10dc212460582ce0552213c441084d180e1a3825a8c030d1416545ff85f208da2fec04d015201ea2fdc04d0ad517e60b4814e8b0b00242c245f782e2053a1ebc44107ad17d600480a9008517ce0d780dc8be305cc05f45ef85d608da2f6c1bd01b917ae1a38258857f0afc0a3804a84bb0ac412e45e985720dd41d645e780ae0b622f2c32907260acc1d64325864a0e7a2f1c11701cd178600c80068bbf01542ea45dd86ba098a2b3c0510acd176e01380068bb3007c00345d7809a175600b80068b9f00842e745d38376053a2e8c00f000d11a623c84688b9f002c00345bd83b216f22e6c01d0135172e0b880be8b930c3412245c7802209122e2c0550b87007400345c187320eb22dfc017005916f602981588b770de42db45b98402088a2dbc38d075916d615e83ee84bb097415145b387c60f522d8c2b30b620eb22d6c5ad042916c612782a288eb06e40a7445988b211da22bc45708ea0e7a2d7c3a3054516b623085ab88fe11f22d4c5590686154a2d3c21b01a5045608a80e68b4b073c0c081588b4707c409e82228b4309fc119459582d216522cfc2050159167618582d88b37075c0734599888e104a235c47f08d5165e07f80d88b2b06bc0ac4593835e163a2c8c057000d163e07f80dc8b1b09e412d458b814e02322c4c30d002201ea2c3c27f04b5161602880068b070bc411b458185d60b2a2bfc2f1059515f61f283b28af7041c05f457982e6052a2bbc173029d15d60b0814c8ae700340034571836e053a2b7c05702b115b6027856b8012001a2b4c015000d159e18682d88acb09f411b4563820203722b0c27d04b5) (q (ReplayFast.packedGroup 6 0xbb40cc805500a2015c1e9827d0bfe0c520ccc0b9020a040c176856903221382081c0b903fe040c05c81ff01b206641df83d504f2091417581e683ff066405c80f5018a032c1f184170769066605c8325020602e419280d905da0f2c06a83bf07aa09e412a819906e215a402a805100ae0b140ff437182520904127824d07d605b424e419981720c9406c83bf07aa0a040cc82ec864b02e41768101020a066626d81990ad109ae22f853a836309f42ff419184fa096c19d82d902b70bac2b240fd818a03240ce85a7031d02e605c81b1094e06c40c880fd0362056c2a383710321056e0d8819102b603f602a805100ae144427f80fd0a79056e13582db05ce0b941de824d082e090c1fb82eb02b60584203861b0a7909ae16b83cd0676093423f41b1832202e41fd826b0006002c009800f03620edc16c833b079d06c616b832503610f4e1f084f884d702e40c8826b07a601540288057062a0f8417c85ff0bf609fc07a812309be03740db84d887c3142c07e853687a709ac0c884b90ad2092c25143cf8972161c251426b832209ac1e7805500a2015c18a84b101fa12da135c22b045209aa1e7c3c7079b0b5c16a82fd02d90f1e14780f8877b05b41d6830505b10ede1668327063a0e8422583b3886610ac0f7843c876307cc21e41b185ae0b54116835503610c9613383248463015c0ab4191817201742aa805d032a105c0c841958016004c00784e50a8a0f9c27e4191832203d409180dd01b213941f082eb032a151417c827f0b0e13f401b85d70116143a0cac245048609e41238257077e0eca0c8c0c50192032c0b485a281d7065410c819081730bb425980eb017212fc00184b9049608c40bc84a3001212a2118c003046102e625980b9076e015402880570a2213fc1d8853c876f02e4075854706e3092c2b484e6817312cc05c837083ff13b427b81730ae102e605c805500a2015c18a817905f207fa18ac4ed05de13da05cc24b046205a40b9831502b205540d7815b01b6037420b80b907790c562b484de846307fc17582d505b20b6c19d825904b608c418a41ff83fe02fa1d8c1790ae10dc607584b885df06dc2ba42ed80ba12f2152c08b006d07fe07a81fe8333015402880570332141213dc175029d0666279851b01fb05d42b840eb896603ac006819902f202fc07f84a281d703f425f82a504ce09ac12380eb04f60912075c2790472096c19d80ea81fb017407e800d002213941d884fc81fb01742aa80fd054b095c13c8241048a091c13dc2eb082e11b207ec05d04ce1554129842307f603f420b827b077e0f041d983f3048e11da13dc0db01b206bc07a80ff08ba1394225844d053e00542b48043048a014c03580b084d7090414e822d04820b9c1728269851e0eb2125c27f0b0e08dc0d9c33b05d60b620d8c329063905b61a583550759042e17382d681db10c421e821708a903ae11482d080bb03b402e80eb0aca12e2075c2f105da0bd4177846101d6042c082825704b2138413c833b06860a94285405d82da017400980ed04ae09e4120824707c6040c22b83b682db06c402e801301da05b41df80130365079e00983e483670b2c12a83d501ea18fc064416d81b2036c07a81af019205a4204843f079e0f340b6825a8363017400982eb048a09e412b805d00260bac1218247048a09e407681b1077e0f441fe83b28363004c1758243048e004c06c80f5018a032c07b416d867610bc21a83c481ef0f8c1db40ed8362017607b84b301da0172085c25704b20374140833b068606bc31e84e082070f8c1e9825901ba0f0c21f833b035e11ba07cc24d048103b6076810101ba06bc07c825906760f8c1e183d3086a10fc21740f9820203641df80f907a903b608083e307a6100405f405d81da151c17882cb05e208dc13f84e708b6144413c833b054a13fc0bc806700ba0b1a076c0ed0586116c081800d0022139c1d884fe82071444129842307f603f407dc0530ba903b6161825308460fec17682f505de13fc00880fd009e11642b4851109ce0d0c07f858f04b202ec05f80d9036609ac134813302d903ae1f180fb020603ac076826b0215040e081844307a503ee1f180db01b20f141e381f901f60dc40f3810b84d2042c13d841908d2092c1d94467801a004426b43b181fe0b160bc80be83ff17cc11b417781fe02fa0b6c17702da042a07cc255059503de1e582c304a6108c1fd80f901fa0b140ff845b01ee06641d881690b7a119c00484ec876306640ff80bf017a101c07f83b1046a13e400484e081ef0f2c211817900d2019c07b80be83ff0bc417a84b90333004425440f78812101c16581ff033203dc32342c58796094c16183fb084603f4162845b0b25190e20383b10179164e3218417080e05a40bc84ed009e15a40ac859309b1190e2de863f82d21832162c2f1058a1184027856909c2165607f858f0807165405f42c585d6090c122824704f2096c12b82c506290c9619d825883fb101c20181fd064a11121f0c40707c205a406580c68c17105c1fb45fd84fe095a2e6c1c502ad171e0ce818e83a70d0c12c41c98392074a269c1610295074e0e982228557082c05a41b1855606c4253c00b0026003c25384ad09a60f9e13f85fe836306c42a3833d85e211ea0d8c1b1067a0f9620b85cc867b0bac17a824509fe09e412d83430bae) (ReplayFast.packedGroup 6 0x8cc123847705911bae37486eb00a61bda37cc32d00fd1bde25d86e109611bd60eb80e48de70e841d482a08de30614312413b888e04ec34a46ef823a038a376c2f30c4d1bae37386e980ae12f2373c2710dcb1aa4371c33b0af91b861a1857c8dbf0464064461184e20bcc30846dd87420e9c18b45b9871a0f8224fc2eb0b19124e12382eb08010546002815089230c34121408b8036022c1d6828904c1051e0a08147005908260e581590412039a245c293011507c60c280c282a3058c00181510d1e03940f88166890f015c0b143cf84120bb2139c003000a1b4c08c810f019216e4073408b84de09ca044c201079d021e20b83fc810b021c04284870112124a042c08b0109021e245849f010e12421e7c203079d1b6e0f680a28db30bf434582d48bbb099434b85dc877b003c0be83bd018d1b5e223842a8dab0e4405741f5805607d401641eb84fa180a018c1eb0061193600c864c8da7046432846cb80ae1b2a368c0e9035e1132367c447081d1b3608c80c48d9706140aa46c9852a099433782608607003c0c684470b32031c20783030b451b1e0c2805302a91b1602b81548d8706f42b146c186e60dec1314425886e06ec21246bf86761aa235ec01b051609bc1304627846e09e431346bb83ae08c2308c01b0c2209820f1c35b0b5a078c13246b986e60eb233fc0190b32193433f85c888cb075423246b786260044121463b829e105605f81af0c750fde1fb82eb02d2105420846b582d21662326c0f10c9909ce13983ac8d3b06ec0a6466586520992087c0ef021e038a174c0270cc90ac615882e881a3002c34e40cf81a20884067431987160c62359c11907bd1ab600786ac891b013c246469b803e1a6a346c2130d19144601185108d63015c16a4369804e098a174c3a907560acc174436786d20e841b346af801e044406446ad831a0322246c18702a90216042848c8d53006c13142fb8536099216fc4410811097612e82df05f506a60c28447081e1ab40aa8003018e06a435446ad830a1aae223840f0b32196e0d2865a8d530614223840f0cb61662353c19b03251a9634583ac8d470de405145ab86f216aa350c38b062d1a7e19980808d3b045c06243d5820a0f521cbc39701611a6e08e80e68d33090c15982448d2f098c15882648be7014c0ab819b02b1078e15881e305b217cc16b4695888e0f62349c2f308f51a4617982ca879310dc1e4468f8346066c063431f83d215ba18dc31f07460c6a346c39d016901be02b806f02b2167c10280b306121a32037c057041601bc059868d87220b62345c32f064e090a153c3a107520a9a1b1c37906c51a26106839508161152343c021052e09820cac5b5032a0fba23ec00b08f91a1614d826086570cac20e4683871a0aa21f5c2b507d51a060cf80c68cff0684111467d866a103233dc211040e18c233cc209040218c233bc3990ceb0834228467387b204ee1ef813b07dd19c632e816b0cdf0904122832987160ca2336c397077d19ae21b83f88cd30d04164466783b60262332c44d01c6080c09b82228cc70c9c18e46618026090232fc00b0246032232ec02704c1196e19584208cb30e6422943bd834e01c219bc3370779195e1c6865587260b62324c00b0c92178a329c35b05b1194607381eb01c517a608681450282031400080e286530ca42f4464f82321882326c1c701c9192e0f6808f0145192606280e30402067409e464781ce04f4071406f841601bc1cb80b48c7f0a0412d413d827a07ac111463d84720a8a30dc11901ce0004064460f857a0faa2fdc397015d17ce19385dd87260eb22e4c4470819170e1ed83df0b9203122d6c35b04c502561028391012a02c22d5c1f501450c6619382cd0631063e0f881eb043a085c0c782310631169e028830f05a9168e0d4842080830e542d1403f808200fc1cb806f0416007405845a3841a102c2284339867206ac040407980220c4c122407580ea000c03c44818032038c10180e483c70dd41bd82d6827f00bc015813f0095078601b848100d105960f0821703c5058e0b2821d02c5164e07a85b28b0306e40a6457d85c60b222b8c2eb08f511162d584448a23076c07244a785ea0b1a24ec25b04f2160412243c181b60f04212447f82e2052a174c2e9045911be00c802c88db0d0c1644469804e039413181af06761092233c02701c5117e08280dc88bb0d7402a860f004a1772226c02701c9112e00d8006888700842b5443582ce08c2217c01b04e2098220cc2f1058d1006009824287fb05d420343f3801a09021f3c0530b850f9608080be87c30dcc1b243d38042001a1e7c01301910efe10780b2877b069c04043b9865e0c9c11f437186be015416b40d781ea035c1b843b785020ed608281ff83fe03621d8c17301790dc62fc80c8864b0bac2f3431586be015416c42ed83e204d411142bb886610b41bb83b084d7105c1dc4255882e0fd20f3c2bb07dd06661788234832b0ad412041038b5a111205cc3430af901760818003017201740ca819103ce03640ff82810332138400580090a3a0b1427c419983320b1423341e7820204140cc84e1001614720ccc013001a136a0cac1950a42040405f80dd02d205e40b981af04d613f2081c0b902060bb40cc80d903ce07fe12b83bf07a9079e13e828109c215a402a805100ae0f4a0ccc0b90206))) (q (q (ReplayFast.packedGroup 6 0x5c4264420b841602ca1a7c34f04c516362c686990b6d0cce039807b06661d22248c01109211d660b084b68b730b542dc82d88eaf14ac29985830a5d1d5613f86388ea70acc15e86948ea31af41a783ac811305640aa808903d2088a36cc2bb02ad1ae6122838d0d320b5436c86b88e9f09341368261000209023a6c18702b10bee01082fa8e9701cc3a4c19f01011b3e18583148183111c36780c107b51d1e185858c8cc31984093468580421a123a2c279073d1d0e0ef82308e83075c0ac473f83ae15ba39ec17309a51cee00785da8e6b099c12c449d80061272220c20703bd0f4622083d08deb0ccc03f431f830a0c7c365443b887610f41a5837d0e6d04de06381370191196e207865b0e69190e0de81b90a11082e1058077015d16a606f800687030e0421e43cf83361bd41e7859a8a2b0bc40b98643033114360c6800f018d01ae00f806b000d0d161a285150a1e0d0428643458b520d1c1a2854c8e7311841798548822b009c0e581148e6f015c16b47278d821c9a39ac18508251a9e2b786a7046119160f281970c891cce10f80a28e63072c0eb84508e5f00ac15b8039027d1cae2e481510b311c9e19385dc8e4b0dcc193872187160eb201dc03b0135047e00f811e821f0064087447d804a11f2385c0250e150f4e00683d2841f026c107812c8bb3002c2ec4665801615a22e3c62501a2178c08f82010b8d05fe0b88454828b05140ca411f8016045c0bf811e8283009c08e829b01c60f7432e814103cd11560a78455017d192600f8648823f034408b811f0c8d0a5e0108297001a199230dc00d0c351c7e27d804f0a711c7602784f28317142c02684f8823f062c08f80c88e370bcc2b2471984fa18aa38ac27d0b0518061788600882b10542bb470d89e60134282470982e615ea0bbc17302ed078605381e08e0f000c05c43e582e20f9201ec003009a00f2380c39508a5145e0ba8516884f06f4213405980c20162332c2410cca09121f6c3ed081901660a480588dff144c02685008d0f141c02684f48cd7140c02685148ccb0a5c332868688ab03d40d78630866f05843354091840e1152035c06b012100f619b86ad007a01e41cd83be8a2f13c40b885168dd706dc0dd8534807b01e419b803d0d591b5618985f48d6f1bfc02784ed00a61bfa352c313082101ae001806a8c2f13d4028852e866f063418983370d6d01ae14f811d0bea01ac30b4337818e0cdc03a46718502050a337c1b708bd196608285b2872f06bc2ba409181220e5a23cc47901ed0c46188848b853a091223ec36104c5071e0018005038d050e08385b28117122c1ac834f011500fe2fa829f0246197c23e8143007d0246001869b023a0a7c04886168c7706dc2b1448b84ca122c13143fd882e0bd41fe41c78d0e0a5c0e3461b852e19c22fcc0030bf1164e0b8857a8943000c06bc1b70e02035c06e447784f2164a1cbc003000a0a7c34d85f5023a010c102839687df05c431d41d1800600140e843ed8822083432c42a58602090a0e8c6c10d49071e337826483431c6c028805709ed037e37580df096d05460d0842081bf1c2406f811b010605440e380510e3a13d20e3c2ef0a5d054638480df023611dc39080050aea06bc07380f502a201440e384d7023a1c9c27f41c784fe0a942c341518e12037c0b0811b0d3a001423b87210aea06bc07380f5029605a42ac81510a4205cc2ab81c70e4e15520e3c69b0b32139417583ae82a31c2406a814901be058c0b084770e4208bc05b870704e60fb438c812f0aaa09fc395411b8236015402884ec8237143c02684fc81bf037c08d8575036e12d208dc11b00aa12c208dc7090979037e002811b02a2071c38680df02c215d40a581af01ce03d439281d10e4e148a0e8c7070945037e0b085750d3a052c0d7816902ea186c29280df0a4d071e08d848708ee058436a870d0a3d054608d80550e1211dc002871f02c215d4386814b035e1c5407380f50e49046e06a870908ee08bc2a6870d0a421c64383815104e60fb413f812f0aaa0f8c0b084a081bf0014223811b021e074433f82cf038e10ac1d4827707020fbc01780df07b5046e00280e701ca04d4223811b08660b3c33f41c7886610ac0e3843c8b6b1a5409d83e90b691cb6177852c8e131cb434986e10e5e01342be870906821452397c57d0e120d04281472d88ee1a4c39484250aa61c260b082e30e111b5623b822f0e0e09cc271854f07da04bc36a472b87c61282394c4fb009a1432393c27d0b651c9613f83af00ca00da36ac3e3050a12822cfc6d50b3e1a3421943ed8bd20fb2391c27f0c551c862a6805109f51c7e2a680550a191c7617784ec8e3714ec02784fc8e3314bc290870709c917be13c85ee8e2f111c2194425868a1092384c2c90e1215d238ac5050e0e1362389c14107dd1c460dc857488ef09c423b470f85f205d4034447f82c211fa2e5c0ff0b951c360b880050c751c2e1b082648e1306bc320c33b0c820fe2383c0050c911c161ac82a8846710bc138823284e7000c139811901920674062414382861bea381c44707b51c060db80da8bf317e4063417f82fe032237fc6ff0a11192608b86490c491bfe02684f68dfb045c35646fb818a03240ce80d288ef11dc37586a90676001425e84b700aa16b437bc4b1084a130a23bc00504c208ce13c86a90676) (ReplayFast.packedGroup 6 0xa142ff4043812a00fe13c85fe807b010c01f80590d6e068401e804d00c500f601e803f0a7a013c27f404d80860ca413c81c7007e01640d08067009e135c07b81430099019e021832904f2071c01f80590342019c26f4059808600fc002814900b2046c05080af09fa1c04188814b0a4215d431d8173035e14bc2ab80e708ee01e2057c059014200fc08d80030086001402884d30aea0c440d781b709e613d40b980e70a0203d418583bb0b65028601e803f0aaa014427f405982c205340d782e30c1602141fc8301086e157a01ec0df007a00fc27c80510a8a062c02785370c26152c05080590a39028639e84d3032a152201ec00500061b2401f803d0d6e0684031c7070e3d013601f871d0a3500f601f803d00c6013408d870d05c61cf433484d30dfe0654335404d807a052400183c7007e028402684fd09e601d4032869d09a615d42818173035e05b438b8500809b00f400180510a42134c0b48173009a155a050c70700c700f400280030d9200fc27d87290a3e01442a684250e7a154c2a882a506261caa01ec00500061b2401f8273007a1cb4394403d84e600fc031868702360ce4335805d0dfe00f406084ec80c709cc38382ef0c2e00fe031803f00a612c2033c0f70286146a01fc03f096d018e01f8063096d019612782fd0485018e37480b104a6028400280030d92071c161851706520a4c0e88061010602bc12082e300c6029c24a83e3097d018e00180a1048210041f18495058e01940318067090902c60508003017212ea050c03f01be14dc02980570a16151405086e10a85028613880df000a00fc29b80570a8a1b8c131408582c20b8c26983f708f5016613982ef0a5500fe01f804381be12e201fc14900c2000c00283eb078e021401f85f5053e0fcc3398227049e08a41ca83ad00b20154167830b016201fc075841d0086033c0928113040a088c21c80a10705021602c805508f2021423f8504810b01640b0800300c20154057848705a20bac167830b0d3a113c1cb808503ee10c2227c0870abd0b46227805900060fac1e38243048a093c114827905a2180c0b684c288f3016402a84b107d609cc25084b4889f000c00283eb0d9212ea02cc00500060fac36484bb07d6016422782e30cd211fc17184a70a4a149c269819582d20652227c47f0a4101662d183eb04e6016400280030d9214b422780c108f1168e1f58273096a01641f584790182127602e84c088f305842c084c2889f15341fe855087d712fc1f5831182c20c42208c47f0a3d100627381c70a9d0fae23f84b2870309c4342429985320eb21a8c2f50c190ce61a0849c854b093c15240af8bf602bc1cd8244834f069c340412b82561bea188c00304ef052c0b480c9018e03d406584790b65013618983110d4a1b542098339089e013203ec2770459019e030800300fa019c1758243049e01fa180c641059107de0fb83808483183c1f58240832b15c42cc411182ea134a060c44701820c0433e840081ef0b8c00182c705d6090c122824704f2104407b40c180060c440608351075a0a3c3a982408183111c00187170b8606bc08885f9032a168c060441582e61052194c0030482000c002824504ca0ca4130409582d618dc04a85e28d170d241d6464b830a18f63ad815887270e4c31e437986f2192a2c6c3730d16163228bc2b101f113be28b84ee8cb7061432d406b801a01aa397c0010e5d1ce603087388b8f007c2e3451780c2145a33fc10f0cfd1636009858c8e9b0d643a8462380a6188a1f9c29f07e51c96028839c89e3013c3a64481862e1c9209cc1290272120409640cf82c6033a15ac393072a0f7a0d6c2b507bd033e06781ac89df13bc0b984f08ec705b416c4091872a0242390c3750e411cfe185823e8d771d84220c35707590c762238440858b0e2c18e83a706c9084639f83cf0d75039601181d50c6608440724107820e0b121e1c3e3078519161d286448e9f075c2cd800502ad1c060b0853a80eb058427b404d80ea01dc02680b28c8b0a64339444583f61114322445780a2003c0c1845702a90c5e1d283ab062d115e3ad856e85130a243a7441188ae16ca103c411081e081c380475b826e0324347875a8ec30b6416b875f860a0b9c1d6403f801600fa2d5c229047d00b601585ab00591d76138847c8e4f09341d6428d851a098214ec0090ad109a614e8268876b09fc1da44038202100c06e46f3802e026a2d7c3ab0b5d1ae605282eb00f51a5618583a88117006c04541e38036078a333c1d705db055c17681588cbf0b5c16a834905fe0eb2176c19b0c62113433c82ec877f111c34a867307d2079a05ac3bf00f5026601381e2812f025c05a80988be7076c34d4465804a0d84333440b808e00aa1cec30d07390ea635c82d8873b0b6400886b885470d6c16b41b5871a000c0da822d05660a8c198c2d50692179211cc5c906621caa109c5e70e4e1cda108c05302ae17cc17641dd804616f41e784648163084c058412b842e087c095416583ba059410180e2840b0844228412385ce0b4411682390e6e0ea41d383a105ae0014001805101be098c18e86f30546048c28e853708fe13e2091c65f0246102c2e141ef83de088a0f6c391016502d610280b481630e74058403183da00c2183c30705b11d6e0f4820304451d2617283ac8b6f02a403844c982ea)) (q (ReplayFast.packedGroup 6 0x57c1b982e504d1057e2f386b1047e0dcc1ab83b90e4d032e18686b10ace057c1f040c580260324062816901960832146c4e900ba137211cc3c7007a0aec0ae83cc844b12b414083e307a107ee11c803d05a9062e1868051062a062a0e0c3ff07e9025e1d0809683130a340e0415f861a0a4a05cc0130171022e14b808a82bb0b943af406780ae019a036c2b307250086010806c820706240a2409780ae0d3404b873680f700441868065044a01ec1cd810282470eb402a834d05a6025e1bf8096820716c41a68122813f005c02a83a1013e0d3404b40cd82e6052c0a7860d080a02f40af815d03f60e24066810286c300640ab42c785ea017e02f82c6866b12dc02784a8866700542b642ab801a0f9c153c0b9096106fe1a184b0821306fc084420f803e055a0f6c2e7076504d601181db0c42144409a85610676083a07bc35f03b203dc218418b8022159c186835505aa01cc199869f043207b203bc211031601da0d6c447035a1c0a0fac0a70e1d018e39585af00c504e62238717085a0ddc21e40a3827211ba01dc0a3007612f2051c03d03c500ee3ae803a805311f423280290a2100ee05184b08043014c1b0870b0042076401d83e680db00941b0870b00a601b402981d903ea0e6421941f58b7a0764155809a80db0d842de81d9000e01b404d40a385860e5405140e782e61152051c335014610bc13c8583046e0bac25181f504e210bc260822f016e12d415380e68513009c1ac40a3866a020c217827901161384051839d03eb06dc2c740a384e21aa4041808b085e09e41dd85470d7a1934138801b0d4604fa045c27100360a24045821f009607d2045c01b0146022a1ddc14309c10e761ce814309b90e9e270822709cd0e7629582270a610cd6041803906690d661788626866b0d6419a84df09ca10bc13c82a301be13742c184030c5e13a427380af09ad0cd61ac839d0a7609c421786a904f2160c19382370a7e14f417582390e9a172419a822c873b0d6425e80df05461654117842f04f21d5c193862f0a6202bc27a435989460d6429b82270a7a10bc13c814286b303bc2178279054614ac11381430a6103be01e859481cf1aa41ac801b05520eac15b815108de19ec21480ef025a039a059c21901650e560418039803609c421786a90072093a1a7c6a9069e0a2c1adc13f0e66012a04cc03d01310c9e142814281470eac1d38271014604fa09cc13901c50a9e33f86790b3100e601c802c854700f4333425f8546194c193835b04560b9c12f41f1803e1bba0f7c0510539072e01e810d830a0c240aa8159040e00040d281cb021a191c0f841b384fe0ebc12d803d03650626009864900ca090c185874704e61a640a882a70b81030e06980c282fb17a40f74117834e034a068c0d10b8e189408b801f02fa06243234277802609da1c8c2f30c390e0e17c82de860318e4180861c86f7077c10c821b04060dae06981f0828b004c36686df0232051402083da81c30dac070415782ae1d0205dc447017a02ec0b480f50b3217bc1ef437584fa18e219cc5b504590cc608081ff84fa07fa197c03d06530c2c2ce82d505ca0c941f042cf8616019434c816d059d0c961c781508623161c18883ae840f081c0ac431383d2077c10c816686230cec192415783ae0f3c0ab407783ae073c353407180e219b403b4309830a0222180c279093d0ae602b839c841706e42c7419f8dd6141a039c20b00e505462068151082501ee1868051002201ea03fc08100fe067c15c42ed8402077a174c21f02590a6632f835305ad0a2e00d802c84bf097c145829885a3006c22e82d1053e00b415b826085a30b9417385dd0bcd07de11682b303ed093e01e8568848b093c12240ab80a20c2400480ab06650aee01e83a883a3015c0e842b980a21622120c26104c60a2c120429380a2004419983910acd0a3e173875f0ec61aec2dc823e849f0b94127822c848b0a2414782410526091203dc74b00f5089602a82bb05720894127844105a50b3e01e859c857b0144004833285770dd41bd82d2854b179c35883570e910a8602b82ec853f0b9412042958232030a147c2890482097a146c01b007a001c11e842e83831b74138842f0d521794240822c827b00f4225406785da019c0e081cb027a0ba2128c3ad04a201f6173807c81db073c07686a700260f1a076c28f0852075c1ec83df057a0fa41f9866081230ecc04880ec84d70084146424582460eb20e8c2d503a20b62121c59d0616074416a41e982b207a40aa412788a2049c1ef424186a61a2a102c65f03cf19cc102845107ba086c0f34231871e1912113c295085d083613584930c19001600280010c95082613a85be839f073c2b78231041a0aea0fbc03d04120a840fb833105ad082601e865683ef1b0419783ac83e700f433a873102b107be1ed83dd07321142086c10d0382088a0e8c0130b19066e01e815702b21a9c0cd821702cd071e0138212833b03dc2154195834a059a0c5c001007a1a5207bc057087607cc2e64041808203da092c119007a06140f886df02aa05640d180010396191a07bc6770489039613f85828183003c0c18094816300f4011820901c902be24681870d55028613a822c812b00f4044c63d02a901e610181ee80cf06740d186c480c704ec1d5872a80b306140098137007a02243478154809b) (ReplayFast.packedGroup 6 0x15841a184630961031602d84ba803b016c00e852d0a5e1c6c27a8719001e141c34385d4803b12f4062805b003a12ea067c1bf04b500760ff80f5076a017426086ad003a1c6c26b401d84fa002c31584b1003a16a2062c05b097a1c4406240cd86ea1542062c55303fe03d438d87150a061ab42af405b897e0374117805b04e210bc23e86a9056200e4382405b81ba0334062805b0e22156406782ef0d2619ac2e740eb807a173a06ec0cd018a016c00d82710b5a037438880cf819e13aa06ec01b01b903360628271003615d4372852f0b5a14d40dd845d0a0d0316062805b0a52006c1f180cd09be037600585a880b708bc12980a100b603742918161007616042ae40dd845e094c05080dd0aea06e40db85270eba141206ec03b0212130a02dc0c50a52146402d852f007614d406cc2e3066d016e01d853500b610dc0b084d30a660fe40b882db0b4e13d2062c0d9045e031206cc14904a6035e11780a0819f0a1432c40cd850a0f52062c0c5019a026c06b803d030a0c24067815502b20004005865b0852112413286970551035e3738556819f06140f4837b02b1033606680c5098103360108053030a1b1c10381e90329031604d833d0979026e00d809a8143028425d86e70189032e2af81bd0a25031625b84b3018a12d425e803b00ae032c25182fb0d0a0a6c1a9826d053e0812065c0570b29031625e803b0542071c0d7833b0c0e130a050c4bb0123024425f409f86d21a8c3974091812212e204bc6c309610246259802f012e024413c842e812318bc2548335053900be2598091097a00bc29c854f013e02c4296409f80aa100a017c091097a00bc25b4091812212ea04dc27105a207dc2174091812212ca04bc3270945024625f803b0962130c1f1843707860f1413380e90d8611a425a4045808a16fa043c0b9096101fe2ea84b080fb00ac25e407b82e60b1a03bc0d70a5901ce13985e080df04c4222406d82f20b7a015c02b00cb0034127405b886e058412a404982e2174a020c02708ce113410182e902c900ae020802b0975010613882448063058413b402f86ba0094109402d820a17b2015c253005a01cc0438057005e01ec018819b005607340e181d50bbe057c0378305047a0884093402b810e094c0168073005e015c01586b10b7216aa015c08700ae094c0168073005e01ec018819b00b600640038305047a08ec0f9867307b201f413a82bf0db600aa018c02d010e094c03d8057002607440448041078e01943b0815d0e4208b40368672805f015c11c80f700fe073c000801301da01dc35382e705ca08a411586db038a0a3c0178049005500b60488253010e00b406284a30062177c00b8459012e02c40cd81af0136179c1528379049a09d4397823e8137116417580a10136027c0bc84c08137027c2c782b3099d01be0c986048063094c0438091005a031402b80cb0062179c358833b06e60f841d2819b0db6016c00c8735027d016e04d8201032608740ef4031860a094c2588087005a0314065806f0946024402b80310032001c11d807d06ca066c36d805b0143140c11284ae80b71be417580a700d2016c1a384cb02f2135202dc48300b61222018c30505fa094c043802d018a032c04880570062000411d807d075a09d40cd86db013600bc015818f00930124079403185fa094c043802d018a032c251809100ae02843b0827501f20adc0cd803105da026a050c2eb0962015c19d819b035e026c0b4858b0525026e18981548123021c01680130b22177c00c8057011205ec0c0812b02ce1d0a016c08700ae024418586950b3a1b3c358800100590246043818b0142015c06e80910bce1ac41aa834b05ca0eb41268275075208fc0cd86db0e5d024617e83050136042c04840a180ae004c12181d101120194344819d01370c640b6824d0141021e043809b0d9e0c2c16780010006167416a802d86aa0d2c17283ad049a09d439f82b70059026e25b80870316026c254409f898e0edc262409b810e062c06680eb01b208e401e8001099203f41b8835f062a027c17286f5045208ac3b083b3047a0cac067868d013607240a38049058103f625184b10b3e029c0b18759091d03760c5835f062a027c182809081b3128c25f859309650336043818b0026177c00984b101fa03d425184c1002605d40f0408784a6021c062c32f06161c9402a86950b3a0b54000834d06ae0b940918151049a1cfc134845307da086421040878e4a128c2548087018a033429e81070a7d03360b8857b097d031604380cd0a3614f42a0853f05020f5c07a80c4819b021c06681110abd0336066855b0a4a004c2ef863f068e12c2066c1750ba612c42ef80130965021e04384b707960364066855e81b305c42e585d3096212d426080170829021e043851b0a8214fc0098145018a14a407a80dd0bbe190a043c3cb020605bc29385350abe05d410680c5010e10140a7814b01ea0bdc222813301b105be0b785250a66004c2ef80fd096203d42f6416f82ea174c25885df002611d428c410384a6040c0888524821306e42b14073861a00442458072816704c40fc81e5032e042203fc30b03f501ee02b83290616057a039c16f09220044028830d00ca01ec039807f01660202159c4cd05be1342149c60d0a0104ae10f812a81db0ae402b873701da0f320afc5e70d62)))) (q (q (ReplayFast.packedGroup 6 0x12dc25984a9027a0f94006852a805312fc00ec029001603b400e402f8c7e128a00ec00b0052015c00e83610052052411780a100da00a4005805500ae0074117802f009213ec271804d0aa101b6014800b00aa0074058808d097501560058029003a015405884b100ae083c0f584c280ab002c014822f013612ea024c057021900a601484be805f009c2e7802e80870a2c1b4403f84de09aa014c01d001600a401e8191013212ea014c00b005200f40c840298052010c01f84ba808712ec00e801f00160b0c1178055023e028406684c30c26046c0bf85048053002c00e8029007e14e42a880fd09c61c242ff851f09f6003c02885e0807f002c00e822f004e00be024802704e210bc1b4828b056e0d241ad40298016007400f803f0052154c29c8551037609ec2c284fa805300fc00e800b012200a401785410a7e01b427b402f810600ba01fc00b007e12c42a980dd0086147a01fc00b003a00a404880d10a7e00fc28440d181a21174277845480ab008c02a40cd80aa187c19d86f680ab01541ae861e81230144221408d80a209c4217844b06d2003c397812d0d45012602a835d073e1a5c32a82a8808714e42a8817308c60e0c27d403f80aa110c1cf803f09ed00be073855f0a2601242804029803a00a4068851a8053007400580290aa6154428f802f096206ec13d81ef01f100be06e800a805303442938525005214140dd827b03de13ca014c05508860e7c01f84f2801712fc01e800b003a00a401783610a7500be0058029003a00bc107874103ba199c0b484b100860bcc2b28069014e138a021c66703ba12c43a08169041e010c38c84e30af6147a021c66703ba12c40eb8473020500be00584b68053010c29d80290a9a156401781eb096100be058801c8053010c29d825300520234017801d021a139414285ff0aad023600e825300861924017406d85f201b2021c08d05e6159406b8091011a033400e80430de203da066c71b0a71010e0468091003a17640838042811b12a4066801d012203c4082822f030e13c431181af09620d1408480010142159435c808c821315b409141058a820dd429c40cd8122007408580cd025204142a8855f068215b42c384e8820b15b408340f18122007407881cb0a8213dc29c86fd068218fc26f40f18212042a066c53f0e2a14e2048c22f04a600a404880a1003a047c078409184a608bc05081050053094c11780a100520074066810d09ed00a600e8253045e049c048400b807a12f4014800b0c2203de179871b025d03c6095862e8053002c25e801d0052176438d8410805300a413c862e80530074179860902d5002e014800b01e2044425e84a9022e007425d813501ed04be31484e2822f003c2ea81168223007430c84a881e303c4088801d0032001c00781238966128c33884ba81e303c4088c4fd0a060dd427d40f18c320072014c00b01e2007401d8111003a00a401d84a90966045e0c686ad0a1a003c09b811700e1044608f844309e503c607881230222135c19384f2822300740a481110082027e04f844a825b009c10b821f025a1942095c279050a19740b584eb04ce0cec30386d10791048e14e84a881e312a4066c73b0039002e00e80cd001603c4021862f04fa03f400f85d9082a147a07ec27d050a138a078c55703621532021c71b0aa1002e066801d01e200ec014800b00c2155c290850f008607d4272400b807612cc14485db001603f2078c0cd0246132407885590706155a078c4c9003a053c0d7863101ea02fc07885248247007403081050aae17fc021828509c904162e780f101fb0bcc31484e881e30a2400e40cd803a033407880fd020a12c425e81030032048c2b5871909c61c2428f4105803a03c4095855709fa148414e81048257130400e862101ea04ac14e8106825717c427940fd803a033407e84fd0213003c2f040fd81e203f425880190211048e38c855082131744081c71909f503f60788023097a001c007810881e300ec078852505121482078c0270bb6003c07e84fc819b007409180f10216040c0958009019904ae08180070253007c06641038ab207ac2a640f18246020c0a4801d024e040c2ed84430082027e138842f01e2027a093c5db001e002c27e85010c5a135a091c01d024612c4085802308c6001c00780cd0aae041429040cd820e03342af410785e218a40834123803a048c28782890a25048e00e81110207040c27e4111803a08bc2318271085e0da41588682821713f4084c5010e2a13ea083c71509c5041638484e48207009c07ec3590a0103e60f584fa818b1cdc33185e6803b12fc00e84b480b70c3c16c401d80b6007406280ed84fa096c19d815b0bcd007600e84b680b700f425e80c5003a03b402d40f78e3212c2076c4b70e2a130427881af01ed016e2b282f30951007602d801d01da00f40c8852c81db03b407e803d020612c40db866501f103f607680c5003a03f4081c4b307ca12a207ec0550cca0ed425140f7853a03e2076c05b003a0314076822f03de04bc094814902c609f425181050eb2126a076c0f701d903e622f84a281ef014400785d481db0bbc25840dd8016171200ec4bd003a016c076852d0a321c6c27a80dd09ba016c296827d0285037606e852c81db0074062871b01ee007407680c481ef0cc427940ed81ba0ed419884da81bb) (q (ReplayFast.packedGroup 6 0x282007c6130abd001e00081b300560282002c7450a09000625180210002001c02c802d0002001c0108005007a003a002c001000e008402c84b900420004003818500a605643638005010206a425d827f00e612f2000c02b010600ac0108025006e02e4013852b08ae009c29984f5009201fc00040498a660be41d7852c806f028c25a40258042115c02b82c3006e009400984ed009213ec03f8503037a027c30340498586092c00940258042035401b80b5005612e401b802100ae0124012825f0975009622b84bb0002157c28980cb0bda0094303400185f217fc13c860d013605a4000809480930c4401040378082008422e83110975009607a833b0115004e27e802b09f1003e0c281e902b204940d481df0432086c090836a800f015400384e5001e138c009805109d5004e01080370519003e00384e509d201541e5833d074d001e25e84c100260154010804d004a0124029804f00be003c0c186af018e034c0d183bd02a6024c003404f8e720cf42a5861d0a850096009804d004a0d6425c404980a611c42de81d908c20122026c01300aa0084026804f0042030402e405f89f2039427d405d89f213b43008502809f0f2c21180c1010e13e2026c04d0026018418d873900aa008402784b1068a0d9c0538497015a086410d81810185013e02f804d8026018418d803d004201842cf833d0e72142c0538351082e05a424c8155034a107a009c0550042004c04b804f0aae14bc02e80fb0ab2008404b852f044e153400981490962019c27e81a100990176113805d0a99013e2608021019a013a024c16900921b62027c021009e12a4258801305ea029c01e80690111009e01b80a3004e00dc052406982d201a2061c121018502e609280b5830a15bc365831f063a065420740a588ae015c015811901160b1435885b907c20e3c359408b8056179c15a80c480cf06f4045402780ce0a5408c80270da604540bd817d0445028e08c8632813f09c435f409b84ca0984118826d03cd025e02c80370289023e01e8156810309c435e8263011e04fa027c013009e01360c1804c806f00f40ab8001007a169408c81d70d9a03843a74021896e0084251402f888e020416b4021806e00bc0108091836612ea045c3470b1500de0178021005208bc138801b0d7a00f421786a9000e0a7c0da402f897a00bc01b809f004101de13f80738c72130a01bc021003600f4225800f013500be25e8021012e00bc01b84b1001e01cc0458076805f00840148097045e0244017827f0b061302017c55109f605d401740738042025c014822f00e6193c048800f09621c8c2a881f509f5027e26187550975026e37684a8812f0084014827100361af423e834e811709fc01e85d5019d021e20c81990b060bc420b82e105ba092414181fc81031b5c1be83b280ff037c12f407184fe180a026c0c900e2069c04083a3065a02d2010c4b90042013403e83010975008601084c280bf09c4217803d08961aa4397838d06c5008601084b6806f003c2eb402180fe022c2a2802100fe017c06a80870a8600dc223809706be07b41b8409785de142a045c07f00be021c161854301aa00dc0458091888e0c0c03186dd062e0ecc09d85af0d41022e03f8020810f01fc252803d00be01fc0f18545089609c4007847d09f20624285866f07fa06dc0a785470d6a152203fc03d00fa004c06884bb017201fa02fc03d096a12e400985e080ab000c25f4049887e1022005c00b0a5500de02a852a805f0bc420c814b07e2101a016c00b0043000c2a3401d85e6017a00bc03d0cc900362aa8003800600ac1e5801d0971000e25e83cb002e003400181dd004212c402d802e80430f2c00b800d0546000e1e58003010e025a006c4bd096a0f2c00b802d009200342598021094600f4140810104b60cec1a18037096202940ec86f28043008425d404987960122016c0210796020c01684bd011612c4017c4bb068600ba045c013079603ec00b402d8796020c009824e80430f2c00b8083001a008404540038976020c0068087005a009c09e80030026027c13880a2810f020c006806d803e01b2016c00d0162005a006c4bd096a130c00b8087001a024401680ef0d861362016c5270a0a00b426d409789860d040174091896a021c00684b3002e014c2ca84a2801b00340488253068a15f2048c00d010e12d404184c3052e025c28f400d810600341f38016810f020c04880d7010d024604d80dd0122138c2a9852d005a12c206ec08301af005c066c0530026175204dc083002e026c01e801306120f4c2a9852d0aa212c41a284268137004c1f3405b807a083a02ac05d0a9101461a0857c8063014402d4017896e005c1298049024600c40414017802e00a402a84b3011b00ec25d404980ca020a00bc029002e010601584b8802f010400b8345011a00bc25d4041802e0124046809b01a2033402040d1802604f2066c03d013d026e0468017098612c425a802d09450246014804c811b0194024c017005214dc2a586130a15005e00b80490106130c03e8341005e008c0364083805212e2024c029097612dc25c8459009a12a414b84b30b26128a00bc0290092130c25c807d0682005c017806d807a15ca024c0290976012403684b7094612cc25c84590b2612a2036c02900ab12ec026c13d002612e2024c0eb08c6) (ReplayFast.packedGroup 5 0x12ec1558004802301f4007c005007a12dc008800f016e009424e80a0804b020c1c0829d00450046007801100760e041388569053a00e40c4803f085e1aa439783ed013a0de42dd841b0c290046007829d016e020c0118011014212c437084bc804712e425e802700a2130a008c4470021003e00781ef0972130425482f902f21832007c00f0043020c01e802f03f60b3401140198b4e0c3c01880ab057a02a41f0400f896e003c25884c3037a02dc05085eb068e0f02007c05701aa02dc01280a100420b940078019008e027410480e901e6036c11081af0869008639b86b106760bac010402d803e006a013c693095500960128306803b05c400e402587460e2c192402385fe05b41488753077e08b2010c25904ce08b412382350971006e08e801701c5006600a82750815005e38181ad0e2500460298020801f00ac1284001802e0002002c4a30036000425980050972003c01d84bb00aa003c008864d0032023c01184b7082a1302011c13903b6008a008c025004e004422c82a6804f12dc25a85cb0951009601e85950969008e258834304b60964164827904ce0b6c19c402183b21b62007c4c300a212ec00780210027089c02a400f80aa12ec002822701b2152a002c005097a00a4007822f0002004c011851b014209fc072862f0a4a02bc27940238002004c00780850a4a00a421183cb010d004e007808d007600a411783af01ca0bac03184c0801f004c00780050002008c2908559041614ba011c013001e001400082330046149c3aa851e8047008c29a855301fe165c13f825b0bfa00d4074834504ce0112011c20b0eaa14b2009c0130dce006e00284bc8027003c009801b01b2154a00dc07700270004002800f00260fec290854d04fe009c12b83af04b6008c1b683850b420abc19183ef04b9004e25e80130a3e14542a8401384fe0394009400f801e08bc0008025003600b42a087550a7100b6016851f01de14b2016c27f0c7218bc31585270a6a1adc2ca4025801e001400080250a41003e1178005000200b400d822f014209fc31c825b001e1502016c22f0a76156405880a100e2143a013c54d068a161a012c53b01de14ba00dc2530141004e31c855e801f02c41a2400788fe004a002c04100020244003800500761d7404c851905de1412002c0290122001406f801b001e0a641d5826d0481003e172822b048100160028001000e003c28c87110a4d003e0028007001e14cc105855e801f0244003845d02ee067c2bb4005800e0004048800f0a4a149c0b0843709a615d40e081bb000a08da007c0070122009422e800e804b02440738006801f003c28940218002))) (q (q (ReplayFast.packedGroup 4 0x4c01185f70951004e00984b6800f0094009802b0a6e0014161801f000d004e0158083003602c425880050d3606bc02d8012803700cc00d802e806700d40198005005214e41cb869a806b009405b802b02920282019c0310056150a018c02f02820012017c0050c36020a012c0010965006e22e801a804300cc00240098a5a0024294400f801e14a200ac1490029006e0a086bd021e09c402580428033016c002401780021462004c0090a6a005c028852e802f0024002825309a605cc0b88533003213d2004c01b002e00842978029079600140198423005e14cc22380bb01be00940b481710b32103c27a82eb001208dc22d82cb04f212c419d83df0b6e1c5c36b8113035601e2012c14f004a052a017c1730afe0bc42bb83b10af202fc19f806f0811008600d801700520f2c0028033004214cc0b98577029602f4012c0b3017d008600d822f0042001200bc029000a07c408e80170052001434d81af0aee130200fc03d0539006e012800500da020c002869b035e01ac00f801b0aee1522012c0050a5601f400185310ae217d2011c03d0c31005605b80a104a600941618005002a00bc08e859b000a0ccc011402f802212d2012c011016e028425e8005002a12d4058869b042212c40d7801389860d1c3034011896e003c009800f0022) (ReplayFast.packedGroup 3 0x1a6c0d7800b0d2201d40a6400d802612e4007800d00120014001855b0a26001c2f985510abe0d04348801f0a01004e0068009000a000c035855a801f00340008556801b0004005800f0a760004004802502e6003c00280130019003e0048025001e0014011807b0951003e25b800b8012002c03680048017001425c80090016001c25d400b8002002400c84bd003e130c1c884a8801300042978017000a000c298847b05d617d400a8001001200141c0800a800f05040174001800a00040f784b30036001c015800f006600ac00a40338056020a00dc001096611fc25440138c6a1a6a003c025000a001c014869b035e)) (q (ReplayFast.packedGroup 2 0x74c12d845b08da0ab41b783870642001c143846b0429001e005800d00120d0c003857f0981002625d80310011003600084bc801700340048005000e01b425c400780020024002800b005200b434d801f035e001c2ba853a800f001c00786930a05001e0048005000e009a007c00b068212dc00480050052) (ReplayFast.packedGroup 1 0x18001000a009400384b9002212f400e84a8800b007c002400780ca0012001c021001a002c00180090686)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14422 : (runProg 5 (evenMask 217) (s14422,get4 s14422 0) p14422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h53 h57 h68 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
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
  have u16 := (R (R (R (R Z5973 u4 4) u18 18) u68 68) u82 82)
  have u80 := (R (R (R (R Z5974 u4 4) u18 18) u68 68) u82 82)
  have u64 := (R (R (R (R Z5975 u4 4) u18 18) u68 68) u82 82)
  have u128 := (R (R (R (R Z5976 u4 4) u18 18) u68 68) u82 82)
  have u70 := (R (R (R (R (R Z6717 u4 4) u6 6) u18 18) u68 68) u82 82)
  have u52 := (R (R (R (R (R Z6800 u4 4) u18 18) u68 68) u82 82) u116 116)
  have u54 := (R (R (R (R (R Z6801 u4 4) u18 18) u68 68) u82 82) u118 118)
  have u58 := (R (R (R (R (R Z6803 u4 4) u18 18) u68 68) u82 82) u122 122)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s14422 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1599 96),Z3018,(R u65 Z24 65)⟩,⟨(R (R (R Z617 u68 68) u74 74) u80 80),Z1993,Z3885,(R (R (R Z617 u68 68) u74 74) u80 80)⟩,⟨Z1161,Z2223,(R (R Z7318 u18 18) u82 82),Z1161⟩,⟨Z1397,(R u112 Z2390 112),Z1397,Z1397⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1652 96),(R (R (R Z3104 u116 116) u122 122) u128 128),(R u65 Z233 65)⟩,⟨(R u70 Z717 70),Z2024,Z5628,(R u70 Z717 70)⟩,⟨Z1192,(R u48 Z2243 48),(R (R Z7494 u18 18) u82 82),Z1192⟩,⟨(R u96 Z1446 96),(R u112 Z2472 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩⟩,⟨⟨Z351,(R (R Z1814 u97 97) u115 115),Z3222,Z351⟩,⟨Z967,Z2079,(R (R (R (R Z6804 u4 4) u18 18) u68 68) u82 82),Z967⟩,⟨(R u96 Z1242 96),Z2312,(R (R Z7521 u18 18) u82 82),(R u96 Z1242 96)⟩,⟨Z1497,(R u54 Z2754 54),Z1497,Z1497⟩⟩,⟨⟨Z512,(R (R Z1920 u97 97) u117 117),Z3614,Z512⟩,⟨(R (R Z1090 u81 81) u117 117),(R u58 Z2142 58),(R (R Z7086 u18 18) u82 82),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u58 (R u10 Z1317 10) 58),Z2341,(R u58 (R u10 Z1317 10) 58),(R u58 (R u10 Z1317 10) 58)⟩,⟨Z1517,Z2840,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1603 96),(R (R (R Z3025 u51 51) u57 57) u187 187),(R u65 Z125 65)⟩,⟨Z628,Z2004,Z5068,Z628⟩,⟨Z1172,Z2228,(R (R Z7400 u18 18) u82 82),Z1172⟩,⟨Z1403,(R u48 Z2407 48),Z1403,Z1403⟩⟩,⟨⟨(R u70 Z293 70),(R u114 (R u98 Z1752 98) 114),Z3147,(R u70 Z293 70)⟩,⟨Z761,Z2028,(R (R (R (R Z6765 u4 4) u18 18) u68 68) u82 82),Z761⟩,⟨Z1197,(R u112 Z2273 112),(R (R Z7501 u18 18) u82 82),Z1197⟩,⟨(R u96 Z1457 96),(R u112 Z2478 112),(R u96 Z1457 96),(R u96 Z1457 96)⟩⟩,⟨⟨(R u70 Z395 70),(R u52 Z1824 52),Z3249,(R u70 Z395 70)⟩,⟨(R (R Z988 u81 81) u115 115),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6816 u4 4) u68 68),(R (R Z988 u81 81) u115 115)⟩,⟨Z1254,Z2326,(R (R Z7537 u18 18) u82 82),Z1254⟩,⟨Z1502,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z1502,Z1502⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R u54 Z1927 54),Z3656,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1095,(R (R Z2185 u74 74) u122 122),(R (R Z7093 u18 18) u82 82),Z1095⟩,⟨Z1360,Z2347,Z1360,Z1360⟩,⟨(R u96 Z1546 96),Z2876,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1607 96),(R (R Z3049 u115 115) u121 121),(R u65 Z129 65)⟩,⟨Z656,Z2013,Z5236,Z656⟩,⟨Z1181,Z2232,(R (R Z7407 u18 18) u82 82),Z1181⟩,⟨Z1410,(R u112 Z2431 112),Z1410,Z1410⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z1770,(R (R Z3156 u117 117) u121 121),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z773 u80 80),(R u112 Z2058 112),(R (R (R (R Z6779 u4 4) u18 18) u68 68) u82 82),(R Z773 u80 80)⟩,⟨(R u32 Z1206 32),(R u112 Z2280 112),(R (R Z7508 u18 18) u82 82),(R u32 Z1206 32)⟩,⟨Z1471,(R u52 Z2648 52),Z1471,Z1471⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1869 u68 68) u116 116),(R Z3260 u128 128),(R u65 Z447 65)⟩,⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z6828 u4 4) u68 68),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z1286,Z2331,(R (R Z7544 u18 18) u82 82),Z1286⟩,⟨Z1507,(R (R (R Z2808 u51 51) u53 53) u183 183),Z1507,Z1507⟩⟩,⟨⟨Z559,(R u98 (R u70 Z1957 70) 98),Z3760,Z559⟩,⟨(R u70 Z1129 70),Z2203,Z7305,(R u70 Z1129 70)⟩,⟨Z1374,(R u48 Z2362 48),Z1374,Z1374⟩,⟨(R u96 Z1556 96),(R u58 Z2962 58),(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R u96 Z1644 96),(R u52 Z3061 52),(R u70 (R u65 Z226 65) 70)⟩,⟨Z669,Z2017,Z5300,Z669⟩,⟨Z1187,Z2238,(R (R Z7489 u18 18) u82 82),Z1187⟩,⟨(R u32 Z1432 32),(R u112 Z2435 112),(R u32 Z1432 32),(R u32 Z1432 32)⟩⟩,⟨⟨Z333,Z1796,Z3194,Z333⟩,⟨Z941,(R u112 Z2067 112),(R (R (R (R Z6797 u4 4) u18 18) u68 68) u82 82),Z941⟩,⟨(R u96 Z1235 96),(R u112 Z2287 112),(R (R Z7514 u18 18) u82 82),(R u96 Z1235 96)⟩,⟨Z1484,(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u180 180),Z1484,Z1484⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3339,(R Z455 u74 74)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z2135 u97 97) u121 121),(R (R Z7068 u18 18) u82 82),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1306 u81 81) u121 121),Z2335,(R (R Z7551 u18 18) u82 82),(R (R Z1306 u81 81) u121 121)⟩,⟨Z1511,(R (R Z2834 u115 115) u117 117),Z1511,Z1511⟩⟩,⟨⟨Z563,Z1977,Z3830,Z563⟩,⟨Z1151,Z2209,(R (R Z7311 u18 18) u82 82),Z1151⟩,⟨Z1380,(R u112 Z2378 112),Z1380,Z1380⟩,⟨(R u32 Z1574 32),(R (R u58 (R (R Z2971 u50 50) u57 57) 58) u186 186),(R u32 Z1574 32),(R u32 Z1574 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1600 96),(R (R (R Z3020 u51 51) u57 57) u187 187),(R u65 Z25 65)⟩,⟨Z618,Z1995,Z4932,Z618⟩,⟨Z1163,Z2225,(R (R Z7319 u18 18) u82 82),Z1163⟩,⟨Z1400,Z2399,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3105,(R u65 Z237 65)⟩,⟨(R (R Z720 u74 74) u80 80),Z2025,(R (R (R (R Z6734 u4 4) u18 18) u68 68) u82 82),(R (R Z720 u74 74) u80 80)⟩,⟨Z1193,(R u48 Z2247 48),(R (R Z7497 u18 18) u82 82),Z1193⟩,⟨(R u96 Z1450 96),(R u112 Z2473 112),(R u96 Z1450 96),(R u96 Z1450 96)⟩⟩,⟨⟨Z352,(R (R Z1815 u97 97) u115 115),Z3229,Z352⟩,⟨(R (R Z984 u81 81) u115 115),Z2083,(R (R (R (R Z6805 u4 4) u18 18) u68 68) u82 82),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1244 96),Z2313,(R (R Z7531 u18 18) u82 82),(R u96 Z1244 96)⟩,⟨Z1498,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z1498,Z1498⟩⟩,⟨⟨Z519,(R (R Z1922 u97 97) u117 117),Z3617,Z519⟩,⟨(R (R Z1091 u81 81) u117 117),(R u58 (R u10 Z2146 10) 58),(R (R Z7087 u18 18) u82 82),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z2344,(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨Z1518,(R u54 (R u52 Z2841 52) 54),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1604 96),Z3044,(R u65 Z126 65)⟩,⟨Z634,Z2006,Z5116,Z634⟩,⟨Z1173,Z2229,(R (R Z7402 u18 18) u82 82),Z1173⟩,⟨Z1404,(R u112 Z2428 112),Z1404,Z1404⟩⟩,⟨⟨(R u70 (R Z295 u66 66) 70),(R u114 (R u98 Z1755 98) 114),(R (R Z3152 u117 117) u121 121),(R u70 (R Z295 u66 66) 70)⟩,⟨Z768,Z2029,(R (R Z6771 u4 4) u68 68),Z768⟩,⟨Z1198,(R u112 Z2274 112),(R (R Z7503 u18 18) u82 82),Z1198⟩,⟨(R u96 Z1458 96),(R u112 Z2481 112),(R u96 Z1458 96),(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z1840 u4 4) u34 34),Z3251,(R (R Z404 u68 68) u80 80)⟩,⟨Z989,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6817 u4 4) u68 68),Z989⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2327,(R (R Z7538 u18 18) u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1503,Z2787,Z1503,Z1503⟩⟩,⟨⟨Z551,(R u54 Z1932 54),Z3680,Z551⟩,⟨(R u54 Z1099 54),Z2189,(R (R Z7094 u18 18) u82 82),(R u54 Z1099 54)⟩,⟨Z1364,(R u48 Z2349 48),Z1364,Z1364⟩,⟨(R u96 Z1547 96),(R (R (R Z2887 u116 116) u118 118) u128 128),(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1608 96),(R (R Z3051 u115 115) u121 121),(R u65 Z130 65)⟩,⟨Z658,Z2014,Z5242,Z658⟩,⟨Z1184,Z2235,(R (R Z7409 u18 18) u82 82),Z1184⟩,⟨Z1411,(R u112 Z2432 112),Z1411,Z1411⟩⟩,⟨⟨Z300,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z3157 u117 117) u121 121),Z300⟩,⟨(R Z774 u80 80),(R u112 Z2061 112),(R (R (R (R Z6793 u4 4) u18 18) u68 68) u82 82),(R Z774 u80 80)⟩,⟨(R u32 Z1212 32),(R u112 Z2281 112),(R (R Z7510 u18 18) u82 82),(R u32 Z1212 32)⟩,⟨Z1474,(R (R u52 (R (R Z2649 u50 50) u51 51) 52) u180 180),Z1474,Z1474⟩⟩,⟨⟨(R u65 Z449 65),Z1871,(R Z3261 u128 128),(R u65 Z449 65)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z2131 u97 97),(R (R Z6852 u4 4) u68 68),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R Z1301 u81 81),Z2332,(R (R Z7545 u18 18) u82 82),(R Z1301 u81 81)⟩,⟨Z1508,(R (R (R Z2809 u51 51) u53 53) u183 183),Z1508,Z1508⟩⟩,⟨⟨Z560,(R u70 Z1959 70),Z3761,Z560⟩,⟨(R (R Z1143 u82 82) u118 118),Z2204,(R (R Z7307 u18 18) u82 82),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1375,(R u112 Z2375 112),Z1375,Z1375⟩,⟨(R u96 Z1558 96),(R (R u58 (R (R Z2967 u50 50) u57 57) 58) u186 186),(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R u96 Z1645 96),Z3088,(R u70 (R u65 Z227 65) 70)⟩,⟨Z670,Z2019,Z5513,Z670⟩,⟨Z1189,Z2239,(R (R Z7490 u18 18) u82 82),Z1189⟩,⟨(R u96 Z1440 96),(R u112 Z2436 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩⟩,⟨⟨Z344,Z1800,(R (R (R Z3206 u118 118) u122 122) u128 128),Z344⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R u112 Z2070 112),(R (R (R (R Z6798 u4 4) u18 18) u68 68) u82 82),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1236 96),Z2295,(R (R Z7515 u18 18) u82 82),(R u96 Z1236 96)⟩,⟨Z1485,(R u54 Z2748 54),Z1485,Z1485⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3536,(R u10 (R u2 Z470 2) 10)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z2136,(R (R Z7082 u18 18) u82 82),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1307,Z2338,(R (R Z7562 u18 18) u82 82),Z1307⟩,⟨Z1512,(R (R Z2835 u115 115) u117 117),Z1512,Z1512⟩⟩,⟨⟨Z564,Z1981,Z3861,Z564⟩,⟨Z1152,Z2212,(R (R Z7312 u18 18) u82 82),Z1152⟩,⟨Z1388,(R u112 Z2385 112),Z1388,Z1388⟩,⟨(R u32 Z1576 32),Z2999,(R u32 Z1576 32),(R u32 Z1576 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1601 96),(R (R (R Z3021 u51 51) u57 57) u187 187),(R u65 Z28 65)⟩,⟨Z621,Z1996,Z5038,Z621⟩,⟨Z1164,Z2226,(R (R Z7398 u18 18) u82 82),Z1164⟩,⟨Z1401,(R u48 Z2402 48),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1749 98),(R (R (R Z3130 u53 53) u57 57) u189 189),(R u65 Z238 65)⟩,⟨Z724,Z2026,(R (R Z6739 u4 4) u68 68),Z724⟩,⟨Z1194,(R u48 Z2254 48),(R (R Z7499 u18 18) u82 82),Z1194⟩,⟨(R u96 Z1452 96),(R u112 Z2474 112),(R u96 Z1452 96),(R u96 Z1452 96)⟩⟩,⟨⟨Z353,(R (R Z1817 u97 97) u115 115),(R Z3235 u64 64),Z353⟩,⟨(R (R Z985 u81 81) u115 115),Z2084,(R (R Z6806 u4 4) u68 68),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1245 96),Z2314,(R (R Z7532 u18 18) u82 82),(R u96 Z1245 96)⟩,⟨Z1499,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z1499,Z1499⟩⟩,⟨⟨Z531,(R (R Z1923 u97 97) u117 117),Z3619,Z531⟩,⟨(R (R Z1093 u81 81) u117 117),(R u98 Z2164 98),(R (R Z7088 u18 18) u82 82),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z2345,(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨(R u32 Z1520 32),(R u54 (R u52 Z2852 52) 54),(R u32 Z1520 32),(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1605 96),(R (R Z3046 u115 115) u121 121),(R u65 Z127 65)⟩,⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z2007,Z5122,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1175,Z2230,(R (R Z7403 u18 18) u82 82),Z1175⟩,⟨Z1406,(R u112 Z2429 112),Z1406,Z1406⟩⟩,⟨⟨(R u70 (R Z296 u66 66) 70),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z3153 u117 117) u121 121),(R u70 (R Z296 u66 66) 70)⟩,⟨(R Z771 u80 80),(R u48 Z2032 48),(R (R Z6775 u4 4) u68 68),(R Z771 u80 80)⟩,⟨Z1199,(R u112 Z2275 112),(R (R Z7504 u18 18) u82 82),Z1199⟩,⟨Z1463,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z1463,Z1463⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1845 98),Z3252,(R u65 Z443 65)⟩,⟨(R u52 Z996 52),Z2110,(R (R Z6825 u4 4) u68 68),(R u52 Z996 52)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2328,(R (R Z7539 u18 18) u82 82),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1504,Z2796,Z1504,Z1504⟩⟩,⟨⟨Z555,(R u98 Z1951 98),Z3719,Z555⟩,⟨(R u54 Z1104 54),Z2192,(R (R Z7293 u18 18) u82 82),(R u54 Z1104 54)⟩,⟨Z1369,(R u48 Z2350 48),Z1369,Z1369⟩,⟨(R u96 Z1548 96),(R (R (R Z2888 u116 116) u118 118) u128 128),(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3052,(R u70 (R u65 Z221 65) 70)⟩,⟨Z660,Z2015,Z5294,Z660⟩,⟨Z1185,Z2236,(R (R Z7410 u18 18) u82 82),Z1185⟩,⟨Z1412,(R u112 Z2433 112),Z1412,Z1412⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3158,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z775 u80 80),(R u112 Z2064 112),(R (R (R (R Z6794 u4 4) u18 18) u68 68) u82 82),(R Z775 u80 80)⟩,⟨(R u96 Z1229 96),(R u112 Z2285 112),(R (R Z7511 u18 18) u82 82),(R u96 Z1229 96)⟩,⟨Z1477,(R (R u52 (R (R Z2650 u50 50) u51 51) 52) u180 180),Z1477,Z1477⟩⟩,⟨⟨(R u65 Z450 65),Z1873,(R Z3262 u128 128),(R u65 Z450 65)⟩,⟨Z1042,(R (R Z2133 u97 97) u121 121),(R (R Z6883 u4 4) u68 68),Z1042⟩,⟨(R (R Z1304 u81 81) u121 121),Z2333,(R (R Z7548 u18 18) u82 82),(R (R Z1304 u81 81) u121 121)⟩,⟨Z1509,(R (R (R Z2810 u51 51) u53 53) u183 183),Z1509,Z1509⟩⟩,⟨⟨Z561,(R u98 (R u70 Z1963 70) 98),Z3762,Z561⟩,⟨Z1148,Z2205,(R (R Z7308 u18 18) u82 82),Z1148⟩,⟨Z1376,(R u112 Z2376 112),Z1376,Z1376⟩,⟨(R u96 Z1559 96),(R (R u58 (R (R Z2968 u50 50) u57 57) 58) u186 186),(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u96 Z1648 96),(R (R (R Z3099 u116 116) u122 122) u128 128),(R u65 Z231 65)⟩,⟨(R u70 Z705 70),Z2020,Z5577,(R u70 Z705 70)⟩,⟨Z1190,Z2240,(R (R Z7492 u18 18) u82 82),Z1190⟩,⟨(R u96 Z1444 96),(R u112 Z2437 112),(R u96 Z1444 96),(R u96 Z1444 96)⟩⟩,⟨⟨Z346,Z1809,(R (R (R Z3210 u118 118) u122 122) u128 128),Z346⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R u112 Z2073 112),(R (R (R (R Z6799 u4 4) u18 18) u68 68) u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1238 96),Z2300,(R (R Z7518 u18 18) u82 82),(R u96 Z1238 96)⟩,⟨Z1486,(R u54 Z2749 54),Z1486,Z1486⟩⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z1899,Z3540,(R u10 (R u2 Z474 2) 10)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R u58 Z2139 58),(R (R Z7083 u18 18) u82 82),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u58 Z1311 58),Z2339,(R (R Z7563 u18 18) u82 82),(R u58 Z1311 58)⟩,⟨Z1515,(R (R Z2836 u115 115) u117 117),Z1515,Z1515⟩⟩,⟨⟨Z565,Z1989,Z3880,Z565⟩,⟨Z1159,Z2217,(R (R Z7313 u18 18) u82 82),Z1159⟩,⟨Z1394,(R u112 Z2386 112),Z1394,Z1394⟩,⟨(R u32 Z1579 32),Z3005,(R u32 Z1579 32),(R u32 Z1579 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1602 96),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z622,Z2002,Z5060,Z622⟩,⟨Z1167,Z2227,(R (R Z7399 u18 18) u82 82),Z1167⟩,⟨Z1402,(R u48 Z2406 48),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z239 65),(R u114 (R u98 Z1750 98) 114),(R (R (R Z3131 u53 53) u57 57) u189 189),(R u65 Z239 65)⟩,⟨Z735,Z2027,(R (R Z6744 u4 4) u68 68),Z735⟩,⟨Z1195,(R u112 Z2269 112),(R (R Z7500 u18 18) u82 82),Z1195⟩,⟨(R u96 Z1456 96),(R u112 Z2477 112),(R u96 Z1456 96),(R u96 Z1456 96)⟩⟩,⟨⟨(R u70 Z383 70),Z1818,Z3248,(R u70 Z383 70)⟩,⟨(R (R Z986 u81 81) u115 115),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6814 u4 4) u68 68),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1247 96),Z2315,(R (R Z7535 u18 18) u82 82),(R u96 Z1247 96)⟩,⟨Z1501,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z1501,Z1501⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z1924,Z3620,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u98 Z2167 98),(R (R Z7091 u18 18) u82 82),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z2346,(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u32 Z1523 32),(R u54 (R u52 Z2853 52) 54),(R u32 Z1523 32),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1606 96),(R (R Z3047 u115 115) u121 121),(R u65 Z128 65)⟩,⟨Z654,Z2009,Z5235,Z654⟩,⟨Z1178,Z2231,(R (R Z7404 u18 18) u82 82),Z1178⟩,⟨Z1409,(R u112 Z2430 112),Z1409,Z1409⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z1765,(R Z3155 u117 117),(R u70 (R Z298 u66 66) 70)⟩,⟨(R Z772 u80 80),(R u48 Z2041 48),(R (R Z6777 u4 4) u68 68),(R Z772 u80 80)⟩,⟨Z1200,(R u112 Z2279 112),(R (R Z7505 u18 18) u82 82),Z1200⟩,⟨Z1466,(R u52 Z2646 52),Z1466,Z1466⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1846 98),Z3255,(R u65 Z446 65)⟩,⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z2122,(R (R Z6827 u4 4) u68 68),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z2329,(R (R Z7542 u18 18) u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1505,Z2807,Z1505,Z1505⟩⟩,⟨⟨Z557,(R u70 Z1954 70),Z3758,Z557⟩,⟨(R u70 Z1124 70),Z2201,Z7294,(R u70 Z1124 70)⟩,⟨Z1373,(R u48 Z2359 48),Z1373,Z1373⟩,⟨(R u96 Z1549 96),(R (R (R Z2892 u116 116) u118 118) u128 128),(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R u96 Z1643 96),(R u58 (R u52 Z3054 52) 58),(R u70 (R u65 Z225 65) 70)⟩,⟨Z666,Z2016,Z5298,Z666⟩,⟨Z1186,Z2237,Z7421,Z1186⟩,⟨(R u32 Z1424 32),(R u112 Z2434 112),(R u32 Z1424 32),(R u32 Z1424 32)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u58 (R u54 Z3163 54) 58),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z936,(R u112 Z2065 112),(R (R (R (R Z6795 u4 4) u18 18) u68 68) u82 82),Z936⟩,⟨(R u96 Z1232 96),(R u112 Z2286 112),(R (R Z7513 u18 18) u82 82),(R u96 Z1232 96)⟩,⟨Z1483,(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u180 180),Z1483,Z1483⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3337,(R u65 Z452 65)⟩,⟨Z1044,(R (R Z2134 u97 97) u121 121),(R (R Z7054 u18 18) u82 82),Z1044⟩,⟨(R (R Z1305 u81 81) u121 121),Z2334,(R (R Z7550 u18 18) u82 82),(R (R Z1305 u81 81) u121 121)⟩,⟨Z1510,(R (R (R Z2813 u51 51) u53 53) u183 183),Z1510,Z1510⟩⟩,⟨⟨Z562,(R u98 (R u70 Z1968 70) 98),Z3764,Z562⟩,⟨Z1149,Z2208,(R (R Z7309 u18 18) u82 82),Z1149⟩,⟨Z1378,(R u112 Z2377 112),Z1378,Z1378⟩,⟨(R u96 Z1561 96),(R (R u58 (R (R Z2970 u50 50) u57 57) 58) u186 186),(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u96 Z1649 96),(R (R (R Z3100 u116 116) u122 122) u128 128),(R u65 Z232 65)⟩,⟨(R u70 Z706 70),Z2022,Z5603,(R u70 Z706 70)⟩,⟨Z1191,Z2241,(R (R Z7493 u18 18) u82 82),Z1191⟩,⟨(R u96 Z1445 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R u96 Z1445 96),(R u96 Z1445 96)⟩⟩,⟨⟨Z349,(R (R Z1812 u97 97) u115 115),Z3211,Z349⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R u112 Z2076 112),(R (R (R (R Z6802 u4 4) u18 18) u68 68) u82 82),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1241 96),Z2306,(R (R Z7520 u18 18) u82 82),(R u96 Z1241 96)⟩,⟨Z1489,(R u54 Z2750 54),Z1489,Z1489⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),(R (R Z1918 u97 97) u117 117),Z3589,(R u10 (R u2 Z479 2) 10)⟩,⟨Z1070,(R u10 Z2140 10),(R (R Z7084 u18 18) u82 82),Z1070⟩,⟨(R u58 Z1314 58),Z2340,(R (R Z7566 u18 18) u82 82),(R u58 Z1314 58)⟩,⟨Z1516,(R (R Z2839 u115 115) u117 117),Z1516,Z1516⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u80 80),Z1990,Z3881,(R (R (R Z613 u68 68) u74 74) u80 80)⟩,⟨Z1160,Z2218,(R (R Z7316 u18 18) u82 82),Z1160⟩,⟨Z1395,(R u112 Z2387 112),Z1395,Z1395⟩,⟨(R u32 Z1582 32),Z3009,(R u32 Z1582 32),(R u32 Z1582 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14422 ok14422)

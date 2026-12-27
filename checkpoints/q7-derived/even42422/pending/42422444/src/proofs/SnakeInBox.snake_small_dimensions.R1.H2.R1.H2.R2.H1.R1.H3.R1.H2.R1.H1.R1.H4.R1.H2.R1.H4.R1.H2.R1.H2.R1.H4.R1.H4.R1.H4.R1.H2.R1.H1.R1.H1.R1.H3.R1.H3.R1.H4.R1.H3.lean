import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s18959 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372063002007264231514) (lf 1138821) (lf 1138821)) (node (lf 12416622741) (lf 6125012663782550487052) (lf 12416622741) (lf 12416622741)) (lf 8389369885) (lf 7600761199080276983824)) (node (node (lf 82209907429036952849072140) (lf 1157506477624295438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 1098959680724090900) (lf 12685058221) (lf 12685058221)) (lf 1974445) (lf 9297870667660967264284)) (node (node (lf 85835946946058649289785356) (lf 945847189870624806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14027399365) (lf 945847189400862758) (lf 14027399365) (lf 14027399365)) (lf 9445854497302812229816) (lf 8043708244528061857822)) (node (node (lf 128105521160357) (lf 78070291742728) (lf 128105521160357) (lf 128105521160357)) (lf 134704738771141) (lf 3424553) (lf 9371765743541136310324))) (node (node (node (lf 9597722763) (lf 88520081375240) (lf 9597722763) (lf 9597722763)) (node (lf 1396149973103861798) (lf 76974001831948) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6375989279) (lf 8043564121643404345360)) (node (node (lf 117110136348821) (lf 1157559254183215118) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292335) (lf 7748515301152875118618) (lf 12819292335) (lf 12819292335)) (lf 62129856913489) (lf 8043591149838238384156)) (node (node (lf 86441664369572614550798350) (lf 141303619682346) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249052440094493458444) (lf 1098993765584617514) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 114852675792889672658288700) (lf 9150368779262130241576)) (node (node (lf 11068316686594672508940) (lf 945840589646282760) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 16577650899) (lf 3424585) (lf 9372080996614564446262))) (node (node (node (lf 112711552835723) (lf 107762944606216) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 8560036925811680657422) (lf 8120639529) (lf 8120639529)) (lf 1827033) (lf 9371927853336512643088)) (node (node (lf 10330428900450345582600) (lf 88521021407258) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548465) (lf 747687706284572708) (lf 1548465) (lf 1548465)) (lf 138555110105300) (lf 8855419025868775440412)) (node (node (lf 3489988645) (lf 141301337931858) (lf 3489988645) (lf 3489988645)) (lf 5436465169) (lf 1056889) (lf 9371783753541599313964)) (node (node (lf 105015105872015) (lf 1098969576328445960) (lf 105015105872015) (lf 105015105872015)) (lf 16711885015) (lf 3539297) (lf 9371927876426256826426))) (node (node (node (lf 43433863667727) (lf 639588121557712908) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107355) (lf 693635711441780756) (lf 12685107355) (lf 12685107355)) (lf 62129453998121) (lf 9371927857734559154200)) (node (node (lf 102814874558603) (lf 90170758610980) (lf 102814874558603) (lf 102814874558603)) (node (lf 112713432342661) (lf 1098969576328478758) (lf 112713432342661) (lf 112713432342661)) (lf 140204444672183) (lf 9371729702649489375262)) (node (node (lf 100067236446375) (lf 693631310173929480) (lf 100067236446375) (lf 100067236446375)) (lf 6040485971) (lf 3490065) (lf 8043708253324154880046)) (node (node (lf 11879702697) (lf 8187887624) (lf 11879702697) (lf 11879702697)) (lf 67626072629275) (lf 3441021) (lf 9372026965513663807564)))) (node (node (node (node (lf 13221601413) (lf 9372081032898448162936) (lf 13221601413) (lf 13221601413)) (node (lf 16443220149) (lf 6125057699778824273932) (lf 16443220149) (lf 16443220149)) (lf 14832853149) (lf 6346391609265000529936)) (node (node (lf 936845490254913678) (lf 1157516373229092878) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341815) (lf 738675009471676442) (lf 4228341815) (lf 4228341815)) (lf 16980517069) (lf 8043537106642709839900)) (node (node (lf 86322065875085) (lf 141298385141798) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035269) (lf 1098969576329035814) (lf 128107132035269) (lf 128107132035269)) (lf 69827377979451) (lf 9150566932148176764958)) (node (node (lf 1044936279962468516) (lf 693635708220506120) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 134704470204565) (lf 3457325) (lf 9372026952319524274228))) (node (node (node (lf 1155085) (lf 141296773742600) (lf 1155085) (lf 1155085)) (node (lf 12416639143) (lf 6124985643284297842702) (lf 12416639143) (lf 12416639143)) (lf 17114587355) (lf 9371765723749927010320)) (node (node (lf 954862087519273109) (lf 747686058761961492) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 516153) (lf 84669777920026) (lf 516153) (lf 516153)) (lf 13577380161131920359472) (lf 7379535384781250838556)) (node (node (lf 8191210140627843104910) (lf 1157552660737228868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758931085) (lf 134148204118058) (lf 13758931085) (lf 13758931085)) (lf 2089087) (lf 8043681228427855724584)) (node (node (lf 11611185293) (lf 84670582833160) (lf 11611185293) (lf 11611185293)) (lf 5973401685) (lf 3391821) (lf 9371846811632964010042))) (node (node (node (lf 95118293082253) (lf 17247584264) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639129) (lf 747675611656667150) (lf 12416639129) (lf 12416639129)) (lf 1810649) (lf 5829873772398985314328)) (node (node (lf 12416393365) (lf 1157552657918656538) (lf 12416393365) (lf 12416393365)) (node (lf 1515681) (lf 1044925280483098660) (lf 1515681) (lf 1515681)) (lf 138554908508340) (lf 9372026939125384740892)) (node (node (lf 99517145063557) (lf 141302814326888) (lf 99517145063557) (lf 99517145063557)) (lf 7583965257) (lf 2105593) (lf 9371756733043346669614)) (node (node (lf 104465417232526) (lf 115454224187400) (lf 104465417232526) (lf 104465417232526)) (lf 16711885001) (lf 3482023) (lf 9371864833728054919240))) (node (node (node (lf 113811198697611) (lf 738678858970333196) (lf 113811198697611) (lf 113811198697611)) (node (lf 4094124061) (lf 747678906970325012) (lf 4094124061) (lf 4094124061)) (lf 61579698176040) (lf 6346391615862070296604)) (node (node (lf 120409073901723) (lf 141298250924068) (lf 120409073901723) (lf 120409073901723)) (node (lf 112163609419908) (lf 882796793812254758) (lf 112163609419908) (lf 112163609419908)) (lf 1144050661371592886) (lf 7379535385880762466334)) (node (node (lf 1384489) (lf 76970780098568) (lf 1384489) (lf 1384489)) (lf 14631469267) (lf 3424537) (lf 9371873826633658515502)) (node (node (lf 11879653521) (lf 8188182536) (lf 11879653521) (lf 11879653521)) (lf 122060556427418) (lf 3359103) (lf 9371927887421373104206)))) (node (node (node (node (lf 122889) (lf 88521021857818) (lf 122889) (lf 122889)) (node (lf 101716973625493) (lf 747674511339733004) (lf 101716973625493) (lf 101716973625493)) (lf 14832738461) (lf 6346436645261274316816)) (node (node (lf 46731190542357) (lf 1157532865903755278) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 7748380193164053757978) (lf 4228309023) (lf 4228309023)) (lf 138554572898476) (lf 8043555121041219354652)) (node (node (lf 8117414157133615939732) (lf 141298385240102) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5235114059) (lf 1044942872669356074) (lf 5235114059) (lf 5235114059)) (lf 69277555056698) (lf 9372080983420424912926)) (node (node (lf 3087368235) (lf 945837291111350280) (lf 3087368235) (lf 3087368235)) (lf 1761367) (lf 3359031) (lf 9371846809433940754486))) (node (node (node (lf 42334217805837) (lf 141297176444936) (lf 42334217805837) (lf 42334217805837)) (node (lf 2023607) (lf 693632412906897422) (lf 2023607) (lf 2023607)) (lf 14966972575) (lf 8043681215233716191248)) (node (node (lf 14429708441) (lf 1157540562887917588) (lf 14429708441) (lf 14429708441)) (node (lf 466993) (lf 1044919783328120858) (lf 466993) (lf 466993)) (lf 68727597867061) (lf 8855274910680699322396)) (node (node (lf 270361) (lf 141300398506052) (lf 270361) (lf 270361)) (node (lf 61029271330891) (lf 107760327409732) (lf 61029271330891) (lf 61029271330891)) (lf 69826975227999) (lf 9371927866530652176424)) (node (node (lf 34637770743847) (lf 90164919828488) (lf 34637770743847) (lf 34637770743847)) (lf 5973385289) (lf 3473749) (lf 8043708259921224646714))) (node (node (node (lf 7527046286980976582794) (lf 17247879176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416524441) (lf 1044913185855193102) (lf 12416524441) (lf 12416524441)) (lf 2105561) (lf 8043483061248158040088)) (node (node (lf 50029859676187) (lf 1157559254988521498) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 90168141365284) (lf 2105505) (lf 2105505)) (lf 69827109511223) (lf 6862945487022662680606)) (node (node (lf 98967322140804) (lf 141303619682414) (lf 98967322140804) (lf 98967322140804)) (lf 14027448521) (lf 3482023) (lf 7600896323561772761134)) (node (node (lf 3288719377) (lf 107757106135048) (lf 3288719377) (lf 3288719377)) (lf 67626206978123) (lf 3408249) (lf 9371927884122838220872))) (node (node (node (lf 927837191354318991) (lf 141296640016396) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107765) (lf 81368826855444) (lf 8389107765) (lf 8389107765)) (lf 132506789159081) (lf 7379409283991684235292)) (node (node (lf 981886983952629915) (lf 91270269976614) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1687752) (lf 1044926379994988582) (lf 1687752) (lf 1687752)) (lf 66528440393817) (lf 8043618172535514284062)) (node (node (lf 57727112224777) (lf 1098955282677071880) (lf 57727112224777) (lf 57727112224777)) (lf 64327135158341) (lf 3391773) (lf 8855419035764380090414)) (node (node (lf 1491124) (lf 8559928838321111941132) (lf 1491124) (lf 1491124)) (lf 6241869901) (lf 6420151563962208682000) (lf 9372081009808703979598)))) (node (node (node (node (lf 22541666230281) (lf 134151224172660) (lf 22541666230281) (lf 22541666230281)) (node (lf 9002857885867424645268) (lf 1044912086343565324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6376087583) (lf 7600833256674315042832)) (node (node (lf 86321931657349) (lf 1157540562485264398) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325111) (lf 882790193923702810) (lf 12819325111) (lf 12819325111)) (lf 69826438094895) (lf 7600842270470639566876)) (node (node (lf 34636696870927) (lf 17247584298) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535388921925) (lf 135247849668650) (lf 44535388921925) (lf 44535388921925)) (lf 68727732084829) (lf 7379481348182792060968)) (node (node (lf 26941055131685) (lf 738675003700232200) (lf 26941055131685) (lf 26941055131685)) (lf 1777879) (lf 3473729) (lf 9298140897932261146678))) (node (node (node (lf 95117487743115) (lf 141298384551944) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639543) (lf 747675606287958030) (lf 8120639543) (lf 8120639543)) (lf 761937) (lf 8043708236831480463376)) (node (node (lf 14362591384) (lf 88520619147284) (lf 14362591384) (lf 14362591384)) (node (lf 1564849) (lf 7748380198661611896868) (lf 1564849) (lf 1564849)) (lf 139104933028053) (lf 8043681221830785957916)) (node (node (lf 1319065) (lf 141303619682378) (lf 1319065) (lf 1319065)) (node (lf 14966972559) (lf 127550731649098) (lf 14966972559) (lf 14966972559)) (lf 140754602934462) (lf 9372080988917983051816)) (node (node (lf 61026049810447) (lf 91262283989000) (lf 61026049810447) (lf 61026049810447)) (lf 5973286937) (lf 3440993) (lf 8043735281518988918842))) (node (node (node (lf 2080514063) (lf 141303753916424) (lf 2080514063) (lf 2080514063)) (node (lf 67624059232299) (lf 945833995261329422) (lf 67624059232299) (lf 67624059232299)) (lf 9445732885817342951584) (lf 9371765728147973521432)) (node (node (lf 49481915793435) (lf 747687708901818404) (lf 49481915793435) (lf 49481915793435)) (node (lf 5100863557) (lf 882796790993469478) (lf 5100863557) (lf 5100863557)) (lf 69277286588470) (lf 9371720695450234617886)) (node (node (lf 3154452519) (lf 141303619731572) (lf 3154452519) (lf 3154452519)) (lf 16174948553) (lf 3375377) (lf 9371783754641110941742)) (node (node (lf 3288670225) (lf 1107993268392067080) (lf 3288670225) (lf 3288670225)) (lf 67626341195803) (lf 3539321) (lf 9372081006510169096264))) (node (node (node (lf 26939175854093) (lf 1157559254048997388) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107381) (lf 1098959680723828756) (lf 12685107381) (lf 12685107381)) (lf 136355079848104) (lf 7895918118056491204636)) (node (node (lf 33537051025429) (lf 91270270238758) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259970569) (lf 8560235097389424853030) (lf 57729259970569) (lf 57729259970569)) (lf 113643749955258445950812216) (lf 9371783745845017919518)) (node (node (lf 101716168335525) (lf 738668406630367240) (lf 101716168335525) (lf 101716168335525)) (lf 102762089264516544363790356) (lf 3359007) (lf 9298239972726016966702)) (node (node (lf 33538661720085) (lf 6124985642184786214924) (lf 33538661720085) (lf 33538661720085)) (lf 8389369941) (lf 6198808649475800924176) (lf 9372026971011221946454))))) (node (node (node (node (node (lf 1130628) (lf 9372081016405773746266) (lf 1130628) (lf 1130628)) (node (lf 16443187381) (lf 693631311247785996) (lf 16443187381) (lf 16443187381)) (lf 14832853205) (lf 8043483056850111528976)) (node (node (lf 82209907429036952849072136) (lf 725164211931660302) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 6125057707475405668378) (lf 16980091061) (lf 16980091061)) (lf 2072781) (lf 9371657643955939688476)) (node (node (lf 85837127663781805736280084) (lf 1157540564095877158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270277) (lf 1044926380397887526) (lf 14564270277) (lf 14564270277)) (lf 9445854497302006923448) (lf 8043735266125826129950)) (node (node (lf 828759099802173604) (lf 945833992576417800) (lf 828759099802173604) (lf 828759099802173604)) (lf 119311307415701) (lf 3506473) (lf 8043618184630142189620))) (node (node (node (lf 10403029131) (lf 76974471086088) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570728486) (lf 945832894944395276) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8523603999) (lf 8855220860888101011472)) (node (node (lf 117110136283269) (lf 1157560353694859278) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226783) (lf 882790197547794458) (lf 12819226783) (lf 12819226783)) (lf 62129856913457) (lf 6863008536317934354460)) (node (node (lf 10551960982613844549646) (lf 141303753916458) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12249052440094493409292) (lf 1108000964973576234) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 14020102025499227422780) (lf 9371729708147047514152)) (node (node (lf 11068316686594672459788) (lf 1044919782924828680) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 16577716439) (lf 3457353) (lf 8043681238323460374586))) (node (node (node (lf 86321394720901) (lf 141300398063624) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639513) (lf 747675610851360782) (lf 8120639513) (lf 8120639513)) (lf 1827025) (lf 9372026932528314974224)) (node (node (lf 10330573028833030774804) (lf 141297579540506) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548449) (lf 882795691481841700) (lf 1548449) (lf 1548449)) (lf 138555110105268) (lf 9150566931048665137180)) (node (node (lf 3490021413) (lf 1157559258746617938) (lf 3490021413) (lf 3490021413)) (lf 5436448841) (lf 1056881) (lf 9371927868729675431980)) (node (node (lf 855780697969049742) (lf 91267652698120) (lf 855780697969049742) (lf 855780697969049742)) (lf 14564384921) (lf 3408241) (lf 9298239979323086733370))) (node (node (node (lf 113809185431691) (lf 1157506477490077708) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819325083) (lf 738671705568083988) (lf 12819325083) (lf 12819325083)) (lf 66527500509225) (lf 9372026936926361485336)) (node (node (lf 120409073885339) (lf 141298250629156) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111478853765) (lf 91267652730918) (lf 117111478853765) (lf 117111478853765)) (lf 136905775308983) (lf 8043591150937750011934)) (node (node (lf 11678318759) (lf 738667307118723080) (lf 11678318759) (lf 11678318759)) (lf 6040502355) (lf 3522833) (lf 8855364992568851546158)) (node (node (lf 11879702673) (lf 115456103563272) (lf 11879702673) (lf 11879702673)) (lf 122060556427474) (lf 3473789) (lf 9372062994310682837068)))) (node (node (node (node (lf 11074183301) (lf 10805583880) (lf 11074183301) (lf 11074183301)) (node (lf 12148056213) (lf 747674506776330252) (lf 12148056213) (lf 12148056213)) (lf 14832804045) (lf 6862900443329807499280)) (node (node (lf 936845490254913676) (lf 88520215838734) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228341807) (lf 747682203357724698) (lf 4228341807) (lf 4228341807)) (lf 16980517037) (lf 9371702679952213475356)) (node (node (lf 103914386186389) (lf 1157559255793827878) (lf 103914386186389) (lf 103914386186389)) (node (lf 1044953874766045380) (lf 1098969576731738150) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 68727731871803) (lf 9298140884738121613342)) (node (node (lf 1044936280432255142) (lf 81366679191560) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 9003002018649834406084) (lf 3506477) (lf 9372080995515052818484))) (node (node (node (lf 24740957921293) (lf 81366075211784) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564855) (lf 9002677718788222386190) (lf 1564855) (lf 1564855)) (lf 14967038159) (lf 8043618164838932889616)) (node (node (lf 954862087250813060) (lf 1157532866306408468) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 516145) (lf 1098962979258974234) (lf 516145) (lf 516145)) (lf 1153054011328954544) (lf 7527109337371195686940)) (node (node (lf 1318945) (lf 141300398407748) (lf 1318945) (lf 1318945)) (node (lf 990906280989720716) (lf 134148606820394) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827243729007) (lf 9371846801737359360040)) (node (node (lf 846773498580074636) (lf 747687700647411720) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973401673) (lf 3457357) (lf 8043699252721969889338))) (node (node (node (lf 95118293049477) (lf 141301337702408) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 882783596853936142) (lf 16711622839) (lf 16711622839)) (lf 1810641) (lf 6198808653873847435288)) (node (node (lf 972878685320454292) (lf 88521021702170) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105529) (lf 90167335796772) (lf 2105529) (lf 2105529)) (lf 1135043461982617780) (lf 9372062967922403770396)) (node (node (lf 99517413499013) (lf 1157559260223012968) (lf 99517413499013) (lf 99517413499013)) (lf 5436416017) (lf 2105585) (lf 7896026214343152943150)) (node (node (lf 855780697969049742) (lf 127550328487944) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711884953) (lf 3506545) (lf 9150539933640156676168))) (node (node (node (lf 783713206245908618) (lf 1157515273583230988) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107771) (lf 7748380189865518874644) (lf 8389107771) (lf 8389107771)) (lf 65977744687144) (lf 6420178592157042720796)) (node (node (lf 120409073868939) (lf 1157559255659610148) (lf 120409073868939) (lf 120409073868939)) (node (lf 116561655931012) (lf 9002893904764476096550) (lf 116561655931012) (lf 116561655931012)) (lf 139654554370230) (lf 7527109338470707314718)) (node (node (lf 22542605918217) (lf 945832893064773640) (lf 22542605918217) (lf 22542605918217)) (lf 14631485651) (lf 3490073) (lf 8855401021365870575662)) (node (node (lf 16174686377) (lf 134148606820360) (lf 16174686377) (lf 16174686377)) (lf 120960977617050) (lf 3383707) (lf 9150666037728258162766)))) (node (node (node (node (lf 319497) (lf 10805583914) (lf 319497) (lf 319497)) (node (lf 134702591025317) (lf 9002758782482003574796) (lf 134702591025317) (lf 134702591025317)) (lf 16980353181) (lf 6420223621556246741008)) (node (node (lf 46732801155093) (lf 88520216100878) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 8560036932408750424090) (lf 8523341879) (lf 8523341879)) (lf 69826572574799) (lf 9297933718055750565916)) (node (node (lf 8117414157133615939724) (lf 107762944606250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6040420427) (lf 115454224449578) (lf 6040420427) (lf 6040420427)) (lf 68177976049722) (lf 7527046293573482151976)) (node (node (lf 3892674603) (lf 81371242594312) (lf 3892674603) (lf 3892674603)) (lf 1540295950055702615) (lf 3424567) (lf 9371864823832450269238))) (node (node (node (lf 24191134990349) (lf 88521021014024) (lf 24191134990349) (lf 24191134990349)) (node (lf 12819292327) (lf 7748326143371455447054) (lf 12819292327) (lf 12819292327)) (lf 778333) (lf 9371846788543219826704)) (node (node (lf 14429905049) (lf 1157552657516003348) (lf 14429905049) (lf 14429905049)) (node (lf 1056825) (lf 747687700915863588) (lf 1056825) (lf 1056825)) (lf 66528305913909) (lf 9150422815860589019164)) (node (node (lf 270353) (lf 141301337702474) (lf 270353) (lf 270353)) (node (lf 61028197556239) (lf 9002956971651933814852) (lf 61028197556239) (lf 61028197556239)) (lf 115457138711704186634616894) (lf 9150666016837537234984)) (node (node (lf 25841409253391) (lf 945846087204503560) (lf 25841409253391) (lf 25841409253391)) (lf 8120901717) (lf 3359063) (lf 8855364999165921312826))) (node (node (node (lf 7527046286980775231620) (lf 134151224066056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622825) (lf 78073513197582) (lf 16711622825) (lf 16711622825)) (lf 1777825) (lf 6862900447727854010392)) (node (node (lf 50031738724379) (lf 1107974029354909722) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445588753034933305504) (lf 945846089083928612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66528440148023) (lf 8043537107742221467678)) (node (node (lf 98967590576260) (lf 141303753916526) (lf 98967590576260) (lf 98967590576260)) (lf 16174948559) (lf 3514795) (lf 8043618181331607306286)) (node (node (lf 7583703087) (lf 945863679390810120) (lf 7583703087) (lf 7583703087)) (lf 52232909905995) (lf 3424633) (lf 9372026963314640552008))) (node (node (node (lf 927837191354310794) (lf 1157540562351046668) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094009373) (lf 945837291111530516) (lf 4094009373) (lf 4094009373)) (lf 136904835670185) (lf 7526983236581629083676)) (node (node (lf 981886983952621706) (lf 141298384584742) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1753288) (lf 1098969576328740902) (lf 1753288) (lf 1753288)) (lf 66528440393785) (lf 8855274911780210950174)) (node (node (lf 89464347826477860678582280) (lf 76974001324040) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734814781461) (lf 3440925) (lf 9298140893534214635566)) (node (node (lf 1523892) (lf 639588120282644492) (lf 1523892) (lf 1523892)) (lf 8389369947) (lf 8043465042451602014224) (lf 9371927890719907987540)))) (node (node (node (node (lf 40133852274697) (lf 141303753916449) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 1098955282677317644) (lf 1499191) (lf 1499191)) (lf 6376054863) (lf 9371720687753653223440)) (node (node (lf 99516071190661) (lf 1157552657113350158) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819325103) (lf 84667361738778) (lf 12819325103) (lf 12819325103)) (lf 69276749652014) (lf 8043564128240474112028)) (node (node (lf 52228882915343) (lf 141301337702442) (lf 52228882915343) (lf 52228882915343)) (node (lf 51132458688581) (lf 8187887658) (lf 51132458688581) (lf 51132458688581)) (lf 68727732084797) (lf 7600842277067709333544)) (node (node (lf 33538124898341) (lf 747682203089190920) (lf 33538124898341) (lf 33538124898341)) (lf 14967038163) (lf 3506497) (lf 9371927874227233570870))) (node (node (node (lf 112709673787531) (lf 10804871176) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639449) (lf 7231871352502177021966) (lf 3825639449) (lf 3825639449)) (lf 729169) (lf 8043735258429244735504)) (node (node (lf 14362787992) (lf 747686059164614682) (lf 14362787992) (lf 14362787992)) (node (lf 1564833) (lf 747687705479266340) (lf 1564833) (lf 1564833)) (lf 139104933028021) (lf 8043699236229295472668)) (node (node (lf 1319057) (lf 141303753916490) (lf 1319057) (lf 1319057)) (node (lf 122059751022734) (lf 8188182602) (lf 122059751022734) (lf 122059751022734)) (lf 2105473) (lf 7527055302971760164908)) (node (node (lf 34637770711055) (lf 91264431472648) (lf 34637770711055) (lf 34637770711055)) (lf 8120901657) (lf 3473761) (lf 8855419042361449857082))) (node (node (node (lf 25840603766799) (lf 10805526536) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232283) (lf 1044913186258354190) (lf 67624059232283) (lf 67624059232283)) (lf 1908841) (lf 8043618169236979400728)) (node (node (lf 49481915809819) (lf 90170758348836) (lf 49481915809819) (lf 49481915809819)) (node (lf 5637734469) (lf 91264431505446) (lf 5637734469) (lf 5637734469)) (lf 65978684325942) (lf 6862972508620426952734)) (node (node (lf 3691323431) (lf 135250735743094) (lf 3691323431) (lf 3691323431)) (lf 1728595) (lf 3408145) (lf 8855337970971087274030)) (node (node (lf 7583703081) (lf 107760327360520) (lf 7583703081) (lf 7583703081)) (lf 67626072694859) (lf 3375485) (lf 9371873843126332932172))) (node (node (node (lf 44531361898509) (lf 1157560353560641548) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 1107966880112787476) (lf 12685107373) (lf 12685107373)) (lf 1117024664621220008) (lf 8043492070646436053020)) (node (node (lf 51129237069845) (lf 141298384846886) (lf 51129237069845) (lf 51129237069845)) (node (lf 12101532535098593321028) (lf 945847188595556390) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 113643749955257345633878072) (lf 8043681222930297585694)) (node (node (lf 128104447402149) (lf 747675606019325960) (lf 128104447402149) (lf 128104447402149)) (lf 102762974726248130400632852) (lf 3408159) (lf 9372026949020989390894)) (node (node (lf 64324987297813) (lf 666609713483513868) (lf 64324987297813) (lf 64324987297813)) (lf 6241820701) (lf 6346382602065745772560) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 10000375941) (lf 9372063014101892137072) (lf 10000375941) (lf 10000375941)) (node (lf 12685058213) (lf 693631313395269644) (lf 12685058213) (lf 12685058213)) (lf 14832853197) (lf 9371648630159615164432)) (node (node (lf 82209907429036952849055752) (lf 738678859104550926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 738675006250450970) (lf 12684992669) (lf 12684992669)) (lf 2072749) (lf 6346436651858344083484)) (node (node (lf 85837127663781805736280076) (lf 1157552658723962918) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012101) (lf 9003056034351061729318) (lf 15638012101) (lf 15638012101)) (lf 9445854496202495295672) (lf 8043744273325080887326)) (node (node (lf 8560118009301034123428) (lf 1098956382188716040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 134705007206597) (lf 3522857) (lf 9371864822732938641460))) (node (node (node (lf 10403045515) (lf 141296639508488) (lf 10403045515) (lf 10403045515)) (node (lf 12416639143) (lf 9002956940865608237068) (lf 12416639143) (lf 12416639143)) (lf 14967070935) (lf 9371729694952907980816)) (node (node (lf 810733705035423876) (lf 141296774627342) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 17114325167) (lf 945840589646675994) (lf 17114325167) (lf 17114325167)) (lf 13577380161132323012656) (lf 8043600157037493141532)) (node (node (lf 10671579279) (lf 17247977514) (lf 10671579279) (lf 10671579279)) (node (lf 14027432133) (lf 115456908869674) (lf 14027432133) (lf 14027432133)) (lf 14020102025498824769596) (lf 9371765736944066543656)) (node (node (lf 11879686309) (lf 1098962979258581000) (lf 11879686309) (lf 11879686309)) (lf 1827031) (lf 3490121) (lf 9150485882748046737466))) (node (node (node (lf 95117487743109) (lf 10805133320) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416639157) (lf 9002758783581515202574) (lf 12416639157) (lf 12416639157)) (lf 2105567) (lf 9372062961325334003728)) (node (node (lf 10330573028833030774792) (lf 945844442769276954) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105533) (lf 90164919877668) (lf 2105533) (lf 2105533)) (lf 1135043461982617780) (lf 9298140883638609985564)) (node (node (lf 99517413531813) (lf 1157560358258262098) (lf 99517413531813) (lf 99517413531813)) (lf 7583965261) (lf 2105599) (lf 9372026947921477763116)) (node (node (lf 104465417232550) (lf 107756703268872) (lf 104465417232550) (lf 104465417232550)) (lf 14564368585) (lf 3441009) (lf 9372026955618059157562))) (node (node (node (lf 96217938911371) (lf 725164211797442572) (lf 96217938911371) (lf 96217938911371)) (node (lf 104466222637210) (lf 747678904822841364) (lf 104466222637210) (lf 104466222637210)) (lf 65978214719560) (lf 9372080980121890029592)) (node (node (lf 102815008776331) (lf 1044925284308811812) (lf 102815008776331) (lf 102815008776331)) (node (lf 117111747289221) (lf 882796791396335654) (lf 117111747289221) (lf 117111747289221)) (lf 139654621749462) (lf 6863008537417445982238)) (node (node (lf 12215189671) (lf 76968632614920) (lf 12215189671) (lf 12215189671)) (lf 120410953392339) (lf 3375385) (lf 9150512897748741242926)) (node (node (lf 16174686383) (lf 115456908869640) (lf 16174686383) (lf 16174686383)) (lf 999920078253867162) (lf 3506557) (lf 9372081008709192351820)))) (node (node (node (node (lf 13221666949) (lf 88520082333708) (lf 13221666949) (lf 13221666949)) (node (lf 16443154597) (lf 747674508923813900) (lf 16443154597) (lf 16443154597)) (lf 16980353237) (lf 7526983229984559317008)) (node (node (lf 1220629) (lf 141296773971982) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 7231871359099246788634) (lf 4228341791) (lf 4228341791)) (lf 16174915757) (lf 6420241642551826022428)) (node (node (lf 121506572230797) (lf 1157560355305472038) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 107757106135082) (lf 50033081294923) (lf 50033081294923)) (lf 69827243499579) (lf 9371927861033094037534)) (node (node (lf 1044936280432255140) (lf 882786895388639240) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 8117540287063797563540) (lf 3391797) (lf 8043618185729653817398))) (node (node (node (lf 42333143965709) (lf 88520618311688) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499303) (lf 666610818363850766) (lf 1499303) (lf 1499303)) (lf 14967038111) (lf 9297996761853464100880)) (node (node (lf 954862087519248516) (lf 88520618754068) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499769) (lf 1107970178647932954) (lf 499769) (lf 499769)) (lf 2007157) (lf 7822257242551085383708)) (node (node (lf 270367) (lf 1157559257807093828) (lf 270367) (lf 270367)) (node (lf 1695823) (lf 945863679390859332) (lf 1695823) (lf 1695823)) (lf 69827243663455) (lf 9371864816135868874792)) (node (node (lf 1433647) (lf 90162772344840) (lf 1433647) (lf 1433647)) (lf 8120901719) (lf 3490125) (lf 9298077849736501100602))) (node (node (node (lf 112710479093893) (lf 141302814277640) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622761) (lf 78070291972110) (lf 12416622761) (lf 12416622761)) (lf 2105565) (lf 6346382606463792283672)) (node (node (lf 1269787) (lf 141297579835418) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 945846087204814884) (lf 1450145) (lf 1450145)) (lf 2023543) (lf 9372080982320913285148)) (node (node (lf 98967590600869) (lf 1157560359734657128) (lf 98967590600869) (lf 98967590600869)) (lf 7583965201) (lf 3416479) (lf 9150404811357684154414)) (node (node (lf 104465350049934) (lf 135247849406472) (lf 104465350049934) (lf 104465350049934)) (lf 1794139) (lf 3539313) (lf 8855419050058031251528))) (node (node (node (lf 927828394321764490) (lf 747686058225090572) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094074925) (lf 9002758786880050085908) (lf 4094074925) (lf 4094074925)) (lf 136905372803273) (lf 6641539521041959993372)) (node (node (lf 837756402579759242) (lf 90170759004196) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 116561924366468) (lf 882796794617561126) (lf 116561924366468) (lf 116561924366468)) (lf 2039929) (lf 7600896314765679738910)) (node (node (lf 57727112241189) (lf 1044912086343319560) (lf 57727112241189) (lf 57727112241189)) (lf 1744981) (lf 3522841) (lf 9150548926545760272430)) (node (node (lf 12550856885) (lf 6124958620587021942796) (lf 12550856885) (lf 12550856885)) (lf 122060489244826) (lf 3539327) (lf 9298239990318203011150)))) (node (node (node (node (lf 319503) (lf 141302814277665) (lf 319503) (lf 319503)) (node (lf 103915996881045) (lf 747674512145039372) (lf 103915996881045) (lf 103915996881045)) (lf 6376087639) (lf 8043537100045640073232)) (node (node (lf 46732801187861) (lf 141296774234126) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 9002758790178584969242) (lf 8523341871) (lf 8523341871)) (lf 69826572574767) (lf 9371720694350722990108)) (node (node (lf 8117414157133615890572) (lf 141300398063658) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6040436811) (lf 127550328750122) (lf 6040436811) (lf 6040436811)) (lf 69277487677498) (lf 8043555127638289121320)) (node (node (lf 3892690987) (lf 1098959680723648520) (lf 3892690987) (lf 3892690987)) (lf 14564384979) (lf 3408193) (lf 9371873831031705026614))) (node (node (node (lf 41784394874893) (lf 90170758299656) (lf 41784394874893) (lf 41784394874893)) (node (lf 16577388711) (lf 6125057700878335901710) (lf 16577388711) (lf 16577388711)) (lf 778329) (lf 7600977371862391160848)) (node (node (lf 14429905055) (lf 1157559254585868308) (lf 14429905055) (lf 14429905055)) (node (lf 96718788214909369626001440) (lf 7231871364596804927524) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727329169461) (lf 9297996768450533867548)) (node (node (lf 1319071) (lf 141302814277706) (lf 1319071) (lf 1319071)) (node (lf 61029271330831) (lf 945863682075279428) (lf 61029271330831) (lf 61029271330831)) (lf 115457138711704186097745982) (lf 9372026945722454507560)) (node (node (lf 61026049810471) (lf 90167335747592) (lf 61026049810471) (lf 61026049810471)) (lf 5973385241) (lf 3375457) (lf 9298086856935755857978))) (node (node (node (lf 7527046286980976582788) (lf 141303619682312) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622809) (lf 78073513459726) (lf 16711622809) (lf 16711622809)) (lf 2105553) (lf 8043492068447412797464)) (node (node (lf 50031738740763) (lf 88521021800474) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 9076743930354720194596) (lf 1613893) (lf 1613893)) (lf 69826975031351) (lf 6862963501421172195358)) (node (node (lf 1368103) (lf 17247977582) (lf 1368103) (lf 1368103)) (lf 14027448465) (lf 3547567) (lf 8855274920576303972398)) (node (node (lf 3288702993) (lf 107759522054152) (lf 3288702993) (lf 3288702993)) (lf 67626341195851) (lf 3449251) (lf 9298276015816687157320))) (node (node (node (lf 1187857) (lf 1157552656979132428) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1044916484390076436) (lf 8389107757) (lf 8389107757)) (lf 136355549880520) (lf 7600770212876601507868)) (node (node (lf 1286173) (lf 882796797234806822) (lf 1286173) (lf 1286173)) (node (lf 1753294) (lf 1107976775717699622) (lf 1753294) (lf 1753294)) (lf 66528306077785) (lf 9150422816960100646942)) (node (node (lf 89464347826477860678565896) (lf 666610811518697480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 64327135158293) (lf 3490077) (lf 9371927869829187059758)) (node (node (lf 1523894) (lf 9076437672385918910476) (lf 1523894) (lf 1523894)) (lf 6241869853) (lf 9371630615761105649680) (lf 9372026969911710318676)))) (node (node (node (node (lf 40134926016521) (lf 10805583994) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424767508519) (lf 76974001569804) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 7379481334988652527632)) (node (node (lf 117108257235077) (lf 88520216395790) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 1044919782924959770) (lf 12819325087) (lf 12819325087)) (lf 69276682272814) (lf 9371729701549977747484)) (node (node (lf 52231030431771) (lf 141302814277674) (lf 52231030431771) (lf 52231030431771)) (node (lf 42336231399437) (lf 1044950569250865194) (lf 42336231399437) (lf 42336231399437)) (lf 14020102025499227619420) (lf 7895990182247599030312)) (node (node (lf 24741897609229) (lf 882790193923571720) (lf 24741897609229) (lf 24741897609229)) (lf 16577650899) (lf 3522881) (lf 9372026953419035902006))) (node (node (node (lf 95118293049483) (lf 17247322120) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639541) (lf 747675608435441678) (lf 8120639541) (lf 8120639541)) (lf 106390194915959185433296928) (lf 9371900831738748370960)) (node (node (lf 14362787998) (lf 1157516374034399258) (lf 14362787998) (lf 14362787998)) (node (lf 2105535) (lf 9002758795676143108132) (lf 2105535) (lf 2105535)) (lf 136905641074869) (lf 9371864809538799108124)) (node (node (lf 1351717) (lf 17247977546) (lf 1351717) (lf 1351717)) (lf 5436465225) (lf 1056895) (lf 9371765739143089799212)) (node (node (lf 61026049777679) (lf 945847186716147720) (lf 61026049777679) (lf 61026049777679)) (lf 14564384981) (lf 3490145) (lf 9150566947541339553850))) (node (node (node (lf 43432789811215) (lf 17247977480) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450027) (lf 1098956382592204814) (lf 67624193450027) (lf 67624193450027)) (lf 66528037642313) (lf 9371864807339775852568)) (node (node (lf 87421711769739) (lf 141298250367012) (lf 87421711769739) (lf 87421711769739)) (node (lf 5637767237) (lf 945847186716180518) (lf 5637767237) (lf 5637767237)) (lf 69277219209270) (lf 8043564129339985739806)) (node (node (lf 29689901285415) (lf 141303753949302) (lf 29689901285415) (lf 29689901285415)) (lf 49483795300435) (lf 3440913) (lf 9150485876150976970798)) (node (node (lf 7583703057) (lf 115454224449544) (lf 7583703057) (lf 7583703057)) (lf 50033349713947) (lf 3391869) (lf 9371900864724097204300))) (node (node (node (lf 26939175854089) (lf 88520082276364) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 81372048080916) (lf 12685107357) (lf 12685107357)) (lf 2072817) (lf 8855148809891132719132)) (node (node (lf 33537051025421) (lf 945847186716147745) (lf 33537051025421) (lf 33537051025421)) (node (lf 12101532535098593320968) (lf 9002956955159259398182) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 136905775554793) (lf 7600977379558972555294)) (node (node (lf 128105521160359) (lf 78068144259080) (lf 128105521160359) (lf 128105521160359)) (lf 134704470319301) (lf 3440927) (lf 9372062977818008420398)) (node (node (lf 11363716799950966136852) (lf 7748299120674179547148) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 8389369933) (lf 6420169578360718196752) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 11074117765) (lf 9372081028500401651824) (lf 11074117765) (lf 11074117765)) (node (lf 12685058197) (lf 693631315811188748) (lf 12685058197) (lf 12685058197)) (lf 16980353243) (lf 6198817656675055681552)) (node (node (lf 7674638256168252850316) (lf 747686058359308302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 7748371185964799000602) (lf 16980091037) (lf 16980091037)) (lf 1679533) (lf 6862945485923151052828)) (node (node (lf 85837127663781805736230924) (lf 91270270533670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638143177) (lf 1044926381203193894) (lf 15638143177) (lf 15638143177)) (lf 69827377979483) (lf 8855419026968287068190)) (node (node (lf 1044931881915957412) (lf 78073512968200) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 121510330671253) (lf 3391789) (lf 9371927873127721943092))) (node (node (node (lf 84671925944459) (lf 88520215609352) (lf 84671925944459) (lf 84671925944459)) (node (lf 1515703) (lf 1098955283080577036) (lf 1515703) (lf 1515703)) (lf 14967070927) (lf 9371756716550672252944)) (node (node (lf 954848893111279748) (lf 725164212334313492) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 516157) (lf 1044919782925221914) (lf 516157) (lf 516157)) (lf 111225898279995991730552880) (lf 9371765730346996776988)) (node (node (lf 14966579343) (lf 141300398112836) (lf 14966579343) (lf 14966579343)) (node (lf 14832738501) (lf 127551536955434) (lf 14832738501) (lf 14832738501)) (lf 1153060609204125884) (lf 8043618178033072422952)) (node (node (lf 12684992677) (lf 1107970178647539720) (lf 12684992677) (lf 12684992677)) (lf 2023639) (lf 3539273) (lf 9298059835337991585850))) (node (node (node (lf 112709673787525) (lf 8657649672) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639145) (lf 9076545759876487626766) (lf 12416639145) (lf 12416639145)) (lf 1826977) (lf 9372080975723843518480)) (node (node (lf 84628054252200188107194376) (lf 1157540563290570778) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 945846087204552740) (lf 1515697) (lf 1515697)) (lf 136355885252788) (lf 9371927859933582409756)) (node (node (lf 95119098552453) (lf 141301338030162) (lf 95119098552453) (lf 95119098552453)) (lf 5436448785) (lf 2105597) (lf 9372080991117006307372)) (node (node (lf 96768768655502) (lf 4966400008) (lf 96768768655502) (lf 96768768655502)) (lf 16711885013) (lf 3457393) (lf 9372080998813587701818))) (node (node (node (lf 113810124955787) (lf 1157509776025010188) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124077) (lf 7231871355800711905300) (lf 4094124077) (lf 4094124077)) (lf 65978214719528) (lf 6198817663272125448220)) (node (node (lf 120407194820747) (lf 1157552658589745188) (lf 120407194820747) (lf 120407194820747)) (node (lf 116561924391109) (lf 7748515307749944885286) (lf 116561924391109) (lf 116561924391109)) (lf 139654621749430) (lf 8043600158137004769310)) (node (node (lf 12215238823) (lf 882782497342062600) (lf 12215238823) (lf 12215238823)) (lf 14363033811) (lf 3408153) (lf 9298086850338686091310)) (node (node (lf 11879686313) (lf 127550731649032) (lf 11879686313) (lf 11879686313)) (lf 999920078253867162) (lf 3539325) (lf 9298140911126400680014)))) (node (node (node (node (lf 13221798021) (lf 141296773898254) (lf 13221798021) (lf 13221798021)) (node (lf 16443154581) (lf 7748380185467472363532) (lf 16443154581) (lf 16443154581)) (lf 14832803997) (lf 8043492064049366286352)) (node (node (lf 29139004497941) (lf 882794047180668942) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 747682205505208346) (lf 8523341883) (lf 8523341883)) (lf 16980222125) (lf 6862963500321660567580)) (node (node (lf 6936696433977169445004) (lf 91270270631974) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 49483258363979) (lf 945863679390810154) (lf 49483258363979) (lf 49483258363979)) (lf 69277555056730) (lf 9372026940224896368670)) (node (node (lf 32438747504683) (lf 81368826675208) (lf 32438747504683) (lf 32438747504683)) (lf 9003002018649834291348) (lf 3424565) (lf 9371783759039157452854))) (node (node (node (lf 42334217707533) (lf 81372517662728) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577388711) (lf 6125012664882062114830) (lf 16577388711) (lf 16577388711)) (lf 17114587343) (lf 9371783738148436525072)) (node (node (lf 12282224793) (lf 141297176887316) (lf 12282224793) (lf 12282224793)) (node (lf 499761) (lf 84670583226394) (lf 499761) (lf 499761)) (lf 68727597867093) (lf 8043618171436002656284)) (node (node (lf 270365) (lf 1157560357318737988) (lf 270365) (lf 270365)) (node (lf 61028331806795) (lf 1098986069003157572) (lf 61028331806795) (lf 61028331806795)) (lf 69827243663423) (lf 9150566937645734903848)) (node (node (lf 61026184060971) (lf 882795691481792520) (lf 61026184060971) (lf 61026184060971)) (lf 5973401625) (lf 3391829) (lf 9371864826031473524794))) (node (node (node (lf 7526974222789667537028) (lf 10805428232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622837) (lf 945833992576647182) (lf 16711622837) (lf 16711622837)) (lf 1810593) (lf 6862891440528599253016)) (node (node (lf 32437673631771) (lf 1098966830100152346) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 90167336058916) (lf 2105521) (lf 2105521)) (lf 69827109511255) (lf 6346436652957855711262)) (node (node (lf 94569275629700) (lf 141302814425192) (lf 94569275629700) (lf 94569275629700)) (lf 14027448525) (lf 3449251) (lf 9371765740242601426990)) (node (node (lf 3288719405) (lf 8187625480) (lf 3288719405) (lf 3288719405)) (lf 67626206978131) (lf 3375481) (lf 9150566955237920948296))) (node (node (node (lf 927837190414786698) (lf 141296639754252) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094074909) (lf 747678910191550484) (lf 4094074909) (lf 4094074909)) (lf 136905372803241) (lf 6862900449926877265948)) (node (node (lf 981871590655615114) (lf 141298251022372) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14430101705) (lf 945847186716442662) (lf 14430101705) (lf 14430101705)) (lf 66528440393833) (lf 7822257243650597011486)) (node (node (lf 57727112241161) (lf 76973196017672) (lf 57727112241161) (lf 57727112241161)) (lf 51132995625029) (lf 3375389) (lf 9371909855430677545006)) (node (node (lf 12483739828) (lf 639588117866725388) (lf 12483739828) (lf 12483739828)) (lf 6241869909) (lf 6198790635077291409424) (lf 9372062995410194464846)))) (node (node (node (node (lf 1677860873) (lf 141303619682337) (lf 1677860873) (lf 1677860873)) (node (lf 134702322458773) (lf 945832893065019404) (lf 134702322458773) (lf 134702322458773)) (lf 8523604059) (lf 6420241635954756255760)) (node (node (lf 46181367611413) (lf 945844441963970574) (lf 46181367611413) (lf 46181367611413)) (node (lf 8523341855) (lf 747682208726433818) (lf 8523341855) (lf 8523341855)) (lf 62129856700463) (lf 7527055294175667142684)) (node (node (lf 1302559) (lf 10805133354) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 134148203823146) (lf 1679437) (lf 1679437)) (lf 2072701) (lf 6715398561528040243240)) (node (node (lf 1417261) (lf 81372047900680) (lf 1417261) (lf 1417261)) (lf 16577667287) (lf 3440961) (lf 9371900852629469298742))) (node (node (node (lf 86321394720907) (lf 91270269943816) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655833) (lf 7748371179367729233934) (lf 3825655833) (lf 3825655833)) (lf 761945) (lf 9371864802941729341456)) (node (node (lf 12215107736) (lf 1157560354097512468) (lf 12215107736) (lf 12215107736)) (node (lf 1564857) (lf 747687703063347236) (lf 1564857) (lf 1564857)) (lf 65978550091828) (lf 9371783744745506291740)) (node (node (lf 1319069) (lf 17247879242) (lf 1319069) (lf 1319069)) (node (lf 14027448463) (lf 1098993765584617546) (lf 14027448463) (lf 14027448463)) (lf 1153061708849987774) (lf 9372062974519473537064)) (node (node (lf 61027123585067) (lf 90168141053960) (lf 61027123585067) (lf 61027123585067)) (lf 8120901705) (lf 3408225) (lf 9371873833230728282170))) (node (node (node (lf 1171471) (lf 135250735710216) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 945833994456023054) (lf 1531963) (lf 1531963)) (lf 1712289) (lf 9371729699350954491928)) (node (node (lf 49480036745243) (lf 141297579933722) (lf 49480036745243) (lf 49480036745243)) (node (lf 46184589230149) (lf 945846089889234980) (lf 46184589230149) (lf 46184589230149)) (lf 69277286588502) (lf 8043555122140730982430)) (node (node (lf 30239724216359) (lf 1157560360539963508) (lf 30239724216359) (lf 30239724216359)) (lf 14027432137) (lf 3383707) (lf 9297996778346138517550)) (node (node (lf 7583703085) (lf 1098986069003108360) (lf 7583703085) (lf 7583703085)) (lf 52232909840411) (lf 3506553) (lf 9372062992111659581512))) (node (node (node (lf 9346855575561) (lf 141296640311308) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 81371242774548) (lf 8389107741) (lf 8389107741)) (lf 136355549880488) (lf 7822131141761518780444)) (node (node (lf 15944730714125) (lf 1157532867514368038) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 91267652993062) (lf 1646665) (lf 1646665)) (lf 66528306077753) (lf 9297996769550045495326)) (node (node (lf 97318121824421) (lf 693632409685573640) (lf 97318121824421) (lf 97318121824421)) (lf 64327135043605) (lf 3522845) (lf 9150666020136072118318)) (node (node (lf 1482805) (lf 639588121087950860) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 5829873768000938803216) (lf 9372081013107238862932)))) (node (node (node (node (lf 40134926082057) (lf 76968028635144) (lf 40134926082057) (lf 40134926082057)) (node (lf 65425170161703) (lf 76973196525580) (lf 65425170161703) (lf 65425170161703)) (lf 6376054815) (lf 7527055287578597376016)) (node (node (lf 117110136316053) (lf 141296774529038) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 882790194326568986) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 6862999529118679597084)) (node (node (lf 10551960982613844549658) (lf 17247879210) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 100344237589254090412032012) (lf 115456103563306) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 14020102025499227619388) (lf 8855220874082240544808)) (node (node (lf 11068316686594672508964) (lf 84667361607688) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1761491) (lf 3547567) (lf 9372062982216054931510))) (node (node (node (lf 112710479093899) (lf 107756703195144) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541145) (lf 7748380186566983991310) (lf 3825541145) (lf 3825541145)) (lf 1827037) (lf 9298140877041540218896)) (node (node (lf 31337759285257) (lf 88521021145114) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548473) (lf 9076545771971115532324) (lf 1548473) (lf 1548473)) (lf 139104664330421) (lf 8043735265026314502172)) (node (node (lf 2953117733) (lf 1157552661676752978) (lf 2953117733) (lf 2953117733)) (lf 7583965263) (lf 1056893) (lf 8043618180232095678508)) (node (node (lf 97318524477583) (lf 91266847391752) (lf 97318524477583) (lf 97318524477583)) (lf 14564384969) (lf 3514795) (lf 9298140900131284402234))) (node (node (node (lf 43433863553039) (lf 639588115115261964) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924883483) (lf 6125012668180596998164) (lf 67623924883483) (lf 67623924883483)) (lf 66528037642281) (lf 9298140881439586730008)) (node (node (lf 102815008792731) (lf 882795697723179044) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 1044926379994726438) (lf 117111747322053) (lf 117111747322053)) (lf 140204444672215) (lf 8855220868584682405918)) (node (node (lf 100617059377319) (lf 666609712007053320) (lf 100617059377319) (lf 100617059377319)) (lf 5772050515) (lf 3457297) (lf 9371864819434403758126)) (node (node (lf 11879702701) (lf 134148203823112) (lf 11879702701) (lf 11879702701)) (lf 67626072694811) (lf 3416479) (lf 9371927886321861476428))) (node (node (node (lf 44531361898505) (lf 141296640409612) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 882786895791685652) (lf 16980091067) (lf 16980091067)) (lf 1974477) (lf 9150296715071022415900)) (node (node (lf 51129237069837) (lf 945847192018108454) (lf 51129237069837) (lf 51129237069837)) (node (lf 99135754527527676485861384) (lf 9076743931454231822374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445854497302812360920) (lf 8043699237328807100446)) (node (node (lf 128104984289445) (lf 882783596853706760) (lf 128104984289445) (lf 128104984289445)) (lf 117112149942421) (lf 3490079) (lf 9372080992216517935150)) (node (node (lf 93091568025198314593222676) (lf 666609718852222988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755165) (lf 6862891436130552741904) (lf 9372026973210245202010))))))
set_option maxRecDepth 524288 in
private def p18959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2406588170cba1e141dd82430cb212b400382188f9315242a287e30a961f8422d845d17261f2240bc5490a8a1f8c11e85470fca12c429d845105a20b2c3cf804b000a1af40658659077619723cfc5490a8a1f8c2a387e50a961f8429d8451089a0b4416582c50f3a052c0a3800b0f0a1cb40658115096208f422f865d0d7a0eec32c479d859e0b140d5479b8a921514273479785aa1e56046838e8b0b15542c247938a92151c2604791873e02ea3c0c00500051d3e1f089328e4b07741a684a88d4f09c4292465984ee100427d85250ba218a62ef85dc8b5f027c065437b895e0ecc1fc84fb06f616bc2e8456d8a92152c23b41d78aaa15b2084c45508b6114418540e38a8a15243cf854b0f3a0b3c165810901c6116c22f818d0e49038e0eb81090c5215242a38b9f098212b42a2854b08a211343a7847501c60e34194849117361e4a071c029095a0b1415e81f504ca03342a285490f3e151c3d0853b08a20b4416580cb0cb204c412183bb09f617442e9854d0a9e15c42ee85c50f02038c353840104ee04123c0c5450a961e742a387a10a761e6c1b583f305de14943ca82af067e12a23a7c2cb0a92151c5cf84c10a8a115422882d1059e1d3c1be80cb031a0c2c4268ba30cb11d3e49a894f0a8a113422283e3127e0f6c3cd41d78a92151c3148109173e13042a2879f0a961e7422a844d088a0b3c16281ab102e12441958b8306fa1e441f1845d0f36253c49a83db127d04262a285490f3e151c3d082c5057a1e0408484ad095e2e843cb8b4903ea09943c781d712922e3c3a741d78a8a151c3d085490f3e04242578797095a2e843c0854b0f3a115422f845d0e4a075c3c848b7916e13bc459478f8a9615242a3845508ee11d40ebc14517061242084c1090c522d0c0eb41098c522d0c08447818c5215142a4879f0a8e1e843c084c309622e8408446298a8a15243cf85470f4214ec0468629027a002c3c7878102a612c4138823d090e07fc3c9858f07fa153c2f085248f1f082c314c08d0a8a15243cf85470f4214ec314878f0f0212c4138823d11d6121c3c983fd0a4a17842a7858f03f923ae2a285490f3e151c3d086290f1e1e0425884c3000a152c3ce849117320c5c194894b08ba24b2314c54b0a92151c22a844d059e0b140d58491065618a41c484c08c5318a4475478f8a92151c002878f098218a44a88b3f0e9d1e3e00285470a8a1e842268445058a0af405086a7170a09941f4878f0f362e9e0698ba58a16235a314c08d0a8a15243cf85470f42115416882cf05960b1415e84af09621e5c3c0809f0142028c0fa86590d4e099409882430776100413b80cd020615c42a68567018e2e1440b808b031a18a400c872497471e4400f87249743075c39ec005035209d6105815283af00a42a285490f3e152c3ce85470f4214ec228844d173e04f40d4873d0922075c13a81a3065216241c785510f2e178c25783f90a492e7e16582c5043207c25cdc5450a8e1e840148b9b0d4e00f4025800297370ff429d82c5057a04bc13b85250bca154c2ba8105019a09940fa4b999732205a496c2d912592e6616282bd03ea2e1413248178a8a15243cf85470f42152c22a844d059e0b140d5849108ea0cac16f84c10f2e12bc475474f8a8a152c3ce8455088a0b3c15e81c906761d3c24b879482131514162844d05a204543538879116a03dc4688545089a0b441628109116a04543538817000623ac2a2845105a20b2c5a487970196024432c48eb924221e42a282cf058a2e6c475481790f200945cc4109819a15142a387a1102e14ec04681090d4e2e7620082770206242e2ba85530bca1492084c109173a0b3c15e8003121600940e48166973b21e42a282cf058a002c4758921173706ac0ce873c9217242c2a282cf057a009449088a1038606cc3a74b999142151422a82d1059e215404480770c512e5e01280f2972b04940774b9388aa1144004830a97230e7c17a4b8f804a000a14ec29d01ca04a25c6c46f0a092e2e1fa841516f51a4e5c5826b04ce1a4a5c5c68f04ea1ad25bdcb7b020d2e2615e8445025103860708002970f04dc13e829905a52e16011800297070b7c205832a9703165415a4b7f828a06325bec5550b812dee21e85710bbe16da2c3c5df0b0d16be2ef85ae8b7b154c2de843c96f309d45bbc3fd03460c8c2c585ad8b7e16b22f4c5eb0bd12dd656b83dd15a12dce2ef858c90d711cc282486983ce0a040a2886b10d20b4a5b8c1e7050205140d548ed91da23bc1694b6f820e07fc2b985d50b1d2db616f830a91e323c447982d296d708440bc815096d309dc29f8401056a041c2ca8b678bbe15c25b2c2b50b8e17242cc4b6386fe0da22d9c5eb0b652d8610b8152911b06d40de888c8f971524228844d095a0e3c1bb87ca96bf0cb418a4b5d822e036a5adc00b000513162a4854702820d840fb836d09892d661b8836096af0e441b14b55896a0d825a9c30508e92d460068002969f00240014b4d812622d25a5c00b01592d26228844d0016003c1c7406f804201ba5a3c31706252d1622f893489ab13543be4b438a92151c10684c28e6f002459f47338a9615242a287370e661254390409d88aa114422282d105960e7c1b382f5017602f419d8067000602740654b418a9215141d084e4967f00840014b3d836a06521aec39106b9) (ReplayFast.packedGroup 6 0x152440280290af2198c09883bb048600dc3c48b4905162ed4001403981a22e9201bc5450a960b1401b844d05a20a2c01c80030046044436487910e1e00a45dc822d01c522de45b88b4914b15242a2837b845e139a01bc37b051615142a4854b100a15e43318243077604c40148547100e02341058b890006008445280c70ace15a42a6854f0ae215743f186c9007a00dc01f87450c8601240ea8347010922962a5854508aa0b4416782cb031a022439a80190c850dee14580390a8a15242a588050af2198c12182cb058a116c0258bc904320234001802306f622943fa437b8a8e15142a588070a92201429d844d088a12bc1bd88d112720d6c1ee803a914b15242a580390a8a012c5e482cb058a08645c4808d100a15e43318243077604c40148547100e028445286c8979312b4107845b051615142a4854b100a15e433182430776151c403853b089a0b4416280030046044432c86c8973304c45cc4b898a8e15142a5880708020fe436480a10fe91e7e2a4854706fa13022e7c2b5018a165c2abc5d50ad10a2e2a285490a9620142bc8663000e0014004879f095a090c1dd853b059e0b2c5c4818d08b613ec2e9854f0b2e173c2ab85910aa61e44387803902aa0a2c071829104411e7e2a385450a96201c2a4880508a2113416582c50f3d1e461f38003000a0f9c2a2854b0006002400385790cc6151c4038549100a114422682cb058a1e7c2a98b43095a15142a4854b100a15e433182430776151c29d8451089a0b3c16580091712063422d84fb0982174c1c6854f0b2e1e44145c0390a8a15242a588050af2198c12181310a8e201c29d81ed02be1f143bd826b05160ad40e881cf0c8601143a24b898af2152c2a48bc896931b24200808f114b1f8c02780c28fff165c15a43e785a200845a44039979600e4001403b87ce1ffa01cc54b0a8e151416882cf057a008401188a503862e243bd870f00b6190c01d803909212f2e2a585790a920b3c165800703062f2623d847717251e7e1c782190fea1e7c3c448a58a8e15142a58807089a111416282bd0042008c13283e9114a2f1e3e2850b0ffd2f1609880c7010a2f0e2b485d50ab92f063fa80a10f112efe1f087fe9777151c2a2854b100e152440284af09621fd404f87888af32edc014854b0a8a113422282d1000600840118bb517121b243878bb901c602cc3fc841f177615e25dec1b9121115e62a385450a96201c13b8401025e0b1415e81050ade155c2bc811f051a09943e24bb98a8e15142a5880704ee1004097844d088a0a445de81050ade155c2bc811f08322ee25dec5450a9611342228bbb81a22ee61f487fe976f114416882cb000a032a5dac5470a9600fc01e8490976711545d8c44d06552ebe2eb8bad8b7e15aa47bc915125606d447b47e188c21f823f1c277020d1a9e25886a68e57152c2a2872b08ba1f8a395c54b0a8a1cac3e94b7f859e0b2c5bf478588be1e125d5c54b0a9211d25d4c43d02422e7c2da4ba3887a2e862b485d50b71157e2a8855e973f17ac2bc4b9b801a0bb25ccc0c7009e041a5a6c2d102ce02dc0328b4c96df0b4417a80b900ce2d3606e8b88926715242a289329693008c5c44933874e1392496c20f0aa523ae04586428fc7118c39a472b88be1caa3f0c01d10991f762a385450a9220242a5880708aa114418587d908ba006c42647db8a92151c2a2880909a61fea3e4c1ab09211ebe121865888f7152c2a4847b0a8a201433187350fa6118c00f884c8f3f12c45a6458d896209c40fe84fb0b1a177c2e845558aaa158a3c7c16b12091e1600c884c8ebf0b3c165818c80a7115416882cf00aa014c01080888e5b04bc5b7465d970a044231bc45505a20b3c045404b8a9615240bd84768093152c2a382cf058a1244024804b0b5f2d0c0d5404b8092151c2a58491059e0b143af81ab0a8a15243f185470fca12bc3ee80490096152c2a384910f1e15242a287e30fc20514396845f08aa114416882cf0596022c4268637003216bc32e475f809601242a3854b092215142a487e30fc21af40a2872d08be11dc4a5404b8092012c2a385450a921f8c3f2845505a20b3c3c28553096221e44ac879f0116215431b8077171e228235ec5470a961e7424845538a92151c261404f8ae2177c2b340498a9215143f185470fca012425887c90f0901262a3854b092206a42a485450fc61f8416782cb00920634396845f1296130c4a7804f00461e7a024c5470a96124401485450fc214ec22a8445059e0af422d87af0d7a012431b813303ba0d3425485cb0aa61584040805703920cec3af805f0fb51ebe2a285470fca14ec2268445058a0af4097840104ee14942f285530aea0414066826507d21ebc06987de809f151c2a584910a9215143f187e50fc214ec12081db08be013c02486bd080209dc32c85250876178c25485c58aa2171a027c5490a8a1f8c2a587e108be076c120804b0a76114416882cb0c6e013c1a684a90b8a153c2e984fb07660eec3ee865d0142032a40bc03900051f262a285470fca15243f184af0fba0b2c2a5849103520b14256821901421af413b84010a7604bc0468029020e15d42a985e50a46012c5c2879f8a8a151c3f2844d088a0b1415e826507d21ebc28587de8097151c2a584910a9215143f187e50a76114416882cb058a1e7c02580050d7a)) (q (ReplayFast.packedGroup 6 0x18e03186c70d6e03543414063810e1be406887c0807721d446480f71165009e16782c50b5e009a01cc44d088a0fa2013c027125a113416282d10076044c256854b0a92151c2a28455088a0af4260849106562e0c1f482650f3e0bc4031806700d201f40518039033e21c4437886710e6063c1ee87c0833f00dc2a485470a8a14ec22882d10596032c01586450c8e18cc2fa845d076e1eba01cc5470a8a1d1c36c874300721d02051c5450d2a028c0c786b6804f00ec01340a3806e15242a385450a760b3c16586cb0c0a1a5435b86830d2604cc1a681dd051a028434580a30bba178c2a685510b861624254819f08b604f40c640a38a8e1514366853b089a111429283f307d21b1a050c45f048202665b284a8810f034c067870c80fb151403e869c80ff097c0c9407d8a8e15143bf8775174e1d6201dc03b16861af203dc07b0c0a00c430d407b805a00bc34a403b88aa00943c98b8308aa111419d82f0806f01f401b803b00fe21e201dc07b006e15142a5803b0d920b1422682d1022a151c2a4808703fe132a043c5450a9600ec36482c5006e1134168811501421e4a03fc07b0a8a152c22a82cf05a200dc045864300fa1134162803b0d92045442a8077114201fc006832a80ff15142a582d1006e1134162803b0d922e3c089407b8a8a152c22a82cf05a200dc045864300fa1134162803b0d92044c08a892d10aa21e403b88a100f6009439a80190cc60264001407d858a00dc22682d10a8a152c01d86c9022a151c4038549100a12bc2588bc080f715142a58455059e0b4401b808b0c8601e4162844d00761b2408a892d0226151c4038549100a2dc43c484b110aa21e403b88a1004a000c00581aa80f3152c2a38490807715142a58037059e0b1403c803b03561d1201dc5470a8a152c4038401025e00ec2a68571059601e429d8549100a17743538789058a09dc29284ad043202343f184af0fea028c01b845505a20b3c0158643010e000c2a385450a96201c13b84010a76113422282c5057a009429183e904ca2f1a03cc03b0a9a15c42a385450a96201c200812f006e1524402845505a20b3c045864300fa1fd411c84ad09621e2403d87e300561d140a280790fa611ec04f807e80f300dc2a2854b08aa0b3c168808b0c86151c4038401025e00ec2a68571047212b403d87e3005a012403e87f508a201e45b6407b8a96151403e87f508aa0b3c16880370116190c2d485710a8e201c2008451089a023403d838f05aa0b7c024802d068e0c8a11cc54b0a8a00ec2a685dd0a8e201c13b84010a76149203dc5450a960b441658451011a032c331808f0f12115416780370116190c3e9847b00f60514015874480ff15142a58455059e0b4401b808b0c86114416580cb1062006c331407d8a8a152c2ee8547100e09dc2008549100a14ec257852480f715142a58455059e0b4401b808b0c86151c4038277080204bc22882cb020e2094046801b0196198a03cc5450a96115416782d1006e022c321803b0a9a16a42b88547100e09dc200812f089a111403c82d505be01240168347020a0c7c066887f07d22efa03cc5450a96115416782d1006e022c321803b0a9a17742b88547100e09dc2008549100a14ec23b807900561d140a286a70f1101e60978451089a041c0468b43071d00ee2a385450a96201c13b812f006e1524402853b08aa114422682d1059e159c2e8803b0f1201e433183bb04860314061808d0122022c3fa86430032006c39a87d300fa04f40a28745005601fc185807b071d01fe0ea82d505be01241a38b7680fb14ec16782cb058a08640c6807b895a116c27d4079806e15142a5845505a20b3c47585450a92152c40282ab0ff20eb42db857b0a8e201c200812f006e14ec03c82a90472038c057870f083e10f4091807f00f6209203cc5d10a8a152c01d87890a92201415587f9075a01f42ca8547100e09dc097853b056a01e45dd84f909a6038c057870f051a07b43e2407d8a96151422882d105960ac40ec81d50e6a1d1406585450a92152c402853b177601f427d42ab8a8a152c01d87890ba216542a3880704ee04bc01b8549100a14ec22a82d1059e02c4059870f01c608e414882b500f22eec04f808b0fea190c1d981d903aa13ec39a874500fb116c5bf407988a20b4416580ca807716542bd85670a8e15142a5880704ee04bc01b8549100a14ec22a82d1059e08f41458663007610d41d687f9016202cc38780e305220ad40918057010e190c03c807c83ff0e245d940798a9615141558079024602c4387407d8a8a152c2a4880500760eb43fc84350ace0a2c331823d0b2a15ec2a3880704ee04bc01b853b016202cc38780e305220ad4091807d104900ee2a2854b0a9220142b3828b0cc6114416882cb00760234065403b8a8a15242a58805047a151c40384b10a76174427d85670516198c2db845105a20b2c065857908b615142a4854b100a08f42a38807096207dc13b8401025e03d401b853b08aa113422282d1059e0b2c0458643005a012439687d30e560d2c0c6843d027a2d2c0ff8bb30b1e0dfc2a785730bc2040c29080cd07b200ea396c45508a20c2c00682df015915e622d85450a92152c402823d0a8e201c2588277080200dc16782cb0e5a04f4412818d02e21cd2145c23d025e0eec04780c2806f151c2a2854b100e) (ReplayFast.packedGroup 6 0x11ec44c40af8082029e2a5854708aa113416782c503560cac248401d8082151c2a2854905a2115422282cf057a007405383050112191c06e80df01ce04a405880af0f4213a43ed885900ee052c43d40e78082029c16582cf01ce04060c1856c81cf151c2a28711003a115416782d1014e0224323805d0fe20bbc05e805b0efe057c2b640df80820b2c167801d014e15142a3866508aa0b440448647060a039427c80190e72060c0aa80770a9220241dd824301ba02340998445057a08b406187a1016e15942b481290bd6175406685910ae60884153828902021f1c06f86cc81cb1154222833b1721037602985470a8a0b44228844d05960b1410c80cb063e0e3c3c58665116a024c3fb40a78a8e15142a48809006e029c22f873900821d7a053c0410a8e151416782cb11ce21340c680a70f1e1ce2053c041059e0b2c116809f831a059200ec5450a8e00dc2a488090fb2117400e8bab109900762a385450fb201042a4854b05a2115416782cb0112191c00e873908ea0632020c5470a8a1524404803705a211542268445059e090400580890c8e0dec02087d91756117444d807710ea0b8c5c283d9127d01061bd8041013e004c444409f80220dea020c0a70a8e1514120800b00060dec01b8455059e0b440448647069a04cc04680530a92202429d8451088a0af4025830b0a9a0bbc3fd83ad008204a406e80e5015e039c36687c709d2200c134828b00ee2e2a020c04b014e151c2a282410016000c1bd8455059e0b44044864700a6152440480370e2202f411a828b00ee016c3bf815f0e7205440a7845f013e21d402082ec8a9b012c05385450a8e115416782d10112191c029854910121fc417a80b1074e1c4402e828b9142226c27788a2814f151c2a282410016000c1bd8455059e0b4404486470cca006c00c87d90e7215340bd87dd0a9e0bbc145815f169a029a2a7cb6f014f029c052807985be2dfc03c454d8a8a151c22a82cf05a202243238133048202342a488090776090c061856b0b7e172c1bd80190e7200dc1a681dd0a760b2c0c5845b09510dee414837b0096005441c44f99086014c42a85470a8a1144226884b08f70e2c1b887f686f7014c42a85470a8a15244048037059e0b2c426845f09de1ce442c837b0315107e01687e485c70e7c17942418a8e15141688455059e0904155c0890c8d090602985470a8a0b44228844d088a0b2c0658665048200a400382e30fb20aac41888b500321ce41f38305071e22ac3fb83711162000c1b4802307d10f9e02985470a8a152440482cf059622dc452818a8557151c2a2802905c61f6416882cb08a2032c332807500a615244048037089a107c36680910fee0e3c18283e705550b8e2a2854705a20b2c22880cb0cca014c2a48809006e006c23d885505c620c2120c5450a8e0b4416584510196199409e8053006e1134162811509f21b34048808f0fee1e2c1c7854d005600b43a387e5028a0b7c39c856d0481153616a85470a8a1524404803705960af4412847b00321f6439c82df10d201e227cc863106201dc440447b87760d340ee813308ba006c04282ff0ac6167c2d3441f85a21134162808d0cb90f9e04680530a8e151416582c50d9a024404787f70f160b7c10c814500a90f4e04883fb17310b8e02985470a8a114422682d506ee0b8a18fc0530a8e15142a4880908a2113416582c504320e3c3c584b30fed0b8e1c787f68517151c2a287f1006e1dfc24b85470a8a1fc43bf805f113d04462e580a38b7e1582043c1dd069a0202029c05308b624b425685470a8a1524404853b05a2114422682cf0596032c33280870146009c2b68111000e060c11684c101760e7c1c641118a8a151c33282d108a211341628b8502221b3404887f7071a0e7c00183e70171028e2a385450a92202416882cb125a114406586650776090c256805308b614ec27d85d70b7e15ac09880c5083e174c2ea85b90ba2177c2d48455089a0b3c16282d50f3e0b8c05182df0fca0c7c08a808b0d9a191c14580190f161ce45b88078863f00dc1a285470a8a14ec168844d088a0b140148b8502221b341ff843d063e0f9440183d307ae231a051c5470a8a107c171853b095a014c22d82d1059624b422880cb0cca15244048087089a0b143fb82ed01221b3408a803f01450b8e1718792883f1524029854b08e9014e49685470a8a1524404803705a2114422682cb058a014c08881150046032c332841f0fb21174426801b0c8e010c001441f85a224b4162844d00a6045408880231726000a155c7850e71014e2a2854705561e2c4968549101200dc168845508a20b3c165805301960c2c33287d90fba1174323884d004e022400f80210e7206340a4800280a715142a3892d00a61f6401b85470a8a1524404845d05a2115422882cf0596032c42686650036191c045873701110f6649a83e511920f7440140538a8a151c155878b125a1524404803705a2114416580cb0cca009c00483b300a62dfc39c8785102e191a1d9c5490a8e0b7c26042ab83ee154a04dc09b000509063f087d88473117c0c6873883ff04bc13b819f8802242c3f1414b80461e02033c12f1739009e0338027029601e20c7c39f0171052e5d980a38a92151c26082e50005021e09882430776030c5d784fa80fb16fc2ba4067804e1e74001814b0aa5))) (q (q (ReplayFast.packedGroup 6 0xe4417a470f800e2cfa36fc35f0dbb0bdc1c882f28db30bd402ac39109b9014602a800100a11b3612585008d97086c26c46c9802626d235bc30505d1186e17b861a8d4f0024174469d86fa0d9a0bec17d04520592086c0ef026e043422c469586ea0d7a345c013135d1a0e18082f08cc70c14178465d82d604fa32cc1b9032115fe2bf82b4843f087c10e858e8c870c14179463789de12da31ac0250c6704940354625879602aa10ac21502a5188e20982870221188612b81928c3f05dc0b1461b8b7e0bc2306c171027d17d60ed85eb862a0e442e045df87ba2d7c17845dd8326050c2dbc2570b6d175e0d681908bab08b40b345d3827e06440b481ad02c517460118b4e8b930bdc17845c7801e0bb22e0c32d05e916fe19683108b77003c0a945b9800e2e122dbc1f703e5076e1ee83628143076c05045b5825e2dea1bcc49906f100ee098803a833f04bc0cf458d8a7e16322d8c53f0cb116be04687ca87a70ed41e945ab825e2da2144c3b50511039e29f80e68b531504353459f8a922e3229ac54910d513ee2a084fa820b04bc0824103825e040a083c12f020d14ce29e85328a3f14f429a41338a7e147a042c1330109020609980808953150c25440c78262031a061c1310185030609880c0818b04c406245218a7e1482292c53f0a49147629f851c8a4714fc29144a58a8612922bbc59f0aed16962df85a48aff16fc2bf45a78b9216aa2d0c5d50b41164e2ea85928b47177c2d4443d8b8210f22cec5bb0879166e2db843c8b3316d421e42b58b360ad2096c5990569047e096811e824304b409040838266020a091c12d0245074e2a381d284e3003c175405384e2014a2cbc00b16c1021e099808681630fd405845958a861c9214ec135053916460058b6a811704ec045410f826e043a089c137022512ae2a584aa819704e406545058a921412281c5490a0514062a4850089ff152427f4129826a04a229cc5450a7114de2a285368a4f151c293458182e60ad42cb85d50b01163e15a843d16fa16722c4c2b50b3e16722bcc12500d90fe60c88159027d0ae601283f8839b0f6c18a41c7838e0ae40e64575869a10f42dd85c90b8e1c921ecc22d03e90ede1db83e507b115ce01b854b0a8e15ca1ecc5470a8a0f622b9c7b30a121fb22b8c125172d107e49d841f12b90b462a485470faa141c3e7408985a211541678088896b152c2a4871b0eca117c3b144618a9212d4230872108ba1c622b5c72f08ba1ca22b4c569036606f448f4569977a23ca2b2c0b90a9b153403545638ac61d3c463456387be0f6c46145618a92151401b880108be1cc22a9c54b0a8e00dc3fe85090f75154629585148a9f0f8418a454d976e18da25ac54b0a9212d227cc7ef0eca12543f544d5833a064a269c1ad0329125e2a58549092d118622f84610eb912d63bb871f08c61d6a253c1250179125e3b6871d08be1daa23dc7550a121de220fc5470a8a1da43b38507062910360da8910848314ac24e40e38a92151412080e309a2133c3a540e38a8a152412080e309a61dba1fcc12500e50f9e4ab89450f3e24ba1f2c50d0a1600721ecc3b70fd214243f343d784be06521dbc5470a8a1ec43db85070f690eb62a380490f5a141c3d5437b8a8a00743ba850b0eb10de6249862300ba1b7a1abc31706210d2624c8497006d0c7e466825f12a90bee30f863500c21832155c2ab0c1e018431042ab80ba017c36e428b87c20c4a144c12f012208fc06342418e9a13543b6423986ae101422c42218a86129a0e9c4bf081a149a08ac547049e12ec2804111826e0452073c2770a45037e5cf85da81bb0efc215835108b102c6097826901a6040a03cc0790c4a074c321407983ba07443bd40538a7e0fe425a85248077090c1dd843d1742030a00ec05300762cfc00e403b8076001c00280dc80cb25240da890480a700ec2a385450a92202401b845508a2014c3f2806506161f6422e893512520c7443a406588b615142a380530fca115416782d10116191c099803b003a015c01b854b0a760b1415e84910e4a06ac2e5804b0b7e07142b0877f010e23dc18e891911f606d449b405388aa2ec401dc0af00750106007800280770b5400e85470a8a152440480370a760b442268445058a014c3ec834908ba0edc17d88150b42168c2ea85c90b7216c40208737000621d401288c9022624d4366803b01fe03dc21e83d710060f941ad837f06f21fda020c00f0081014e16582cf0a8a151c2a48809006e014c22f873903160074020800f05a2114422682c50e6e000c01281130d9a019406583e70cca024404787f700f21e2a032c20b045a07c2029c01d0082003c2a3854505a2115422682cf05960b1402987390316019410587370006022c43a80250c8e044c366872d083d019600e82d108a20b2c065822d000602dc032816680a70104007801d0a8e15142a48809006e0b4422a82cf02d2054402986650f0a191c39b808a80a70b4422882cb0416032a020c01d0a8e15142a48809006e0b3c16582c5031a1ce422f88e70e6e21d40d5891d033a1d1a00ec5470a8a15244048037059e0b2c020801d00a602bc11c889a815f152c2a48b5280a7007402985470a8a152440482d108aa0b3c0588b4105160aac00e880f006e14ec22d80af0052021c08887248163007444880531142151c2a28451089a) (ReplayFast.packedGroup 6 0x11542228039006e0cec02480890a56152c2a3844d009a124c3bc85070ee20f8c0748b4106f2228a026c455088a00e401b833b05e2007429580650ea2107c0a3879b045e06da024c52b089a1114024804d09260edc20f8b4107c501362a5854708f501261a484950ae500e600e854b0a8e0b1415e8265007201241f285070f8612543ab40498a8e154c24a80e30ea500de0128003006e18ca023c1970ecd00de22a82cf008d007622a82cf058a0af402a8265003a03945c78037008f022c022c54b0a8e06ba01bc2bd058a0154132801d0c6a039200ec2bd058a0154132809d03da113422283e3003a00dc032854b0a92151c2a28451067e015c0128003016a0bcc0a3802902962e4c1c6845b09960114023804d00f201242548595087618f431386450c0a025411e858c8093172c2e180a30c52021c31e80530c4d0116014801d006e152c2a385450922012402283fd068a01e425485cb014616b404383230f5a18f20a3c54b0a8e1154228844d0656029c0a38490816b0094001844d088a0f8c22a82cf016a01ac077804301150dee22a82cf05e21e240db808a867f1154222833b05ea128c00e80370a8a14ec11680b3016a1e1432b86e10eea1d243b48131077610841f985a9067e0c36314859a813b113422283e3057a0b1402a8265006e01942a2845502ce07c41bd833b0f0a0f9c17887750ed206dc195809d009215b4391830d16890dee0928025171e153405b41b7859e0b2c01180031726001c080405583ea08b402a41af808a011c248409d8a96151c22a844d06562dc4248405580aa11542268445013a06d41bd83e907c62e441cf833b004a04942b28b8e813b015447d809d11f61514226844507c6240c1bd83db0f0a1f042b8825f117901562a48545123201545a084e51236050e1c8836280ab07d44918065122a00dc2a585490a8e086c02a892109820db426c82db05ee117423a891c80ab086c49180651232152c2a484a1123a11d417b81af00aa246c1ed814280ab01541b341af922a055e1b682da828712b448a854508a2113422283e312360e2c1b887f281c712543d8409d97220cb42784065815e15242a2844d088a050c0b384e701c6252449a891d129a253c032852b013a0f8c49f83db0ee9038e0a181670a921514273854b0a8e06dc071893b1246257448681b50efa13c424987790a120652071c1b70286059c05782cf0596038c0ab877d0a5625644888b4311de06140b6873309a21c5a0abc143036e038c2a4854509ce059c16782cb058a0af41a48785081a13140da89210e6e009a071c5490a8a139c0b384ef0ede06bc26d84a302ce02bc16782cb02ae038c3be82ef0f22118438d818482af10340ab84d70dba11aa26dc2cf05960b1415e84c5922223ec27888f0881b1e44295840c89471dbc2a585490a8a13e21f3c76f0a921154222833b0f0a1d920dbc5490a8a050c2738167126e247c4aa8953036e254427784f1065a0bc405782f70eba11aa0a1c93302850d8e1ed83628287086c0578143126e247c4a4895512a606dc4a884ef09e20cb438884da836f1e7c5a1894111d20f6c3b184c48287086c05785490a8e113422281af0286252c49a891d129a253c261879f0a5607b41f184f106920dea0a1c21b035e152c2a48547036e256449284c3168607dc4778143032e0674248832910fd06de10d81af036e0b542a48547089a1114251895707ce248c261879f07b613c40f683e30aa60d24249837a89471134222852b094624843cf8b4307c6246c46e83db0ac205a426244a38a5613c419686d8836f15242a3844d088a246449d893d127214ac261879f168607dc0f683e311c60dec0dc8143112a067439b8870835f02bc0d784a3127606dc49e44a38a96151c16782cb058a0af4250892512ba13bc3b7831109b20c5c248819710ba0644306849511da119417b87548943152c2a381b71036248c27883490ede0cc40ca84f709ea0974250850909261de2250c53b006e007425184a10a32146c2c744f18a96151c1888315062e0f943908490836f13bc29584d8835f14ec40a8935123a25344a7852b006e007428c851b09b2137427984f107221704188831504820d141ea81b7035e163a3bec0af0a9215143be8037059e0b2c22f818b0e451ece3a987b18a121dca3d7c911002621723d6c7ad12860dcc45a47ad86e20ddc45847a1874e0bd23cec3a705e51e1616782cb058a0af4446878511e11e46492852b1245051e0a3856d06151e3e18582f08f1715b44a44789816a01c23c2c1b9036a22223bdc19703211dde0da81908ecf0c5c24847518a8e1d9c2a28769058a0af428485070ea21d8413280eb00051dbe1a4854b0a9215143bb84930ef91db62a58547062e0c7424881a910ed1dae2a48547028207dc261476382da05a40b189088ebf067409f475d90a225240b789088eb7092c2814755801e0ba20e3c1c7039207840b24129854604a21c0c38106060024175406d80da078c045474f8026274a3a6ca8d002626723a5c2f705e51d1e05b87458786032a3a0ca01004228ba39ac62917011cc610d81648e5b05ec0b24281802625b20efc28103be0b4a395c8c7118a0b4a394c4ef08d51c6e0078191032e1c6a392c37114d91c860cb819284eb065c13a471d82f6058a38dc153049a062a38cc20d03e117d61ee85f48e23)) (q (ReplayFast.packedGroup 6 0x1c2a205c135026e04e432a80cf0ca1101611b83e78afe048a1f2c135026e14342848052878b04d409b8507014f029c37b43bf87220d7a1dbc26103e50ece12784bd0a090d46179835105e90eb61b680ac871b00045ca42538532054c129815087170dcc1b0437b835a09020c7c1350272063a081c103023e2e7c2b742a78aae1ffa083c2a70552013e027810686f3111c22783e286cb006441041df9042004c0ef4359849a09140b2435785f20b6a1a9c0070352054a1a4c025024a15c4076840902210d161228150844307741a68220867f090c1dd80c51786020a18fc24703c2057c0c5430f87be0d82172c16702ca07c40fa829b03c2093410480b485c30f141de82f28507069c0d280b484e30a0c0e940dd85de03743aa840b04e108ce119816685af0d5404540dd81ba10ac13883bd01c503a621280e885a70c7416c42d187b60d82167c2f905b10b2e1ac84aa858b102c07142bd885e14e214ec251016d03a61df80e884f70ccc18a4253848e08f60f3827b016908e61bb82da83cb05ec23c41df809a21b20dbc8bb01ee22a2026c135027201320d7c35303ca12aa0d0c4e30d9906161e0850282af094c29a4147880218a45b385870a46041412f81a0827f0f2c12a80ca809f013c061410d885a0a72084c3290d4d0406202840b06d1007600e81de81d7007408640e9803a08e206ec01d01b9039600e8b8681c7007422c40b5803a0b4a057c1b50eb1014e029870a814f034435a409f8eae1d642838752813b0dd41b040898d761bfc06787aa80f319a436b80d30da901be007814e80cb0c541968b5705e90156012857880a71efc06786c4809b08b405b404987ba0d82022c37105b500e628386f8806f133429940278a56135a00ec039123200740d6854b0a8e011401c8919003a06b422a844d059e0af4024804d04ae0644013832b10e20674471800f03ea07140af814e804f00dc01c8935004e0ca449382f91091013601c8089123101260cb80390092246201cc039004e0bdc02a83170b7e013201cc04d065a00dc0298027009a0cb401c891505f220f2026c5c9004d00de01382f71755009e01b80af004d012e0fd8140804f009c49a804b003a0b3c15e81c9004a01a446482f50722076c5c8893e8097013419680270095013601b854b0a8e0b3c16282f10006003c5c982e10f9100de22a8451006e0134196878e80a700e448e404d804e00dc025c91d007224d201bc04b062e0b6449380371229012e2a4854b08ee019402581690a8e12440cb8049027e2372024c5d7003900de01b8930804f24cc0134039803a06b42a5854700720c42013c053004e11341ad844507c6013400e81ad059e0af44aa8925039201240ca83dd04ae15c446b4053804e15242a3894700a625643cf893102ae1302029c02712ba013400e81ad0a96151c2778925032211ac232819702d2124418b831112aa014c24986ca809b24f4013c04d004e01bc03c82570113134c00e4079811200dc49d84ef00f214ac49b4089803a06b401b89390ef6152c2a383b3092101e603c84d9043607d203cc037127501be084804c80cb007416782bd0389009e026845b003a0b3c15e892300ca24840e4891f0f22009c5c98b3e80cb0194295891e80cb13bc16782cb058a0af426c846b043605a40b2815b11e1014e16782bd02ca0712026c5490a8a01340298037123e248c3c884ef0fad014e029804d0a92151c2a2844d088a249c49d84ef0faa1f5c2d7850905a222bc3d283e901d6052c5ad80a680a7013417982f1065a014c2a4854509e224ec49b84ef0a561f5a02ac54b0a8e0b3c16284910eaa0ba400481aa80a715242a38545089a111448c892309de1f543eb82d10a0e0c3c1f18365062e0b9a026c04d127200dc490404d88b600742a48547059e0b2c15e84c3038a013402981ed1686027a026c05505e615242a384c106ca1e7c2a287d1009a1e4448f405588b6152c2a4844d088a0b3c16583e300aa1f3c3e6845f0ad62d0c0c64055803a15242a38451089a0b3c15e8563168624b4260838d0ba2072435e82e5171d014e1f285470a8a1ea428387a6809b00740d68037124e24e43bd854b0a8e12443c9831706da0b5a01bc01d035a00da022c77b09210076032804d008a007416782cb126224f449288ef00aa15b4029818280ab013400e88ef124a01142a585490a8a0b3c165894f00aa24440c281b502da118438f87330e46124c25a82ef09ca125c267895c80ab0194026801d126223bc49e8925008a014e0b181690a96151c2e9819702821dac2488959062e0c4416e84b30edd013600e80650a96151c498893d009a253c42e82f905b20c5c18e8491035221fa026c04b0f5d01262a58547062a0c4c1a48038808b255400ec01d126e0114196804911d2014c09f81970099014e0b487630f1501362a5854706ae1242024c455088a011419d870f008a0cb4032801d125624dc43b8047863a0c42022c5d500ca0074495893708aa114416782cb05e201143b681010615011600e80470ad2227c2268445008a0ae41f4404580ca007448f80470ad2227c02282f1058a0af40248265004a06dc0a3800280930bd41d681f506f60c7a022c455089a0cac0378021008a000a023c01d123e24dc01bc0370a96151c1898039808e064201bc3e50329007601c8037003a17543c2401d803a) (q (ReplayFast.packedGroup 6 0x1c9c3dd859f091a027c3d584b1077600b43c181450432023402740fd890a014c01d84810f7500ee200853f01f204ec31581390cb604d4378806708a60b24095813700760d3404f85050522116c2ca85cb0b9a17140518589024208dc393808f02ae11843d180630772108c2ce40f980ce0ab4157827301fa09bc07c82770e7e1e0c3df848b0f76101409d862b069a04e432d8453010a2f1405183b50776172c3dc809f0952116c1d94405827618ac09c80170cb50c362928347061902660ee834d01310f6609b813b0c061abc03381d503ba1a4424581aa864312241e24223868e00b40fec59b0b460c82054c135026e019c0e980fb01a210b409c84b9097602a4377809103f903ee03381d3085a12b409a8137027201f403180fb097212ec05486ad0d3e024c0fec8b907c222b207dc135026e19bc14b8419027617fc21684530592029c1e283f30a3a176c2f185e90b8a14cc266850308b61654358846f01f61a1a0e9c4ad00ce114c164813b026a04dc09c80d301aa17dc324807d00c6143420b828f03a61a0413581330bb6178c2f485c50a661334281845b0b2a19f423780fb0ccd074e09a8139026e192425c84bb015219dc33680931171074609a813700ce01f4031867b051a102c256812b04b60f9425c84bb0d7e1a8411d809317022dcc0fe41ab826a04dc36080cf0e0d03c609a813700ce111c15d853700c6114c1648503081604ec237846d035603c400c801f0c6106ae09a81370d12033c3694105815e0412090c019047e021407e8588820b114c1648503027618ac09c865b08de1c9c07dc01901e3216c42b852b109d02be22b82cd09fa12aa04fc067013e1ef2029c067026a04dc029409f826a04dc20f408f80ce04d409b878d0dca03443514067826a04dc0788067117d01ee09d81350e0218e402d876080cf01ec09a813701e2235422382c3089e0aec29c81d300ce149c0478135026e03c416482c3059a0aec46083db031e1caa047c135026e03c4465808f11a614ac3ba80fb062a2302047c135026e03c44678135026e03c4465809f011e1dd204fc135026e03c4465809f03721eca04fc135026e03c4465852d0a5e20440958139015e027c378865b0f7e07440da851b080a22ec117878c815f04d409b80f1119614243b9808f836a11ec45d407b826a04dc07888d50586113c16682bb00fa074c033852709a6023c28688cb039214ac02b807b11a5023e12c825d026a04dc07888cf08a60b2409c808f11a61404057850b0a3200e43308801077606b4408812b059a0aec46581c90482015c2108341175102be09a813701e2234c09c8665101213bc12182cd0576071409c8665102204ac0aa81f502be1ce400c81d90b01023e16682bb03ea08bc0e2407d888e0aec29c407b899a04d409b80f111aa0b0c22782cd057604e429481d300ce149c03d825d0a12197c3858423024215f42c981c502aa08bc3cc8237044501ee09a813701e2233c37886af0f7e0a5c21184010a3604842bd8b67020a00ac016873f090e1eaa033c0af03a604d409b80f100ce0f6423f848108aa1cfa033c0af03a604d409b80f111aa096409a813701e2019c2848457059a0aec465852b084a234c25584fd09ce08bc45d81c5036a11f43b94067895a04d409b80f110220b0c16681390cc21b1c03d88030802019c292808f0bca1e1c03e820d020a00a401581ab0e8501ee09a813701e204ec24184850fbe014403d8864884b0f642848135026e03c44658135026e03c4460813b06260c5418b84930ffa1b04242802d084911ee11781f487b304d409b80f10f821eec46088cb09260c52057c135026e03c446a82c905860b3415d83d9117611ec05785071182232c0e283db036a12543ab40af91760b3415d88cb038a02ba23dc135026e03c446a82c905860b3415d8497026a04dc07888d50a1614341ec82c308f622ec16682bb119607140da877e892f1cac1ed88c088ef14ac26e4455832e04ec09b805110ca00bc01586aa83a711dc09a813701e2235409d82c3089e04e430185f30c561904284863f0a4e07cc0e9820f08aa18ea23bc135026e03c446a82c902760b0c16682bb08ee23041ed84958e5611ee0f981d306d111de23b850b0a0e18ba23bc62d0a1a191a23ac3db062500e601c850b0a121c3201cc0390de103ee0d6813b026a0cb407d44558122229a212c05110c903ee038805f1105030e0eb855508a9021e043834d03ba163c15a80fb175a030a043c1dd010d00ee0ee83bb048609dc01d8087823a046c15a80a3175a109201dc27708020d340ee83bb0486163c21e81190aaa021c07b803a852304d43788137052e0a4403184610f1911665d680a307721162232c453026a08fc11d86d30dc612f40ab445f88a60b2409a85ed0bce14cc2668501095a12e422f4451888e0aec26f8536854f11840314221847e076400c82b5054e028c2284115826a04dc067846100c604ec307834d04d2114c164812b022a140c366840d0e16116c256895b0a42178c2f285c50b7a14c41104461888e0aec270853688bf1484385445980360d2c22ac0c708a303dc04242a78032076415380c6889b12f435f4445827604d430581dd0de510ee09a81370dea034435940a7826a04dc053442d826a04dc09c864f01a2194a212c08701ee030a20fc6c3019e1c22206c0cf0802) (ReplayFast.packedGroup 6 0x10f406382d507de02341c786ac810f0b24229803701f6141422d8067027604d409b82c3027203542fb86490cce08fc0ec8019011219f42368671109e214c1dc834b010e160c0ba8173027a0244041855d0aae031c04681fb043219b2048c155026a04dc16682bb00ae06f40e5866a810f04dc09d81350bee0d2c09c86490772021a044c135027204dc033803701aa192409d85f70032076411f834d0b2a172c2e680a30b0a020c00a81728073019c01b80530592114c07d850508b600e40ab8089027604d409b842d0bfe19bc35886a903ba0d342ca801b0b96028c02c808281130b24229803701f6141422d8067027604d409b813901aa17dc324867d0ce20d342ca83b90036172c043c5a505f9014e09a81370876035433f404f806e114c16480fb0a0100e601b8453059204dc01c86b301f6167a01cc03700ce114c1648135026e035433f81d30b3d00de0338453059204ec09b80390d5e180c01b81d903ba1a240d5804f013e167c23780af0a05013e01c803700ce04dc357813b0c0607740d5804f056204e432883bb018a00e401b83d900a604dc09d860303aa1a4403386af03ba06ac24686bb07fa0abc2b386290112148a040c11b17460312027c1370276180c0ec86890272194422b82cd0036021c35c403b8776090c2e74037826e04ec01c8603026a19ec02c8037026e00e43578067026a19ec14681390ca204ac161844f0076096c293807d00c614f421181d1012100ee09b80390272194409d8603002e04dc09d80390c0600ec04180a302721944027833f013d013e01b813700721abc09a867b051a04ac027881d056a099c2428690809f04e409b80390ca208ec02786a0806f00ec09b80390d5e019c09a867b051a04ec30180810866022403e806301e203f4041855901f217a401b40fd827204dc328813b002e180a07cc089026e00e4357805304d614fc09a867b051a04e43288453059204ac2ad80a30c520ad40998243095a140404f40f1826a04dc01c867b0276180c16682bb00ae016c0e4869a8123027c12183e68103014c0408089888e0aec09a813700ce014c01c86af0a12041a040c13700721abc135853f007604d433d828d027219440338453059204ac29185db0bca179c2f48589046e090c11d86a5013e1a842308063084614cc2de84cd076a1134280403b826e00e435781350276180c0338347069a022423f81aa8073019c01d8081012200e409a8137051e033e03e8062812304ec09a80670076033c30781370a8614fc0d5870b0912122c37f8051005a2032040c13b026a019c01d80cf0c1e04dc0ea81dd00f212040d54039826a019c01d80cf04d2102c09581370586113c01c8435086e0ebc1da83bb07721c14381809f0df6114423280630b12117c1f284b90a4d00e609a80670076033c2058137007208dc121823b0dce027c371846100c6013c029840d07ca039c2f285db0bd2020420e870509c603c408a81aa810304ec09a80670076033c307812b0b7a0d3429981ab099a03c2027c2c3089e12ec2934039827604d4033803b019e183c134840b08a604ac09b8457025a2e0415a85c508b21bec0278221007202042c7840d07fe0fec044870309120b7c0d5830b08b60262040c0670076033c09a86d30df6115c1668081094a06ac043c4710955020602b813500ce00ec067844708ae0cd419d8700807304ac01d82691702013c2c485e7025a157c09d813500ce033c3078447026e0aec07f8081086600ac01680790112123c02985230a7200e2027c13b026a019c01d80cf0c1e09a409b8347069a02240d58489091a014c03c802b028d00ee033813b026a04ac09b8457059a04e4378865b0c5603e4027803b0122027c2a083bb00fa018c14b808701fa1eea07fc12d0b1e157c07f8080820f14e403140fd81fa116c25541058802149207ec5410b6213ec3df85d9091616240ea873e812300ec02780f9027618ac09c865b00ce114c164812b0522024440c850508b602643dd859f0e4e0064429409180ce0a4401d804f01f204ec31581390cb604d4378812b026e01f4031853d01221eec0ee80870b1210dc1da85e70f72149425c87be812304d409b806700fa0414031403b809e03e409d862b0272196c09a86f100ce04ac09b82b3046e090c11d808f013e1e0c2308063084600ec25d84bd00a61ee420083b5012214940cf85e5005600b42de873f01120d3424687ba807704e432d8243013e08fc39382b108a60b24161844f0b3e1eec293803b00a5013e161844f095a013c29387be809f04ec315804f0e7e00ac0ea81390cb6100408e809f0776090c07e808d020e16aa07ec11d013e12bc3dc84b10f0604e432d824301fa04ec315804f0e7e00ac0ea84ad01f2019c22982c90586113c10c838f027a0b7c0d187a308b2162a08ec4ad027618ac027873f03aa00ec3dd853f01f204e432d806708a60b2409585050522167c23687270f4608fc22c82b481fb12b409d862b009e1cfc0ea803b0f7600ac09c865b08a60b2409b87ab00a203f404f859f06ca1c9a07ec13b0c560d1c027873f0056075425680f90272196c09a86f100ce114c16482c3089e12c425783bb04861e0c3dc80fd011a08641c7813d05aa2de207ec4010a7e16ac08e85b4809f12b407c813b0c5604e432d845305920b0c2428053080203f415881d903ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe6417940818026260a03cc3bf00f101f65228013130901e63a582da80cf008c07540638a82028202cc2470689014e0c482c7030d006e14f801a80a30f040d0404f845a013c1ac81f0809f08b40f881f504f2086201dc3ed087e0faa01cc23502cd00de11881f0803710a429c4017826a04dc03380cf0072019c01b801b01a604d409c813701aa192412183bb027617dc2a0812b0a1a105c14780170d020fcc13585230bca179c2de8589068e0d340ea86730cfa123403c401780360a3c01b84170a1a00e403380d3026a04e409b80d50c92090c09d85f70a8204ac00b83f10ce61224247867d00f2077413380990b1211742f686710a3e14cc24984cf0cea0bbc33c401780ce00dc00d80d301aa00ec20b8039026a04e409b864904860eec2a0812b087a075c09a8139026e192409d85f7002e031201dc137027604d42fb8347069a19cc244867c803700dc09a813700ce006c01d80d100fa018c20b813b0c160fd42568039085a0eec2a0812b009e0c5c1a3802d044616f41f085e510fa14740288485014d013e01b80670076034409a813700fa018c20b83f5007210b412183bb0a821bac027847f026a04ec305812b0de611141a68088809f04d409d80170c1500ee0338037085a04ec09b85ff002e04d409b8067003601f403180370cde106409d85ff095a00e4216824307761504095803b009e1ac402982af03aa1a3c246848b0d560c340534053826e04ac216813b0bfe04d43378419009e1ac414b808f068e021c19086aa809f07741a6808e807704d409b866f00ce006c03e8063052e00dc09d85ff085a00e42a0812b07e60fc41f7809f014e1aac35686b1091e12fc0ee868f0d3e09b401d401b806e019c02780d1085a020c033803700a6013c068813707e21aac1f786ad027617fc00d86b1007210b402c8080810704dc09d80170bfd020609d81370bfe0d340ee82430776114c22780830aba028c2ab85cb018e1654046845d071e0b7c3544053827604dc01b8067009e03442ff801b0d620d340ee8419007210b412183bb0a8204ac21e8555002e0204041401b826e00dc033804f01a2106401c842d07761504223813502560aec04f80910d0e014c21e859d0b7a15540eb85a70bca006c34780850d56122405480af014d006e04f813b026e17fc216824307760b2416182cd0916029c2d4869f028a086404680c70036063423886a8810b04ec09b85ff08a6115c0ea802f010a0c8c00d82d50d5211c418540a9813e04dc24684890d26148c0534053806e019c02780d1026e0244343813b0bfe0d2c354847100a50246033803701a2027c09d81370bfe106401c842d04860eec2a08447026a04ac15d8091068e1aac24480a7015202be28381068153034409b813b0bfe04ac2168419013e02441a386ab0912029c24686930032148c2f085570189027e09b83f307e2029c24486aa812300640ec808f810210f42aa8082810f04ec09b85ff025610e41a386ab091a122434980a70b12179c291404f8072019c01b842d04860eec229813b026a04dc227860b0cde0fd404386d1003201f4031804f01220d1c1a686eb0de6123403c8273005621f41e98b9906521e543774087826a04ec3058067026e021c22281d500f21234375834700fa013a043c037026a04dc33783f50276182c01c8067085a090c1dd8541025601f40318417011e1ba40438091009e0d1c1a683410dd61bcc376848d091206bc03c80a70db609cc29182950e69013e0338037026a04dc0318091082e19bc1fa8039085a0eec2a0812b0586113c2de85e5009d0246161844f0a4e0f12043c1350276182c095845b08e2021a047c01b06960226061843c810f15d4379405388ae0b34255404f81ce149c0534039806e019c22982c9027604d40958137027200e406883f501a6182c32986f500a6021c0ab85050b3e1ba422d804f0de611141dc85430b2a172c22c85bd046e105c153808e810f014c01b80670072034409a80d30dea115c1668087088a11bc2554087895a00e4033803701a6034409a86f50152029c13b83f50a4a178c2e285db0bd204dc03e8063078a105c029813b0c16114c1648087055214cc266850308b611bc02784a90de5021e256803900ce00dc06980d1026a1bd405480a704ee0fd429285e7026e01f4031853d00a604ac2c480870526023a043c53d026a04ac16682bb0b120a5436d815f0389014e01b80670072034409a80d30dea04e4329813b0c1604dc368801900a601f40548063078a216a029c067006e00e40698139026a0344329813b0c1600640ec86f508a60b2409b8505009e014c042802b005a01e424386ea80a704d409d860b0592114c282804f08b604e4329801903b208fc227855d0146155c2d085cb051212a437786f308da1ba41dc82ff0f2e031a027c34d06961bcc23686e8807300dc0338453059204ec09b805301f6013c2828039010e10b42ff809101120d341a586b108da1aa2044c13b026e17fc343801903b202240414091827604dc2ff86870032076411f81350cde0b24229850508b604ac161811901221ac42a185950132172c2e68bad0b0a03040ba808d027a07e410c869e812311b43ce4089827604dc2ff86870032076411f81350cde106416484530a0a116c095844f0aba028c2aa85570b42172c25486b108da1aa440583b905fe) (ReplayFast.packedGroup 6 0x8b40f080a1005901c61828070838300d416e80f5075906ee1e582550a0505ae55e89c102e22c12068c16b01a226fa0b5c16b02da279a0dbc22d034506ce180832505cd06ae1be8368834707c40fa809184f202640f08090831f00341058111808e07c2048c359005901c617982f1012201c206ec0dd0ae209f4088418382d2075a0b7c20f006d059610781f082c30704119413b844613fa09cc225045104de113820103dd04d61b5836705ea0d44213840305c200c2091c2f509d610bc14f853880c309e403040f987921402038c42b00e1011e14c815302a2091c02340df8246037c07c4131837e0582095c6430cc60c14081c42b020504a6264800d03e602b413f80e10395047e0ce8190820b002c0984103801a0ba4175834f00cd013617882f3069e013207dc235007204a405e408b80d6022c0394017802e1c6207cc277020903a60f584710595038e0028b3e81bb0e345c740cb947e068c56e40a182ce0a8c1ac80b7017a0f0c065820b0141015e1168056803b003c0b1816503ae053c150801c81170d5404540d1960605c455d40bf8026273205cc32905d902d609280ec814f109c17a40a588e603ec2744091869e0c24174407b857e0934052407780ee0d9a00bc017039101de00b80e8803b005c00e4071802e06aa033c01703cd018600b80a680bf005c110405d802e03e202dc0170505015e00b82e4809b005c06e4047802e08f2018c01701c500b600b80b4805708c40fa401f824a129c00cc0b90492032a00bc04d0032005c010823f002e115c223823b08a604d4033813901720e44026801f1176063c0ed88fe803f005c00c802108ae111c11d8453026a019c09c80b90722063c00a888303b6225a00bc01703bd006609a81370476017a00bc04d059a0aec0e281350272007c05b805d00ae08ec00b82c902760b0c16682bb00d6000401281ed012208dc09d813500e20cb416682c90306006446c80131069006609b819d0056006441b8833105a03dc0ac868c803304ec09b813902d606dc2fd80190c9900ae09d8135026e1c5436786850c2200b406883111181007e00f8827009a004c443401f80ba015c11d82c9027604d4095813705860b3415d8139009a070c0c1801f102623c441d88db02d601dc30a85f90bde181c309861107ea09cc0688419039e06ec081811f017e15fa00fc2cd00ba0b2402681830576070c015823b002e095c09d813909aa236441a81b300ee184c2f8801f00b60c1430e402b8052017402b813b08ae113c16682bb065601340e1806100560cb403d8047122e23e4422803111c101ee09d891311ea210446f8031836600c2030c2cd0592060c227845700520cac02b8827110a221c4458893111e06740b5831d0e25017609a81370476017402fc0ef00f5017602b823b002e04d409c8001016e07b40a9405b82d605bc472403180ee067430b402f833a1972015c13b026a04dc01782fb00621cec01586968063016c02f86fc805f04ec09a8243005e0174018860900c2185a02ec13b026a04dc2fe80610bed00be09a8137005e01740168668848709140168242848b04ec09b86190062180202bc04d00ad06e619981b90481090e09a81370d32016c33a423f91f20054449405780ae01ee22382c3089e0aec03d405780ae08fc02b8015120d08fe09d8135059a0aec0e2889d004a01aa02bc4470586113c15d823f00ae009403dc26507d2005a02bc19700ae01ea11fc19700ae0b3415d81c5027604d4035807b91161ddc4434057888e115c02b833b059a0aec0e2818f06f201ec00a88f911fe0f6c487407b827604d4155807a8477111c227818f07c508de47880131075079e1c1838701c5062e0f3818a845305e40b24223878e1892110c00f03ae08f40a941e182ca07840b3408b83d2022a0a2c14509910866150829b03e9072610681c8814f091405341ff837e187a052c0a50156103c08941f9802627820eec1dd03f20f741ef8b3083f32cd41f08b2c83bb2a8c55083db153d07660ec8a89150e0f6c54241d996ea0f841ef8acc83af003c0a8413382662c0454883e115dd04ce09983df07b62a3a099c133152d0756106814c83a707445738aeb06ea299a0e8c1d10e4a29aa0e8c37706e62bf20e5c4130225072612981f281d303a417541af87b6143a074c2ed01d20da20d5c2eb05d20ef416241a3836606e457d4131842e0542097c53f03fd025e0978131012d06861b982d0833f0c74189418d841a0d4a0c4c0151305061e00889b8818b07dc06284c6830b0dc403c41758b660e4a0b9c3db0bd60d8a0afc0151459055e1ed8b58828f00444e1413387ba2bda096c3df0243097c2a8411d865a0dea08dc01514b904661ef809c822b004c4e4410f937a004451f401d86b20072083c4c90982093c0c240ff802a28da07ec285021d03ee15282bc81f30ce419b80e281e30e8c19c82f481d7005451540d586e61b7c06a40e7872e0bca06ac37305b5034e1b88048811f0ddc04740cf82da1d7a063c01313ad0316276846a818707dc0a040c182da012a059c23502c902be1bb82dc8153186c16c4085810a28d2053c2990169026614c8098814709fc29340a1819202cc0b2816703c2063204fc229053a059204cc29b02cd024609c81370149023e0a082db08c612da044c25f1679021e0da8a4e810b004c4bc4083860e)) (q (ReplayFast.packedGroup 6 0x2e2072c19d0bb9029e19382e68137067403f404581e60394077401f8442007c56b8ac7008a2a1c04d80891571026e00f8ac7008a026c0d18ad481372b3456b8121150d011600f809b1572011407f409b838e011600f89b3013608f200fc219003e081c00f82190205007e00f821903be02940e480a701120112053cabf025a2a0a00fc21903be080c121801f0432080c07681b5014e095c0ca40ed87b62ad40e68b59065a2af402a82b901da078c11581c4803f1cdc0f88143003d07c60128449088207c2121c2190391080e1018219838e086404d81aa8433090c0e3c22d0baa08640e3424381362b44562803d07ae06b42ea4103820600440098a3483870adc16382270385080e4d88013156d07c61f180dc8387070c0f8409b813608b409284a7013e1d1a076c12503e2129c05b82030e89029e2b88025024a029c076423f800201c2076c3e3081203b20c4c0130442062211ec0131571022e092808a84770c7423a4237833a196211ac0a913f908ce00a8a4c846302a4512422f8026276a0c5c3e10a2901ce0d6832d00e5060e00889ba82a305440c5815281f707dc0c1407780ee07dc07d422982e20be40624225863a0a2a047c1fb011d01ee128807a8447294400889ca82430f84090420783da28d20a3c1471491080619b868283cb004c4d8407396ba01ca0dfc3dd009f013c1b041bb8026272a0d9c013131906ae2fa803c82f7004c4ee406d824a01b20b3c01313bd058e004807082bb004c4e841458026263a09fc013138d04ee009898a8273004c4be413580262712094c3050bbd047600a80131301044e1b983711501041e4b5812313c503765a880dc820b004c4b24103802a25e2080c013002a25fa061c01312d5020600a8080809f0db402740c187b60734027832d06da0d7417a40af86e60d5a01ec1b7007902561c8821b08ed00fe1c4812906522e6a01bc0c3006d00f6052803c80370e8400d403d807200f401f8a9102660192027cb4705d900fe01e803f1506013c04a8a9513362a4c0b8804b0202297a01fc03d009e00e401f8a91037a2a5a01fc04f060a0b8a01ec0af008a040c01c804f007a0d6c01d803f0026030401f800d13520f6c02989a5134613bc0b681410e5e07dc09d403f80a600fc00989a3135226240b6814105a207dc1b6809303e2131c1c0875a8207013c01e8039060a004c05989a88183268c4d280c113110406083837f16c604041b3839b07d103ee1b68636812b025434e404f809e1d32057c013134d013e0278039015e05cc54b40af809e00e402883db033e0e2c00980ae8167050c17940af931225840028b3f002a25da034c1b5032a0c54286849c807b088401e4063863a0b7202bc31d015d014600989a8809f00e4028804f15210146027803c809b14ac0da877709b2126c0ca804d02b9013e5c8839f065a0bcc18a82f7079a0b6c1b68368809b066c12e8062808b004c4cc403d8026268201cc113008a08d4089803d0072011400781670f420e9c09f800300d210c407d4045955a00f401c8113003a05a40bd8aa700ae2aac39482f7009a1d5201eca9f0226011401c8135007a2aac1b880b302f6014201ec039026a01e41b6837314c22d6c08282170b2e2d2c0a2803d0355011609a804f15560dc401c8113008a01465538357133d01163968051008a0bdc0f2404f807204d44cf804f154e0be416d836d06e629840058b5b042e165c5a580ab007a06ac0dd404f8072044c0bd872d0e3a0a8409c805b03a900e608981030072015c01b804f0402081c0504039820600e40894103955a2a1402b8aab02c62a9c277811d133e05c4235804b05ee040c5304163950a015c08e811315560c140958a61009605a40b1405780ae044a08eca9f023a044c0d1c22f0345031616d836d018a050208ec11d133d05f60f981f1037e095c28b8510823b2a1408e8135002228c403c8373153629843af80e31409047608e8aac82c705f423c80830a01047655781691552044c0d9839102c6047417a41b382261cc423b40a5874e029201fc00d041e07a41c480ad04fa2e6c01f80028037006c1b54135954a088c09a4095873a0e6c1ca837d012a06cc018411382262a3a111c39f154908861cf81348413003c03841138026267a01fc411007e044a0f3c1e715c9072e00a8a52837b198c19681cc80df065c03741ab850e072a09fc3a70179041e006837f05d9021e06581bd010d006600c80bc812b041c20381aa80db009403682b880bb198c041805c81270db404681f7012a024c26384c9027e188c32541f585ee1ca20f6c011135507ae00889c481f305dc0bc802c80a3014412580f905e507a610781f283cf2bb41ed8ae6814f0e9405341bb8376132a094c20f025102a618e80a880471d04012802313d9078627784d882070bc408182f283bf2acc0e7c013135907265608013136d039e18180e6837f130c26483c70eb506a63a380bc822304440f9417582e20502068c13d01a103a607485ba82530e240944131865206a41a980e980de003c176875504e203a42484123833a1dda085c1750b3100ae006837f00ed006e118802b0742006c27540a58462048c015409b845a0094092809f016e029404d8263005a04c40df81e900d5026e04d81ee814b042c13080ec80731e743d083a7046a00e405280b28387080c104802c8143) (ReplayFast.packedGroup 6 0x85c0a8407d844228fc1ed816f148e15445214073836e01f2038c2b905ae18ca00fc01f157501a607c805b042901560db8ab280a30084592404d802600844e7404381ca2b6a014c0111381008605e8071004200a400a8043002604744c381a102ae01cc4bb814b12e9010e1fc8081033606644fb89ef10c2217c1b18475039a0b4405289f30752106c18d831913ea087c02640298312008605e80710182010c00980210f0200a44cb89e113d20dcc1c58b3d00920f3412b8571135100a60108781005201444c9898f105e20ac0da806906c6065423a82d103220cbc19883a904b209741fb81990216163c10e804c80a306841b980970716211c16e82db01120d7a021c0c10042088400989e513ba2cfc02889a113c601a459e832d04ae015402180b4818302f40388081002625a40408013103e25cc411822112d60d8c1688475039a0fe41d4841b06de0c640cd81990216087c026896e80e302f406080c3018e004c41f89db014a2764038815902b627544e88241065e0132038c14103ee07cc12b8070818f1cdc00a8013130e05cc4c040c3817a030406180130102259a061c0c3002602044b9896d060a02cc4b440c3802605b4067896f028206d42db819481830624110874f017a1cdc0098221020d02f601580850182038c05e40c1818200ac0f240c1818200ac00980a912c50306060802b004e1a2a060c02b017b007c01586c8813b009c00f4081833a0fe2039c25f07c20f5c06c851501b6144c0d8842301bd01461f0825f0a9e01cc1eb404f842606040a6402d801e005a015c02d027e00b4015813b009e0144016807f8342049a028c02d00fd013e0168051026900b60158081028a013c0c68051009e02040ae820d017a0dcc00b871903e6000414c809d03aa091c009811d13c20c3c016409d818e013a016c02d0071022e18f808a8103013c028802b013a030c0408017000e004c4af823b132d00b6045802d063d0206110802b01010276027809d01820dcc00b8007002606840318972818f1c6410681f30532070c02d40c1809e08340f982570442004c59e89e2813b013c028820d03e6095c0098071967a2752027c09d018e001c0388b3f018200ac0898361002a29541ef804e813b0304063807100a22cbc015822114fe02742dc81dc8183031c00380710056030459f80c901d603240038b3f0056055c0af40c9800e2cfc1b980c905a2046a064c37316b20b4400983dd0b7226a2063c0c702ce01c40c280c700a20572063c0710056030406380c90056004c4ca40c986e2018c16889fe818f0684033837300c6289a060c07100a20304061c02b0365030606380ed045d022620a83ab079e0d0c0fe408180262642038c0710102088400989e513c602244d04081800e08845c7808080e308840288071166e08841188b3280e301c405ec22102f501c6015822100e208d4110837705ba0c74061407184421d3c028c00f002e01c409f805100e201fe110811480e3003c00b807100fe00ac0a281f9001e02f401c8b8f023902f6187837502cd01c603f805180a2004c007802b002a06fc0384051801e02dc00989eb002a027407f83dd171e014205bc00f018101fe110817b0026003c11089e5002a01fc4c18b8f134102ae0ea802d829205fc1db802c80ff0f84189831700fe065c074406f82d201ba038c989171e25d2033c37700f100ae110802a805f002c108802e8057002c00b873d005500c6115802c805700ac018807100ce030a038c17b006302ac018802b00e2055c0098970815700c401580678016082c0a98197063a082c00581c0806300c4015806702ce002c1058153032e0dc40818013015602da033c00b0416054c0cb8777167500c6015800b0416054c0cb8031142e2c4c18e81c0806304fc01580311436055c50e40318476049a015c031004e002c1058153032e00ac03380ab002601fc4ce40ab80162e3a038c01312e5019e013822e809f16e401c4031804e04d2015c101004f00ac013402f819202aa013c071025600fc017814301de00340278b25163a2c8458f816d002a293c0188b2309de14ac394802703c20bdc1c8821b05d20bac05e832500cd013e01f802f0256050c00680d102da039c01b80f1171e00f409683df06da013c1758b1703ea2c62078cb1b171e06aa01bc16d006d039e00682330182072a068c00d164e030458a402f8256050c098802f031e003406880cf171e043401e80890bea2882018c0f101ce080401840d182aa0a0409180d10ebd063e006818f019e00544f780c113ed063e00a8a5b024627c2098c737029604c400a8a5714b2022451941318296003400a8013130206fc4bb402f805e048c061402f93c600bc511412d80920c3c58d41278026273a086c10d019e287c2fa8a06821b2ac42fa8b38816f00544c04067824e019a03dc20b025901c6006807116a202dc5c78155026201ea05bc155016d01ee105800d00f502ee00a80fe816f003410581d702a209441138137016e043405d4143828600340428b8f007a063c5698089158d063e0c781731589063e12f8173167a2b3a0a1cad715a20214006804f171e076203dc07b03ad04b60c781f282070b4403f803881ff004c4c3407b80f60542079c1b71571037601280dc810b03cc0db808481e700540db81ec81df0c9c1c38b9a81db0f6c04e40b98012))) (q (q (ReplayFast.packedGroup 6 0x5dc00780990072024402f401380262c4411180091592003c5c78a9d0bea2c52013c22d040a07ba009c009036e004c56c802b1585004e00480270056004c56540278012082402a40158056061a009c009013a0152004c02f036e006401f8009009a06f409f4009801206dc0dd8018801300240db8037003100260db801902da009c01f814103ee002453e8a7714f614ac0be8a7114f20f6c5aa81ae801306dc00c80bf036e00640b6814103f607dc00981f304ae005409e81b7003205b401f800900a6271c4e7809305a1005601f8b2916562c5c1ed8550801300bc0048b3f036e006409c81b7002a006201fc221007d00be110802f007f012c4e4402f805e00fa025c1b70026006201fc1b7026a0062017c1b7003204fc16a81b7003201fc017403d81b204bc289403b84421cdc036844b08860f8c06e402980522b7a00cc019002205cc0024019800a088400c8ae7027a00ec01e803f141e1cdc087403f84422b7404d80108077088400c8ae715ba17440728a0e80330884025801b15ba00440548a0f15f600fc0a589bd014a070c57f81b9045200ec57c8125010606a404a8018807f088457d8add027a004401e8121007d012e00880a90442283c56e813d009629ac01980e3007a032c1eb404b84420ddc02581fb011e08e40b484b715f20bdc2768478808f0d4c500402f805e04ec0178127005e011c0a5805107b6067c082402f805e06dc56c402f80a2011c01781b714c900be0a581b7005e282a028c221161e2c4c023822114e6052c0548a16808f08840db804700ba01845878b1314e62b7458f80510a9e08941998a1701c6293a030c1b700c204fc0024061836e17d4023405d836e011c02e8005004e29c202ec5f5044229cc0138adc808f0174545403b836e000a01cc061008d00ce507814b14d50046110800d800a2c040068ac100ea01aa006c0331602270c0088003001a2b8a019caed160200140198ac10072051a019c03300e62852019c221160200cc0318a6e8067019c00d820f03e6095c03b400d80f21cdc50a819d001a00cc50a819d0326047c12b81ad06920b040384033938600345378737142a04f41ad8005152e04cc01d803301ee2c1c02981710d1203f438a4079800a2e3c2fa8a9680eb00e4576800f171e06fc54b40398e1e285403a8a97171e002c01c8a6e80cf0884580837100cd01de26a8ae280c701cc50a837300c6001203ac5f5000901ce1108b0100f20884580837314de038c0354071804a01c2035c0bb028d01a6015800480cf01e4580403387ba03dc571819d0066035c08f8075022e06b411f806a80bb00ac01e402382c2008a027c04f04c602ac00b404395ba0334580813304be2bec2a8803f814a2bfa017c00500522b7c18e82cf137100a6002802914ca00bc56c803986e6018a017c30505e20cb40e68ae2805300a40958ad88053001418e822115ba11d4571401b96120014014822115fa0f7400d802f1426067c0948aea805f006c4e0822115fa0044001816301c6074c1688b0a803700a44e0822115fa004400183dd0036284c1b0836d0172038c0e9401b803605ac570875f157900a654a801b157a2b8401480391426067401780668073088457e8aeb0296074c03c402f804a00bc0d6863300ea2b8400d8abd033a064c12b803301ea02d2017cae10036047c55e40298052000c00d8abd15c2174411b8a1280532c2c00d8abd15c21cdc509822115fa00140de816b0ebd006e00d822115f9006e01480031616001400d8aeb04761c3c509401b800a02dc585400580d2001455b8039003500160028ae5005e01cc578402f800a2b9401f8a690c860e4402e869515e5001603c802f06e22bcc1b98a6906da00e455b81e9041e059403b80050086283203bc4c904fe0a6405680e104c900be03b8371005e2bca03bcaf106ae26ea017caf113760d5c03b8ab706da0dcc534800b005d01de57889bb05f205c403c8371018a2bca01cc03904122b9201cc03900ee2bca033c659000500e6034803900ce29a201cc03900d101de1108aef00ee29a4005801680ef00b403e405d8306000c0398af1060a01741c280a680e701cc5068adb1376067430640739376002459f805a807300e401fc03f15e604ac57889bb00362adc03b8171141a1d7c56d401b80362bc4572807315e6005c0058a69137608840578aee80e701a401cc18515c9006e578800f00362bbc01c8a6904162b6c2dd8151032e188409b401b801e005c579801b00e500e64dd800f002e2bcc01c811915ed00e601c8b8f00b501f606a8ae480ef2adc2568af102e2042419482f708d2127c30681750096065c0fb8a69092207cc07780a280e7044403b8af480d30884577405b8022000a024c22d0e59008e005859100b601a40a74003810228ec51e8221147e000c03981571491000e0018a29147a07a412b807d1491000e51e8221147e020451d8373000601245174003819a020451d8a3d044228fc1b9806313da008c0014081811202040398a29044228fc1ba8a3d05a22922044ca3d01120c140168109010a28e407289ec8113088451f8a49007e28a452082d106da25ec016808500a605d40b880b90125020601f8073025602945208a4709de28f44bd808108d60bdc5248221016628fa040c16902e2021410581d68007088451f8003000a0354514402f805e) (ReplayFast.packedGroup 4 0x95c015818d002e000438c8afb032a064c0438197029a013c045401d844200ac00e890111fa002c046801f00660c740cf82d305ba0c441e883d507620cf421e8577004602c413a80348047002400582750325007e0048221003a00ac548825f03160f5c2a7849915f50076046802b08ea0c7400e801f0416011a00fc00907b6097c069803c803b11d418e83db001600ac0a58b8f000609ec5084015836e004c55a8005036e007c11080f3010a06dc0718a0904762b02009c021001306dc004802b13720024015805b003a004c0048069004629c2009c01501aa004a00ec015004a2cfc5c7801d0bea280a00ec0a900250026004801c804b00540098009005e009c0128007009200ac22d80150052282a017c009005d00960048025005f002c00e4025802a004c00480250056009e06a8a62804b0054009800900aa001c0128a7514320dcc00982dd063a2c52012c00900aa001c009801501aa004c4c589fb05f20b4c538401584420052009c221002600560048ac7005606dc56e401380262c340098009158600ac56c8015149607fc2fa8a9900ca00941e68b5b024a027c02281a8802b07ac009c0130012005400ec1cf00a9005600e800f0056009c00a8002804f2e3c00285f51515007622d801d005e05e4013822d014207ba017c01d02f2)) (q (ReplayFast.packedGroup 3 0xbd41c8800315fe2be418884ef09ae2bec24c8493032201bc2334003836e01a418b839103b600ac007801b000e000c34a8b8f00f6297a003c221036e01a4015800d04420c4423a833315f500060db80150002005c110802b04ae001c00d800515ce002c53380ed15d9002e12b800b0416054c0f781a5034e01640184017844200ac0028aed03ce00240ca83150a2a12645744001802a0004110802b0019001e10681f280030054034822100560074000823b034227e400382d1002e0742000c221005600040218a9080030884015801d0002006c53580570b72283a000c22100560634507822515220024110820d03e6) (q (ReplayFast.packedGroup 2 0x6dc00c80a5001200841108003000206dc560808501e600140e6832d007606aa001c001005a00040db800f0056006c00187550b8e1adc17b836d000e088401581b715fe2be431b80fb0e51001e0db802b0022171c1b682d100d1000e0008041062e06dc03485bf04420024000823f062e00ac0db801b00d2) (ReplayFast.packedGroup 0 0x26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18959 : (runProg 6 (evenMask 217) (s18959,get4 s18959 0) p18959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h75 h89 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s18959 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5867,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u89 Z1336 89),Z6933,(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u48 Z2364 48),Z4760⟩,⟨⟨Z377,Z6104,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z7269 u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u118 (R u117 Z2764 117) 118),Z5071⟩,⟨⟨Z692,Z6423,Z692,Z692⟩,⟨(R u99 Z1845 99),(R Z7617 u125 125),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z3101,Z5287⟩,⟨⟨Z1030,(R (R Z6740 u68 68) u101 101),Z1030,Z1030⟩,Z2176,Z3510,Z5597⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5954 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1381 u11 11) u25 25),(R (R Z7015 u101 101) u125 125),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,(R u48 Z2410 48),Z4821⟩,⟨⟨Z504,Z6160,Z504,Z504⟩,⟨(R u96 Z1603 96),Z7446,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2846,Z5122⟩,⟨⟨Z748,(R Z6484 u85 85),Z748,Z748⟩,⟨(R Z1948 u54 54),(R Z7670 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3181,Z5337⟩,⟨⟨(R Z1119 u54 54),(R Z6786 u68 68),(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u75 Z2231 75),Z3654,Z5707⟩⟩,⟨⟨⟨Z283,(R Z5990 u68 68),Z283,Z283⟩,⟨(R u32 Z1431 32),Z7101,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2473 112),Z4897⟩,⟨⟨(R Z586 u11 11),(R Z6318 u101 101),(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1649 96),(R Z7500 u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2993 u114 114) u121 121),Z5183⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6640 u119 119),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2039 48),(R u48 (R u32 Z3283 32) 48),Z5463⟩,⟨⟨Z1191,(R Z6815 u68 68),Z1191,Z1191⟩,(R u112 Z2274 112),Z3764,Z5746⟩⟩,⟨⟨⟨Z320,Z6031,Z320,Z320⟩,⟨(R u89 Z1498 89),(R Z7194 u101 101),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2647,Z5050⟩,⟨⟨Z652,(R Z6370 u101 101),Z652,Z652⟩,⟨Z1751,(R Z7575 u85 85),Z1751,Z1751⟩,Z3032,Z5234⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6716 u68 68),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3397,Z5561⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6862 u68 68) u101 101) u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2315,Z3876,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5872,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u89 Z1340 89),Z6946,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2378 112),Z4769⟩,⟨⟨(R Z404 u68 68),Z6120,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1573 32),(R Z7410 u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 Z2774 118),Z5083⟩,⟨⟨Z702,(R Z6436 u119 119),Z702,Z702⟩,⟨Z1856,(R Z7627 u119 119),Z1856,Z1856⟩,Z3109,Z5304⟩,⟨⟨(R Z1039 u68 68),(R Z6749 u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,Z2182,Z3531,Z5649⟩⟩,⟨⟨⟨Z247,(R Z5960 u68 68),Z247,Z247⟩,⟨(R u75 Z1394 75),Z7040,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2430 112),Z4848⟩,⟨⟨(R Z508 u73 73),Z6182,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1628 32),(R (R Z7464 u101 101) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R Z2866 u54 54),Z5138⟩,⟨⟨Z774,Z6548,Z774,Z774⟩,⟨(R u118 Z1969 118),(R (R Z7682 u85 85) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3211,Z5377⟩,⟨⟨(R u118 Z1140 118),(R (R Z6792 u68 68) u125 125),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u48 Z2243 48),Z3672,Z5716⟩⟩,⟨⟨⟨Z287,(R (R Z6000 u68 68) u101 101),Z287,Z287⟩,⟨(R u96 Z1445 96),(R Z7106 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2477 112),Z4904⟩,⟨⟨(R u75 Z594 75),Z6328,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1653 96),(R Z7506 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2997 u114 114) u121 121),Z5189⟩,⟨⟨Z923,(R Z6660 u119 119),Z923,Z923⟩,(R u48 Z2047 48),(R u112 (R u96 Z3309 96) 112),Z5520⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6822 u68 68) u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2285 112),Z3830,Z5760⟩⟩,⟨⟨⟨Z342,Z6046,Z342,Z342⟩,⟨(R u32 Z1522 32),(R Z7219 u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5058⟩,⟨⟨Z660,(R Z6388 u119 119),Z660,Z660⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7593 u119 119),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R Z3050 u115 115),Z5258⟩,⟨⟨Z989,(R (R Z6723 u68 68) u101 101),Z989,Z989⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3434,Z5565⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6880 u68 68) u119 119) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2345 u101 101) u125 125),Z3880,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5895,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1347,(R Z6967 u119 119),Z1347,Z1347⟩,(R u112 Z2389 112),Z4784⟩,⟨⟨Z472,Z6132,Z472,Z472⟩,⟨(R u32 Z1578 32),Z7416,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R Z2786 u114 114) 118),Z5097⟩,⟨⟨Z720,(R Z6448 u125 125),Z720,Z720⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7646 u85 85),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5312⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6757 u68 68),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,Z2189,Z3572,Z5671⟩⟩,⟨⟨⟨Z267,(R Z5964 u68 68),Z267,Z267⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z7074 u101 101),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u112 Z2436 112),Z4863⟩,⟨⟨(R u75 Z545 75),Z6208,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1636 32),(R Z7475 u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2959,Z5144⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6568 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1991,(R (R Z7747 u101 101) u125 125),Z1991,Z1991⟩,Z3228,Z5411⟩,⟨⟨Z1159,(R (R Z6798 u68 68) u101 101),Z1159,Z1159⟩,(R u48 Z2253 48),Z3712,Z5727⟩⟩,⟨⟨⟨Z297,(R (R Z6016 u68 68) u119 119),Z297,Z297⟩,⟨(R u96 Z1456 96),(R Z7112 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2482 112),Z4916⟩,⟨⟨Z622,Z6340,Z622,Z622⟩,⟨(R u96 Z1657 96),(R (R Z7545 u101 101) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3006,Z5197⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6692 u119 119),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2061 112),Z3335,Z5534⟩,⟨⟨(R u32 Z1209 32),(R (R Z6840 u68 68) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2303,Z3859,Z5782⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6072 u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z7230 u85 85) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2673,Z5063⟩,⟨⟨(R Z667 u73 73),(R Z6402 u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z7606 u101 101),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,Z3055,Z5263⟩,⟨⟨Z1005,(R Z6728 u68 68),Z1005,Z1005⟩,Z2144,Z3452,Z5577⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6895,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2350 48),Z4737,Z5837⟩⟩⟩,⟨⟨⟨⟨Z158,Z5943,Z158,Z158⟩,⟨Z1359,(R Z6976 u85 85),Z1359,Z1359⟩,(R u48 Z2405 48),Z4805⟩,⟨⟨Z496,Z6144,Z496,Z496⟩,⟨(R u96 Z1599 96),(R Z7424 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2807,Z5107⟩,⟨⟨Z738,(R (R Z6464 u85 85) u101 101),Z738,Z738⟩,⟨Z1925,(R (R Z7665 u85 85) u101 101),Z1925,Z1925⟩,Z3164,Z5330⟩,⟨⟨Z1096,(R Z6779 u68 68),Z1096,Z1096⟩,(R u99 (R u75 Z2224 75) 99),Z3617,Z5700⟩⟩,⟨⟨⟨Z276,(R Z5980 u68 68),Z276,Z276⟩,⟨(R u32 Z1420 32),(R Z7095 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2462 48),Z4878⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6230 u125 125),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z7494,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2984,Z5152⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6620 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 Z2021 99),(R (R Z7804 u101 101) u119 119),(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R (R Z3261 u119 119) u125 125),Z5417⟩,⟨⟨Z1164,(R (R Z6806 u68 68) u85 85),Z1164,Z1164⟩,(R u48 Z2260 48),Z3760,Z5733⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z6024 u68 68),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1475,(R Z7157 u125 125),Z1475,Z1475⟩,(R u112 Z2487 112),Z5001⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6350,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7568 u85 85),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5221⟩,⟨⟨(R u3 Z942 3),(R Z6708 u125 125),(R u3 Z942 3),(R u3 Z942 3)⟩,(R u112 Z2073 112),Z3392,Z5541⟩,⟨⟨(R u32 Z1218 32),(R Z6846 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2311,Z3864,Z5788⟩⟩,⟨⟨⟨Z356,Z6092,Z356,Z356⟩,⟨(R u96 Z1546 96),(R Z7235 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2678 u114 114) u115 115),Z5067⟩,⟨⟨Z677,(R Z6418 u101 101),Z677,Z677⟩,⟨Z1834,Z7612,Z1834,Z1834⟩,Z3075,Z5267⟩,⟨⟨Z1017,(R Z6734 u68 68),Z1017,Z1017⟩,Z2158,Z3460,Z5582⟩,⟨⟨Z1324,Z6904,Z1324,Z1324⟩,(R u48 Z2360 48),Z4752,Z5859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z5868,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u89 Z1337 89),(R Z6934 u85 85),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2375 112),Z4763⟩,⟨⟨Z378,Z6110,Z378,Z378⟩,⟨(R u96 Z1558 96),Z7398,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u118 (R u117 Z2768 117) 118),Z5072⟩,⟨⟨Z694,Z6424,Z694,Z694⟩,⟨(R u99 Z1846 99),(R Z7619 u119 119),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z3103,Z5293⟩,⟨⟨(R Z1036 u68 68),(R Z6741 u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2177,Z3514,Z5603⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5955 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1382 u25 25),(R Z7018 u119 119),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u48 Z2411 48),Z4822⟩,⟨⟨Z505,Z6164,Z505,Z505⟩,⟨(R u96 Z1606 96),(R Z7452 u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2847,Z5127⟩,⟨⟨(R Z749 u11 11),(R Z6488 u85 85),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1950 u54 54),(R Z7671 u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3182 u54 54),Z5339⟩,⟨⟨(R Z1121 u54 54),(R Z6787 u68 68),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u99 Z2232 99),Z3656,Z5712⟩⟩,⟨⟨⟨Z284,(R Z5992 u68 68),Z284,Z284⟩,⟨(R u32 Z1432 32),(R Z7103 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2474 112),Z4900⟩,⟨⟨(R Z588 u11 11),(R Z6320 u101 101),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1650 96),(R Z7502 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2994 u114 114) u121 121),Z5184⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6644,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2041 48),(R u48 (R u32 Z3284 32) 48),Z5502⟩,⟨⟨(R Z1195 u85 85),(R (R Z6817 u68 68) u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2275 112),Z3827,Z5748⟩⟩,⟨⟨⟨Z330,Z6036,Z330,Z330⟩,⟨(R u89 Z1504 89),(R Z7203 u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,Z2648,Z5053⟩,⟨⟨Z654,(R Z6372 u101 101),Z654,Z654⟩,⟨Z1753,(R (R Z7577 u85 85) u125 125),Z1753,Z1753⟩,Z3035,Z5242⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6717 u68 68),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3399,Z5562⟩,⟨⟨(R u96 Z1235 96),(R (R Z6865 u68 68) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2342 u101 101) u125 125),Z3877,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z5875 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 Z1341 89),(R Z6959 u85 85),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u112 Z2385 112),Z4773⟩,⟨⟨(R Z405 u68 68),(R Z6122 u85 85),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1574 32),(R Z7411 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u118 Z2775 118),Z5087⟩,⟨⟨Z703,Z6440,Z703,Z703⟩,⟨(R Z1870 u68 68),(R Z7631 u125 125),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z3115,Z5305⟩,⟨⟨(R Z1040 u68 68),(R (R Z6752 u68 68) u85 85),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2183,Z3533,Z5652⟩⟩,⟨⟨⟨Z261,(R Z5961 u68 68),Z261,Z261⟩,⟨(R u89 (R u75 Z1398 75) 89),Z7050,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u112 Z2432 112),Z4854⟩,⟨⟨(R Z509 u73 73),Z6196,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1629 32),(R Z7465 u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2891 u119 119),Z5139⟩,⟨⟨Z777,(R Z6556 u119 119),Z777,Z777⟩,⟨(R Z1972 u101 101),(R (R Z7686 u85 85) u125 125),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3222,Z5381⟩,⟨⟨(R Z1142 u85 85),(R Z6793 u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2247 48),Z3675,Z5720⟩⟩,⟨⟨⟨Z290,(R Z6004 u68 68),Z290,Z290⟩,⟨(R u96 Z1446 96),(R Z7108 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2478 112),Z4905⟩,⟨⟨(R Z617 u68 68),(R Z6334 u119 119),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1654 96),(R (R Z7508 u85 85) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2998 u114 114),Z5191⟩,⟨⟨Z926,Z6664,Z926,Z926⟩,(R u48 Z2048 48),(R u112 (R u96 Z3310 96) 112),Z5526⟩,⟨⟨(R Z1199 u119 119),(R (R Z6823 u68 68) u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2287 112),Z3831,Z5771⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6048,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1523 32),Z7220,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5059⟩,⟨⟨Z664,Z6392,Z664,Z664⟩,⟨(R (R Z1762 u97 97) u114 114),Z7594,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z3051 u115 115) u121 121),Z5259⟩,⟨⟨Z992,(R Z6724 u68 68),Z992,Z992⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3437,Z5573⟩,⟨⟨(R u96 Z1245 96),(R (R Z6882 u68 68) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2346 u101 101) u125 125),Z3881,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z5907 u85 85),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1348,Z6968,Z1348,Z1348⟩,(R u112 Z2390 112),Z4785⟩,⟨⟨Z475,(R Z6138 u101 101),Z475,Z475⟩,⟨(R u32 Z1579 32),Z7417,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2795,Z5100⟩,⟨⟨Z721,(R Z6454 u85 85),Z721,Z721⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7660 u85 85) u101 101),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5318⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6760 u68 68) u119 119),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,(R (R Z2214 u11 11) u35 35),Z3575,Z5679⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z5970 u68 68),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1403 75),Z7075,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2456 48),Z4867⟩,⟨⟨(R u75 Z548 75),Z6212,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1638 32),(R Z7489 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2962,Z5145⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6604 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1993,Z7751,Z1993,Z1993⟩,Z3234,Z5412⟩,⟨⟨Z1160,(R Z6799 u68 68),Z1160,Z1160⟩,(R u48 Z2254 48),Z3716,Z5728⟩⟩,⟨⟨⟨Z298,(R Z6018 u68 68),Z298,Z298⟩,⟨(R u96 Z1457 96),(R (R Z7117 u85 85) u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2483 112),Z4926⟩,⟨⟨Z628,Z6342,Z628,Z628⟩,⟨(R u96 Z1658 96),(R Z7548 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3009,Z5203⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6696 u119 119),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 Z2064 112),Z3337,Z5537⟩,⟨⟨(R u32 Z1210 32),(R Z6841 u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2306,Z3860,Z5785⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6076,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1533 32),(R Z7231 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2674,Z5064⟩,⟨⟨(R Z670 u73 73),(R Z6404 u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z7609 u101 101),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,Z3056,Z5264⟩,⟨⟨Z1014,(R (R Z6730 u68 68) u125 125),Z1014,Z1014⟩,Z2145,Z3454,Z5579⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6897 u119 119),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2351 48),Z4746,Z5846⟩⟩⟩,⟨⟨⟨⟨Z159,Z5946,Z159,Z159⟩,⟨Z1360,(R Z6979 u85 85),Z1360,Z1360⟩,(R u48 Z2406 48),Z4812⟩,⟨⟨Z499,Z6148,Z499,Z499⟩,⟨(R u96 Z1600 96),(R (R Z7426 u85 85) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5110⟩,⟨⟨Z739,(R Z6468 u85 85),Z739,Z739⟩,⟨Z1929,(R (R (R Z7666 u85 85) u101 101) u125 125),Z1929,Z1929⟩,Z3165,Z5332⟩,⟨⟨Z1100,(R Z6780 u68 68),Z1100,Z1100⟩,(R u99 Z2226 99),Z3618,Z5701⟩⟩,⟨⟨⟨Z277,(R (R Z5982 u68 68) u85 85),Z277,Z277⟩,⟨(R u32 Z1425 32),Z7097,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2465 48),Z4884⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6298,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),(R Z7497 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2985,Z5160⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6624 u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R (R Z7814 u101 101) u119 119) u125 125),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3264,Z5422⟩,⟨⟨Z1165,(R (R Z6810 u68 68) u101 101),Z1165,Z1165⟩,(R u48 Z2261 48),Z3761,Z5743⟩⟩,⟨⟨⟨Z308,(R (R Z6026 u68 68) u125 125),Z308,Z308⟩,⟨Z1476,(R Z7159 u119 119),Z1476,Z1476⟩,Z2628,Z5007⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6354 u85 85),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z7570 u85 85) u101 101),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5224⟩,⟨⟨(R u3 Z944 3),(R Z6710 u125 125),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2083,Z3393,Z5547⟩,⟨⟨(R u32 Z1219 32),(R (R Z6847 u68 68) u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2312,Z3873,Z5795⟩⟩,⟨⟨⟨Z357,Z6096,Z357,Z357⟩,⟨(R u96 Z1547 96),(R Z7236 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2679 u115 115),Z5068⟩,⟨⟨Z678,(R Z6420 u101 101),Z678,Z678⟩,⟨(R Z1839 u35 35),(R Z7614 u119 119),(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z3078,Z5272⟩,⟨⟨Z1019,(R Z6735 u68 68),Z1019,Z1019⟩,Z2159,Z3462,Z5583⟩,⟨⟨Z1327,(R Z6905 u85 85),Z1327,Z1327⟩,(R u48 Z2361 48),Z4753,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z5870,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u89 Z1338 89),(R Z6938 u101 101),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2376 112),Z4767⟩,⟨⟨Z379,Z6114,Z379,Z379⟩,⟨(R u96 Z1559 96),(R Z7403 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 (R u117 Z2769 117) 118),Z5073⟩,⟨⟨Z695,Z6428,Z695,Z695⟩,⟨(R u99 Z1847 99),Z7620,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z3104,Z5298⟩,⟨⟨Z1037,(R Z6745 u68 68),Z1037,Z1037⟩,Z2179,Z3515,Z5624⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5956 u68 68),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1388 89),Z7019,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2428 112),Z4825⟩,⟨⟨(R Z506 u73 73),(R Z6168 u125 125),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1607 96),(R Z7461 u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2864 u54 54),Z5133⟩,⟨⟨(R u75 Z761 75),(R (R Z6492 u85 85) u125 125),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u118 Z1962 118),(R (R Z7672 u85 85) u125 125),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z3184 u54 54),Z5362⟩,⟨⟨(R u118 Z1134 118),(R Z6790 u68 68),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u99 (R u75 Z2233 75) 99),Z3658,Z5714⟩⟩,⟨⟨⟨Z285,(R (R Z5998 u68 68) u101 101),Z285,Z285⟩,⟨(R u96 Z1440 96),Z7104,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2475 112),Z4902⟩,⟨⟨(R Z590 u11 11),Z6322,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1651 96),(R (R Z7504 u85 85) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2995 u121 121),Z5185⟩,⟨⟨Z920,Z6648,Z920,Z920⟩,(R u48 Z2044 48),(R u112 (R u96 Z3300 96) 112),Z5505⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6819 u68 68) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 Z2279 112),Z3828,Z5749⟩⟩,⟨⟨⟨Z340,Z6042,Z340,Z340⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z7215 u85 85),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5056⟩,⟨⟨Z658,Z6378,Z658,Z658⟩,⟨Z1756,(R Z7589 u101 101),Z1756,Z1756⟩,(R (R Z3046 u115 115) u121 121),Z5247⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6719 u68 68) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2110,Z3432,Z5563⟩,⟨⟨(R u96 Z1236 96),(R (R Z6868 u68 68) u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2343 u101 101),Z3878,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u89 Z1342 89),(R Z6963 u101 101),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2386 112),Z4775⟩,⟨⟨Z459,(R Z6124 u85 85),Z459,Z459⟩,⟨(R u32 Z1575 32),Z7413,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u118 Z2776 118),Z5088⟩,⟨⟨Z706,Z6444,Z706,Z706⟩,⟨Z1873,(R (R Z7644 u85 85) u101 101),Z1873,Z1873⟩,Z3121,Z5306⟩,⟨⟨(R Z1041 u68 68),(R Z6754 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,Z2184,Z3564,Z5658⟩⟩,⟨⟨⟨Z262,(R Z5962 u68 68),Z262,Z262⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z7052 u125 125),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u112 Z2434 112),Z4857⟩,⟨⟨(R Z510 u73 73),(R Z6202 u101 101),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1632 32),(R Z7466 u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2946,Z5141⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6560,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1977,(R Z7741 u101 101),Z1977,Z1977⟩,Z3225,Z5389⟩,⟨⟨Z1148,(R (R Z6794 u68 68) u85 85),Z1148,Z1148⟩,(R u48 Z2248 48),Z3677,Z5723⟩⟩,⟨⟨⟨Z291,(R Z6008 u68 68),Z291,Z291⟩,⟨(R u96 Z1450 96),(R (R Z7110 u85 85) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2479 112),Z4906⟩,⟨⟨Z618,(R Z6336 u119 119),Z618,Z618⟩,⟨(R u96 Z1655 96),(R Z7539 u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2999,Z5192⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6668,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u48 Z2050 48),Z3331,Z5529⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z6827 u68 68) u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2295,Z3832,Z5779⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6050,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1530 32),Z7224,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2671,Z5060⟩,⟨⟨(R Z665 u73 73),(R Z6398 u125 125),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7596 u125 125),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z3052,Z5260⟩,⟨⟨Z993,(R Z6725 u68 68),Z993,Z993⟩,Z2136,Z3439,Z5574⟩,⟨⟨(R u89 Z1281 89),Z6888,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R (R Z2347 u101 101) u125 125),Z3886,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5930,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1350,(R Z6970 u125 125),Z1350,Z1350⟩,(R u48 Z2402 48),Z4794⟩,⟨⟨Z478,(R Z6140 u101 101),Z478,Z478⟩,⟨(R u32 Z1581 32),Z7420,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2796,Z5101⟩,⟨⟨Z723,(R Z6456 u85 85),Z723,Z723⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7661 u85 85) u101 101),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5322⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6761 u68 68),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,(R u99 Z2217 99),Z3615,Z5686⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z5974 u68 68),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1406 75),Z7082,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2457 48),Z4868⟩,⟨⟨(R u75 Z557 75),Z6224,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1642 32),Z7491,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2965,Z5146⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6608 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1997,(R Z7753 u125 125),Z1997,Z1997⟩,Z3235,Z5414⟩,⟨⟨Z1161,(R (R Z6802 u68 68) u119 119),Z1161,Z1161⟩,(R u48 Z2255 48),Z3758,Z5730⟩⟩,⟨⟨⟨Z299,(R Z6020 u68 68),Z299,Z299⟩,⟨(R u96 Z1458 96),(R (R Z7151 u101 101) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2484 112),Z4932⟩,⟨⟨Z634,(R Z6346 u125 125),Z634,Z634⟩,⟨Z1712,Z7550,Z1712,Z1712⟩,Z3018,Z5211⟩,⟨⟨Z936,(R (R Z6700 u119 119) u125 125),Z936,Z936⟩,(R u112 Z2065 112),Z3339,Z5538⟩,⟨⟨(R u32 Z1215 32),(R (R Z6844 u68 68) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2309,Z3861,Z5786⟩⟩,⟨⟨⟨Z353,Z6080,Z353,Z353⟩,⟨(R u32 Z1534 32),(R Z7232 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2675 u114 114) u115 115),Z5065⟩,⟨⟨Z671,Z6410,Z671,Z671⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z7610 u101 101),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,Z3066,Z5265⟩,⟨⟨Z1015,(R Z6731 u68 68),Z1015,Z1015⟩,Z2146,Z3456,Z5580⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6899,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2352 48),Z4750,Z5849⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5951 u125 125),Z160,Z160⟩,⟨Z1369,(R (R Z6981 u85 85) u125 125),Z1369,Z1369⟩,(R u48 Z2407 48),Z4816⟩,⟨⟨Z500,(R Z6154 u119 119),Z500,Z500⟩,⟨(R u96 Z1601 96),(R Z7428 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5114⟩,⟨⟨Z740,(R Z6472 u85 85),Z740,Z740⟩,⟨Z1931,(R Z7667 u85 85),Z1931,Z1931⟩,(R Z3179 u54 54),Z5334⟩,⟨⟨Z1101,(R Z6783 u68 68),Z1101,Z1101⟩,(R u99 Z2229 99),Z3619,Z5704⟩⟩,⟨⟨⟨Z281,(R (R Z5984 u68 68) u85 85),Z281,Z281⟩,⟨(R u32 Z1426 32),(R Z7099 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2471 48),Z4888⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6300,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),Z7498,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2988,Z5164⟩,⟨⟨Z883,(R (R Z6628 u101 101) u125 125),Z883,Z883⟩,(R u48 Z2035 48),(R u48 (R u32 Z3274 32) 48),Z5453⟩,⟨⟨Z1167,(R Z6811 u68 68),Z1167,Z1167⟩,(R u112 Z2269 112),Z3762,Z5744⟩⟩,⟨⟨⟨Z309,(R (R Z6028 u68 68) u125 125),Z309,Z309⟩,⟨Z1481,(R Z7171 u125 125),Z1481,Z1481⟩,Z2645,Z5028⟩,⟨⟨Z646,(R Z6356 u85 85),Z646,Z646⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7571 u85 85),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5230⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6712 u125 125),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3394,Z5548⟩,⟨⟨(R u32 Z1221 32),(R (R Z6856 u68 68) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2313,Z3874,Z5801⟩⟩,⟨⟨⟨Z359,(R Z6098 u125 125),Z359,Z359⟩,⟨(R u96 Z1548 96),(R (R Z7237 u85 85) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u118 (R u117 Z2762 117) 118),Z5069⟩,⟨⟨Z679,Z6421,Z679,Z679⟩,⟨(R Z1843 u35 35),Z7615,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z3080,Z5277⟩,⟨⟨Z1024,(R (R Z6736 u68 68) u85 85),Z1024,Z1024⟩,Z2170,Z3463,Z5585⟩,⟨⟨(R Z1330 u25 25),Z6910,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u48 Z2362 48),Z4754,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z67 65),Z5871,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 Z1339 89),(R Z6942 u119 119),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u112 Z2377 112),Z4768⟩,⟨⟨Z403,Z6118,Z403,Z403⟩,⟨(R u96 Z1561 96),Z7404,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u118 (R u117 Z2770 117) 118),Z5077⟩,⟨⟨Z697,(R Z6434 u119 119),Z697,Z697⟩,⟨(R u99 Z1852 99),(R Z7622 u125 125),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z3108,Z5303⟩,⟨⟨(R Z1038 u68 68),(R (R Z6747 u68 68) u125 125),(R Z1038 u68 68),(R Z1038 u68 68)⟩,Z2180,Z3528,Z5646⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R Z5958 u68 68),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z7035 u125 125),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u112 Z2429 112),Z4837⟩,⟨⟨(R Z507 u73 73),Z6174,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1627 32),(R Z7462 u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2865,Z5137⟩,⟨⟨(R u75 Z768 75),(R Z6540 u101 101),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u118 Z1967 118),(R (R Z7677 u85 85) u125 125),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R Z3207 u125 125),Z5368⟩,⟨⟨(R u118 Z1139 118),(R Z6791 u68 68),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u99 (R u75 Z2235 75) 99),Z3660,Z5715⟩⟩,⟨⟨⟨Z286,(R (R Z5999 u68 68) u101 101),Z286,Z286⟩,⟨(R u96 Z1444 96),Z7105,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2476 112),Z4903⟩,⟨⟨Z591,Z6324,Z591,Z591⟩,⟨(R u96 Z1652 96),(R Z7505 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2996 u114 114) u121 121),Z5186⟩,⟨⟨Z921,(R Z6652 u125 125),Z921,Z921⟩,(R u48 Z2045 48),(R u112 (R u96 Z3306 96) 112),Z5508⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z6821 u68 68) u85 85) u101 101),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 Z2280 112),Z3829,Z5752⟩⟩,⟨⟨⟨Z341,Z6044,Z341,Z341⟩,⟨(R u32 Z1521 32),Z7217,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5057⟩,⟨⟨Z659,Z6380,Z659,Z659⟩,⟨(R (R Z1759 u97 97) u114 114),Z7590,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z3047 u115 115) u121 121),Z5253⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6721 u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3433,Z5564⟩,⟨⟨(R u96 Z1238 96),(R (R Z6870 u68 68) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2344 u125 125),Z3879,Z5830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1343 89),Z6964,(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u112 Z2387 112),Z4779⟩,⟨⟨Z471,Z6130,Z471,Z471⟩,⟨(R u32 Z1576 32),(R Z7415 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u118 Z2780 118),Z5091⟩,⟨⟨Z718,(R Z6446 u125 125),Z718,Z718⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7645 u85 85),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5309⟩,⟨⟨Z1044,(R (R Z6756 u68 68) u101 101),Z1044,Z1044⟩,Z2188,Z3566,Z5662⟩⟩,⟨⟨⟨Z263,(R Z5963 u68 68),Z263,Z263⟩,⟨(R u89 Z1401 89),Z7069,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2435 112),Z4858⟩,⟨⟨(R u75 Z544 75),(R Z6204 u101 101),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1633 32),(R (R Z7467 u101 101) u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2958,Z5143⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6564,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1980,(R Z7745 u101 101),Z1980,Z1980⟩,Z3226,Z5409⟩,⟨⟨Z1152,(R Z6796 u68 68),Z1152,Z1152⟩,(R u48 Z2249 48),Z3708,Z5724⟩⟩,⟨⟨⟨Z295,(R (R Z6014 u68 68) u119 119),Z295,Z295⟩,⟨(R u96 Z1452 96),(R Z7111 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2480 112),Z4910⟩,⟨⟨Z621,Z6338,Z621,Z621⟩,⟨(R u96 Z1656 96),(R (R Z7542 u101 101) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3005,Z5193⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6672 u125 125),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2058 112),Z3333,Z5531⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6828 u68 68) u85 85) u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2301,Z3858,Z5780⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6056 u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1531 32),(R Z7226 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2672,Z5062⟩,⟨⟨(R Z666 u73 73),(R Z6400 u125 125),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u99 Z1796 99),(R Z7605 u101 101),(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3054,Z5261⟩,⟨⟨Z999,(R (R Z6727 u68 68) u119 119),Z999,Z999⟩,Z2141,Z3451,Z5576⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6893 u101 101),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2349 48),Z4735,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5942,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1353,(R Z6975 u85 85),Z1353,Z1353⟩,(R u48 Z2404 48),Z4799⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6142,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1582 32),(R Z7422 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2797,Z5106⟩,⟨⟨Z724,(R (R Z6462 u85 85) u101 101),Z724,Z724⟩,⟨Z1924,(R (R Z7664 u85 85) u101 101),Z1924,Z1924⟩,Z3158,Z5328⟩,⟨⟨Z1095,(R (R Z6763 u68 68) u125 125),Z1095,Z1095⟩,(R u99 Z2223 99),Z3616,Z5692⟩⟩,⟨⟨⟨Z275,(R Z5978 u68 68),Z275,Z275⟩,⟨(R u32 Z1419 32),Z7088,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2461 48),Z4875⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6228,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),(R Z7493 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5147⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6616 u101 101) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z2010 99),(R Z7800 u101 101),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R Z3260 u125 125),Z5416⟩,⟨⟨Z1163,(R (R Z6805 u68 68) u125 125),Z1163,Z1163⟩,(R u48 Z2259 48),Z3759,Z5731⟩⟩,⟨⟨⟨Z300,(R Z6022 u68 68),Z300,Z300⟩,⟨Z1466,(R Z7154 u119 119),Z1466,Z1466⟩,(R u112 Z2485 112),Z4978⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6348 u125 125),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7551 u125 125),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5217⟩,⟨⟨Z941,Z6704,Z941,Z941⟩,(R u112 Z2067 112),Z3341,Z5540⟩,⟨⟨(R u32 Z1216 32),(R Z6845 u68 68),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2310,Z3863,Z5787⟩⟩,⟨⟨⟨Z354,(R Z6088 u119 119),Z354,Z354⟩,⟨(R u32 Z1535 32),(R (R Z7234 u85 85) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2676 u114 114) u115 115),Z5066⟩,⟨⟨Z676,Z6412,Z676,Z676⟩,⟨Z1818,(R (R Z7611 u101 101) u125 125),Z1818,Z1818⟩,Z3067,Z5266⟩,⟨⟨Z1016,(R Z6733 u68 68),Z1016,Z1016⟩,Z2156,Z3458,Z5581⟩,⟨⟨Z1307,(R Z6900 u125 125),Z1307,Z1307⟩,(R u48 Z2359 48),Z4751,Z5852⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5953 u68 68),Z161,Z161⟩,⟨Z1378,(R (R Z7012 u101 101) u119 119),Z1378,Z1378⟩,(R u48 Z2408 48),Z4817⟩,⟨⟨Z501,(R Z6156 u119 119),Z501,Z501⟩,⟨(R u96 Z1602 96),(R Z7445 u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z5116⟩,⟨⟨(R Z747 u11 11),(R (R Z6480 u85 85) u119 119),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1946,(R (R Z7669 u85 85) u119 119),Z1946,Z1946⟩,(R Z3180 u54 54),Z5336⟩,⟨⟨(R Z1117 u54 54),(R (R Z6785 u68 68) u101 101),(R Z1117 u54 54),(R Z1117 u54 54)⟩,(R u99 (R u75 Z2230 75) 99),Z3620,Z5706⟩⟩,⟨⟨⟨Z282,(R Z5989 u68 68),Z282,Z282⟩,⟨(R u32 Z1430 32),Z7100,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2472 112),Z4896⟩,⟨⟨Z579,(R Z6302 u85 85),Z579,Z579⟩,⟨(R u96 Z1648 96),Z7499,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2991,Z5173⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6632,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R u48 Z2038 48),(R u48 (R u32 Z3280 32) 48),Z5459⟩,⟨⟨Z1180,(R (R Z6814 u68 68) u119 119),Z1180,Z1180⟩,(R u112 Z2273 112),Z3763,Z5745⟩⟩,⟨⟨⟨Z310,Z6029,Z310,Z310⟩,⟨Z1486,Z7189,Z1486,Z1486⟩,Z2646,Z5049⟩,⟨⟨Z647,Z6362,Z647,Z647⟩,⟨Z1749,(R Z7572 u85 85),Z1749,Z1749⟩,Z3031,Z5231⟩,⟨⟨Z967,(R Z6714 u68 68),Z967,Z967⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3395,Z5558⟩,⟨⟨(R u96 Z1229 96),(R (R Z6860 u68 68) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2314,Z3875,Z5810⟩⟩,⟨⟨⟨Z360,(R Z6100 u125 125),Z360,Z360⟩,⟨(R u96 Z1549 96),(R Z7249 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u118 (R u117 Z2763 117) 118),Z5070⟩,⟨⟨Z680,Z6422,Z680,Z680⟩,⟨Z1844,Z7616,Z1844,Z1844⟩,Z3099,Z5280⟩,⟨⟨Z1028,(R Z6738 u68 68),Z1028,Z1028⟩,Z2171,Z3465,Z5586⟩,⟨⟨Z1333,(R Z6916 u125 125),Z1333,Z1333⟩,(R u48 Z2363 48),Z4757,Z5865⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18959 ok18959)

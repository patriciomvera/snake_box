import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26045 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9372080983420424912926) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136868) (lf 7305604282303086018568) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415315) (lf 909811792090578970) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 8707908145663846449220) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 82209907429036952849055752) (lf 8043735281518988918842) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 6051225687487578062860) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 90163309264932) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863))) (node (node (lf 34636696870927) (lf 76969169657868) (lf 34636696870927) (lf 34636696870927)) (node (lf 48933166964805) (lf 9002920912068589207564) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016041) (lf 9002893904764476096550) (lf 16712016041) (lf 16712016041)) (lf 3539291)) (node (node (lf 32438747504683) (lf 141303082745906) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858267791) (lf 1125977980355887118) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028053) (lf 891820483057057842) (lf 139104933028053) (lf 139104933028053)) (lf 7379481334988652527632))) (node (node (node (lf 900812294652559497) (lf 9372080988917983051816) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974287311014) (lf 891787497708011528) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 1107970178647736346) (lf 8120901705) (lf 8120901705)) (node (lf 3219847) (lf 8560235114981610897478) (lf 3219847) (lf 3219847))) (node (node (lf 12080873624) (lf 9372026963314640552008) (lf 12080873624) (lf 12080873624)) (node (lf 17114325175) (lf 7748371178268217606156) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 7305793448880598712356) (lf 14967038159) (lf 14967038159)) (lf 3326259)) (node (node (lf 1351717) (lf 1157540562485264398) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 6051225688587089690638) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 108856349179946) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)) (node (node (lf 90673421238059478307651596) (lf 1044943976006484038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416017) (lf 7748542316153569624078) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 1126008766681628722) (lf 140204310192311) (lf 140204310192311)) (lf 9372026936926361485336))) (node (node (node (lf 10537279629) (lf 9372026947921477763116) (lf 10537279629) (lf 10537279629)) (node (lf 12416524441) (lf 7305793433487435923464) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 9076689881661633511450) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 9224480031222948347974) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028833030774792) (lf 9372081009808703979598) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105533) (lf 1062926485121482764) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 8560199067492894195748) (lf 1810649) (lf 1810649)) (lf 3178821)) (node (node (lf 161631833489447) (lf 1157552657918656538) (lf 161631833489447) (lf 161631833489447)) (node (lf 14698537163) (lf 7748371179367729233934) (lf 14698537163) (lf 14698537163)) (node (lf 1135039063399170220) (lf 1107993268392067114) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3277173)) (node (node (lf 105015105872015) (lf 1098993766457311314) (lf 105015105872015) (lf 105015105872015)) (node (lf 63228026216531) (lf 9224416950041839468558) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 1099005860212703282) (lf 2056315) (lf 2056315)) (lf 9150566931048665137180))) (node (node (node (lf 1215997190170869775) (lf 9372026952319524274228) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 137451571470490) (lf 9224281838754483224584) (lf 137451571470490) (lf 137451571470490)) (node (lf 8191345281055680184474) (lf 9003056027753991962650) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473693) (lf 9076897073632771997770) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 141302814277665) (lf 12550643867) (lf 12550643867)) (node (lf 14295834821) (lf 7748515293456293724172) (lf 14295834821) (lf 14295834821)) (node (lf 2007277) (lf 137449960325156) (lf 2007277) (lf 2007277)) (lf 3244363)) (node (node (lf 101716168335525) (lf 1157559255793827878) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 909805195020812302) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896947) (lf 1044950569250865194) (lf 7986896947) (lf 7986896947)) (lf 3277179)) (node (node (lf 11879702697) (lf 7305541231908302716936) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 8560027925209495666714) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654822838458) (lf 8707755023276515573828) (lf 139654822838458) (lf 139654822838458)) (lf 8043618172535514284062)))) (node (node (node (node (lf 40134926082057) (lf 8043618178033072422952) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675520925860) (lf 8707556831907562078216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164807) (lf 10335109146) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118423230) (lf 134153572876356) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 114910844559497) (lf 9371927876426256826426) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228341791) (lf 7305604284502109274124) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1044925280483098660) (lf 6376087631) (lf 6376087631)) (node (lf 3506473) (lf 134156257230956) (lf 3506473) (lf 3506473))) (node (node (lf 10551960982613844549658) (lf 1157552656979132428) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57730333745223) (lf 8707809035685718540300) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 108862791794726) (lf 132506789159081) (lf 132506789159081)) (lf 3440993)) (node (node (lf 1342130966965370923) (lf 891820489163980868) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 936862535504150670) (lf 8560172033800502018062) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980549813) (lf 1062957271447273522) (lf 16980549813) (lf 16980549813)) (lf 8043681215233716191248))) (node (node (node (lf 1269903) (lf 7379535393577343860780) (lf 1269903) (lf 1269903)) (node (lf 8120639543) (lf 1062924286098227208) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 8560172040397571784730) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 9224317901636362715206) (lf 3416479) (lf 3416479))) (node (node (lf 14228553884) (lf 8855392030659290234956) (lf 14228553884) (lf 14228553884)) (node (lf 516153) (lf 747674507313201164) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 107763145932836) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 160532187643941) (lf 1062927586042937358) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560262138234951729288) (lf 7305604285601620901902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 129749620244522) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)) (node (node (lf 1062952877965025444) (lf 1157559257941311558) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448465) (lf 9002920913168100835342) (lf 14027448465) (lf 14027448465)) (node (lf 136356019486902) (lf 13556596786) (lf 136356019486902) (lf 136356019486902)) (lf 6862900449926877265948))) (node (node (node (lf 13758603405) (lf 9371765740242601426990) (lf 13758603405) (lf 13758603405)) (node (lf 33539064422427) (lf 9002893888271801679880) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 111061009776666) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440913) (lf 9002956974950468698186) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 9372081014206750490710) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 882782497342373900) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 9076707901557701165092) (lf 1777873) (lf 1777873)) (lf 3293509)) (node (node (lf 12215189671) (lf 1157559254988521498) (lf 12215189671) (lf 12215189671)) (node (lf 51132458688581) (lf 9002749776382260445198) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132188794928) (lf 1044943972181000234) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3211639)) (node (node (lf 104465417232526) (lf 1157559260223012968) (lf 104465417232526) (lf 104465417232526)) (node (lf 12470512453668972429395) (lf 9224434964440348983310) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727732068443) (lf 1099008059235991602) (lf 68727732068443) (lf 68727732068443)) (lf 9372062967922403770396))) (node (node (node (lf 13892722831) (lf 9297996782744185028662) (lf 13892722831) (lf 13892722831)) (node (lf 4094124061) (lf 9002956938666584981512) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 9003074042152501477402) (lf 6241869909) (lf 6241869909)) (node (lf 3490079) (lf 127557442535506) (lf 3490079) (lf 3490079))) (node (node (lf 981886983952629915) (lf 1157509775756574728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 47834058006599) (lf 9002893890470824935436) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007205) (lf 891803990382428198) (lf 2007205) (lf 2007205)) (lf 3490125)) (node (node (lf 128104984289447) (lf 141303082745898) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707800064226900869260) (lf 9529802766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 1108000964973576234) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 3691421747) (lf 6051171642093026263048) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 9076536759274302636058) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366109) (lf 9224263857341322543172) (lf 68727329366109) (lf 68727329366109)) (lf 8043681222930297585694)))) (node (node (node (node (lf 92919001391241) (lf 9150503887250951602216) (lf 92919001391241) (lf 92919001391241)) (node (lf 65424767508519) (lf 7453223270889304653832) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 882790193923768346) (lf 16577650887) (lf 16577650887)) (node (lf 1056893) (lf 9224471022924181962820) (lf 1056893) (lf 1056893))) (node (node (lf 7674638256168252833928) (lf 9372062984415078187066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 84671790792716) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 882795691481907236) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 135256305746036) (lf 3244331) (lf 3244331))) (node (node (lf 270367) (lf 1157559254048997388) (lf 270367) (lf 270367)) (node (lf 99135754527527676485861384) (lf 9076842996352382992396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 9224281855247157641254) (lf 7315742795) (lf 7315742795)) (lf 3539297)) (node (node (lf 33538124898341) (lf 1157552660737228868) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 9076680867865308987406) (lf 1712209) (lf 1712209)) (node (lf 66528440377431) (lf 1126007667169984562) (lf 66528440377431) (lf 66528440377431)) (lf 9372062961325334003728))) (node (node (node (lf 1155085) (lf 7527172396562072010796) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 909801896485994504) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 9076680874462378754074) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))) (node (node (lf 14429905055) (lf 9150666036628746534988) (lf 14429905055) (lf 14429905055)) (node (lf 1564861) (lf 8707610877302113878028) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 7748524313849688014884) (lf 761937) (lf 761937)) (lf 3350935)) (node (node (lf 11611218085) (lf 1107974028549603342) (lf 11611218085) (lf 11611218085)) (node (lf 50033081294923) (lf 8707556835206096961550) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734148749316948012) (lf 137447141163050) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3408241)) (node (node (lf 8707709976289488437388) (lf 1157559258209747018) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 8707809036785230168078) (lf 16174948497) (lf 16174948497)) (node (lf 66528440295513) (lf 1044950569250865202) (lf 66528440295513) (lf 66528440295513)) (lf 7379508363183486566428))) (node (node (node (lf 112711552868493) (lf 9150512897748741242926) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439015923739) (lf 8707754990291166740488) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003676356819) (lf 8560235090792355086362) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408153) (lf 9003056054142271029322) (lf 3408153) (lf 3408153))) (node (node (lf 3959660571) (lf 9372063002007264231514) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1044912086343630860) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 115459727441956) (lf 1712289) (lf 1712289)) (lf 3227975)) (node (node (lf 31338833174565) (lf 90168610930724) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 7305658328797149446158) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011328954544) (lf 1126008766681628714) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3408249)) (node (node (lf 7583703087) (lf 17248977012) (lf 7583703087) (lf 7583703087)) (node (lf 14631485651) (lf 9224480000436622770190) (lf 14631485651) (lf 14631485651)) (node (lf 69827243696219) (lf 16509747250) (lf 69827243696219) (lf 69827243696219)) (lf 7527046288075924013086))) (node (node (node (lf 1187857) (lf 9298140897932261146678) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 639588116256112652) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 135250265948186) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 129756465823826) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 1157540562082611208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167328839) (lf 8560181039900245147660) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642313) (lf 1044926379994791974) (lf 66528037642313) (lf 66528037642313)) (lf 3375445)) (node (node (lf 97318121808009) (lf 141304022384682) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 891790796242960398) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 1108013059601661994) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 7717969971) (lf 7748272096877392019464) (lf 7717969971) (lf 7717969971)) (node (lf 14832804037) (lf 7748380193164053757978) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672121417788) (lf 9002920942854914785348) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043735266125826129950)))) (node (node (node (node (lf 92369178460297) (lf 9371927866530652176424) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639143) (lf 7305658325498614562824) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 1044919782925025306) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 8707773038774536716358) (lf 2105597) (lf 2105597))) (node (node (lf 12147990681) (lf 9371864833728054919240) (lf 12147990681) (lf 12147990681)) (node (lf 12819325087) (lf 738667308058443788) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1062939679261081636) (lf 14967070935) (lf 14967070935)) (lf 3506477)) (node (node (lf 1319071) (lf 1157515273717448718) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 134149814779916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7181262891) (lf 9076861025044543668262) (lf 7181262891) (lf 7181262891)) (lf 3260771)) (node (node (lf 59926403964941) (lf 17248583748) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 8560181040999756775438) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086116386258998) (lf 1062958370958917682) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 7527046284777389129752))) (node (node (node (lf 42334217805837) (lf 9150503889449974857772) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 9127215112) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 8560181047596826542106) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 134153707094086) (lf 3326217) (lf 3326217))) (node (node (lf 14362787998) (lf 9372062994310682837068) (lf 14362787998) (lf 14362787998)) (node (lf 2105535) (lf 891789696731267084) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 9002902910864219226148) (lf 1827033) (lf 1827033)) (lf 3473729)) (node (node (lf 1368103) (lf 1157532866709061658) (lf 1368103) (lf 1368103)) (node (lf 1486246157188956235) (lf 738668407570071566) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139104396091565) (lf 1044942872669356074) (lf 139104396091565) (lf 139104396091565)) (lf 3506545)) (node (node (lf 25841409253391) (lf 1157554860700041298) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757764691) (lf 8707908115977032499214) (lf 63227757764691) (lf 63227757764691)) (node (lf 9445854497302812360920) (lf 1108000964973576242) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9371783744745506291740))) (node (node (node (lf 25840603766799) (lf 9150485879449511854132) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558541550665754) (lf 8707773004689676255240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 9076743924857162055706) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 9076861044835752968266) (lf 3522841) (lf 3522841))) (node (node (lf 6107160603) (lf 9372081028500401651824) (lf 6107160603) (lf 6107160603)) (node (lf 178126521434181) (lf 1107962482066341900) (lf 178126521434181) (lf 178126521434181)) (node (lf 1941737) (lf 129753378816036) (lf 1941737) (lf 1941737)) (lf 3490121)) (node (node (lf 57727112224777) (lf 1157554857613033508) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 9224119712466432475150) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679251) (lf 13556596778) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 3288670225) (lf 5239505895649074839560) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 7231862351899992031258) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654890217690) (lf 1126035154961088562) (lf 139654890217690) (lf 139654890217690)) (lf 7379508364282998194206))) (node (node (node (lf 26939175854089) (lf 8043681238323460374586) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 7748272099076415275020) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 9224480007033692536858) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 137453047332946) (lf 3162407) (lf 3162407))) (node (node (lf 14832345243) (lf 1157559253780561928) (lf 14832345243) (lf 14832345243)) (node (lf 14362935495) (lf 9076689873965052117004) (lf 14362935495) (lf 14362935495)) (node (lf 1621361844068098088) (lf 7305793449980110340134) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3539285)) (node (node (lf 8560081976655523119240) (lf 127552006717490) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 52232104534031) (lf 1062927584633176078) (lf 52232104534031) (lf 52232104534031)) (node (lf 13724936103172250681428) (lf 1126029657402867754) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539327)) (node (node (lf 33538661834789) (lf 6051225685288554807304) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 9002758790178584969242) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 115461874925636) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9298140884738121613342))))) (node (node (node (node (node (lf 22541666230281) (lf 7822194198753371848744) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622757) (lf 7453178234893030866952) (lf 12416622757) (lf 12416622757)) (node (lf 14564384979) (lf 945840589646413850) (lf 14564384979) (lf 14564384979)) (node (lf 14093889002893577273406) (lf 127556503011396) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 79724190736521) (lf 8855419042361449857082) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 693631311247785996) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 882795691481841700) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 9224435013918372233320) (lf 3326247) (lf 3326247))) (node (node (lf 52228882915343) (lf 76974471397388) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 9076707888363561631756) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 7748524314949199642662) (lf 15638012073) (lf 15638012073)) (lf 3318163)) (node (node (lf 58827831877675) (lf 1318962) (lf 58827831877675) (lf 58827831877675)) (node (lf 122609439695047) (lf 7305793436785970806798) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028021) (lf 909834881834975282) (lf 139104933028021) (lf 139104933028021)) (lf 9371765723749927010320))) (node (node (node (lf 1171597) (lf 7527082324569524437036) (lf 1171597) (lf 1171597)) (node (lf 3825655861) (lf 909801896485928968) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 7305793443383040573466) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 8707809067571555745862) (lf 3252619) (lf 3252619))) (node (node (lf 14228357272) (lf 9298276015816687157320) (lf 14228357272) (lf 14228357272)) (node (lf 12819226783) (lf 8560027917512914272268) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 7453367401470543560740) (lf 17114587351) (lf 17114587351)) (lf 3391797)) (node (node (lf 29140078370853) (lf 1044923633766301710) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 693632410759413774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 59930564993069) (lf 111055640870954) (lf 59930564993069) (lf 59930564993069)) (lf 3309929)) (node (node (lf 90673421238059478307602444) (lf 1157554859894734918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965201) (lf 8560199055398266290190) (lf 7583965201) (lf 7583965201)) (node (lf 139654621749462) (lf 945866977925742642) (lf 139654621749462) (lf 139654621749462)) (lf 9372062965723380514840))) (node (node (node (lf 11611021453) (lf 9298276000423524368428) (lf 11611021453) (lf 11611021453)) (node (lf 16711622825) (lf 7748515291257270468616) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 9224263834251578359834) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 8560235117180634153034) (lf 3211535) (lf 3211535))) (node (node (lf 1253513) (lf 9372026969911710318676) (lf 1253513) (lf 1253513)) (node (lf 1515697) (lf 9395585036) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 8707773020082839044132) (lf 1810641) (lf 1810641)) (lf 3195205)) (node (node (lf 161631833538599) (lf 1062934181702803482) (lf 161631833538599) (lf 161631833538599)) (node (lf 119860593524939) (lf 8560027918612425900046) (lf 119860593524939) (lf 119860593524939)) (node (lf 1974385) (lf 1126007667169984554) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 855780697969049742) (lf 1157559258746617938) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107619411) (lf 129751902421006) (lf 6107619411) (lf 6107619411)) (node (lf 69827377979499) (lf 1108013059601662002) (lf 69827377979499) (lf 69827377979499)) (lf 9298140883638609985564))) (node (node (node (lf 1216014783430770703) (lf 9372062981116543303732) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 137451705688218) (lf 8560235080896750436360) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029675162) (lf 9076843004048964386842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 9224471026222716846154) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 141303082745889) (lf 14698127515) (lf 14698127515)) (node (lf 14295867589) (lf 8560172032700990390284) (lf 14295867589) (lf 14295867589)) (node (lf 1941701) (lf 9076897052742051069988) (lf 1941701) (lf 1941701)) (lf 3293515)) (node (node (lf 92919941079177) (lf 17247387690) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 945833992576647182) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255332435) (lf 1062964968028782634) (lf 8255332435) (lf 8255332435)) (lf 3375485)) (node (node (lf 11879702673) (lf 7453115184498247565320) (lf 11879702673) (lf 11879702673)) (node (lf 14564368595) (lf 8707601877799440515098) (lf 14564368595) (lf 14564368595)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701)) (lf 9297996769550045495326)))) (node (node (node (node (lf 1188989885655154697) (lf 9297996775047603634216) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1499191) (lf 84671522357256) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 1098962979258712090) (lf 14430134471) (lf 14430134471)) (node (lf 1153061708849987774) (lf 135253084520516) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7674566190327676371080) (lf 9298239979323086733370) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 7453178237092054122508) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 1062939679261016100) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 137454792163436) (lf 3522857) (lf 3522857))) (node (node (lf 10551960982613844549646) (lf 1157554856002420748) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259986953) (lf 115458116829196) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 8707773021182350671910) (lf 136904835670185) (lf 136904835670185)) (lf 3473761)) (node (node (lf 1417261) (lf 1157536168062566468) (lf 1417261) (lf 1417261)) (node (lf 999913480378728590) (lf 8707745986390446866446) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16443416757) (lf 13153894450) (lf 16443416757) (lf 16443416757)) (lf 9371846788543219826704))) (node (node (node (lf 1663119) (lf 7527109346167288709164) (lf 1663119) (lf 1663119)) (node (lf 3825639449) (lf 1125974681820938248) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 8707745992987516633114) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 8707908146763358076998) (lf 3449251) (lf 3449251))) (node (node (lf 12282224793) (lf 9371900864724097204300) (lf 12282224793) (lf 12282224793)) (node (lf 516145) (lf 7231871351402665394188) (lf 516145) (lf 516145)) (node (lf 778329) (lf 9002893903664964468772) (lf 778329) (lf 778329)) (lf 3391803)) (node (node (lf 160532187676709) (lf 1157554856136638478) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443769480) (lf 7453178238191565750286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 409642) (lf 68726792233005) (lf 68726792233005)) (lf 3342701)) (node (node (lf 1062946280693858444) (lf 1044946172882255946) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 9076707889463073259534) (lf 16174948557) (lf 16174948557)) (node (lf 139654554370230) (lf 1098989367538040882) (lf 139654554370230) (lf 139654554370230)) (lf 8043492070646436053020))) (node (node (node (lf 13758734477) (lf 8043618181331607306286) (lf 13758734477) (lf 13758734477)) (node (lf 67624193450035) (lf 9076680864566774104072) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003542139091) (lf 9002920919765170602010) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 9076743951245441122378) (lf 3457297) (lf 3457297))) (node (node (lf 2080612379) (lf 9298239996915272777818) (lf 2080612379) (lf 2080612379)) (node (lf 2105521) (lf 891789696731332620) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 9224281854147646013476) (lf 2105561) (lf 2105561)) (lf 3342661)) (node (node (lf 12215238823) (lf 1157562553523453978) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710789) (lf 9076536752677232869390) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161131920359472) (lf 1062958370958917674) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3252619)) (node (node (lf 855780697969049742) (lf 17248911468) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 134149948997646) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732068411) (lf 1108015258624950322) (lf 68727732068411) (lf 68727732068411)) (lf 9372080982320913285148))) (node (node (node (lf 11745353871) (lf 9371846809433940754486) (lf 11745353871) (lf 11745353871)) (node (lf 8389107771) (lf 9076842994153359736840) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 9076861018447473901594) (lf 6241869901) (lf 6241869901)) (node (lf 3522847) (lf 9003056058540317540434) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 882794046778015752) (lf 1286173) (lf 1286173)) (node (lf 1468220762757857351) (lf 9224254819355742208012) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1613989) (lf 11140415526) (lf 1613989) (lf 1613989)) (lf 3490127)) (node (node (lf 101716168335497) (lf 344097) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 1098956382188945422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528306159669) (lf 1126015363751493674) (lf 66528306159669) (lf 66528306159669)) (lf 3473789)) (node (node (lf 3959857203) (lf 639585917232857096) (lf 3959857203) (lf 3959857203)) (node (lf 14295916741) (lf 9224110711864247484442) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366077) (lf 7748542345840383574084) (lf 68727329366077) (lf 68727329366077)) (lf 8043699237328807100446)))) (node (node (node (node (lf 110511187435657) (lf 9298077839840896450600) (lf 110511187435657) (lf 110511187435657)) (node (lf 65425170161715) (lf 7748371176069194350600) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401685) (lf 891797393312727066) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 9224480030123436720196) (lf 1056889) (lf 1056889))) (node (node (lf 417819) (lf 9372080998813587701818) (lf 417819) (lf 417819)) (node (lf 4228243487) (lf 9002704739286475030540) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 891802890870865956) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 137455329034356) (lf 3309867) (lf 3309867))) (node (node (lf 270365) (lf 1157560353560641548) (lf 270365) (lf 270365)) (node (lf 114912455614661) (lf 9003074034455920082956) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 115459861659686) (lf 7315742763) (lf 7315742763)) (lf 3162467)) (node (node (lf 24741897609229) (lf 1157554859760517188) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 9224254820455253835790) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 909835981346619442) (lf 66528440148023) (lf 66528440148023)) (lf 9372080975723843518480))) (node (node (node (lf 24740957921293) (lf 9371846803936382615596) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 945830694041829384) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 9224254827052323602458) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 9003074066341757288518) (lf 3178761) (lf 3178761))) (node (node (lf 12215107736) (lf 9298239989218691383372) (lf 12215107736) (lf 12215107736)) (node (lf 1564857) (lf 91268860657676) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 8560181053094384680996) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 12148088997) (lf 1157560353694859278) (lf 12148088997) (lf 12148088997)) (node (lf 58829174317131) (lf 84671925010446) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845393964) (lf 891820483057057834) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3441009)) (node (node (lf 1433647) (lf 1157552661676752978) (lf 1433647) (lf 1433647)) (node (lf 8855378520966094717072) (lf 115458251046926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440295481) (lf 1062964968028782642) (lf 66528440295481) (lf 66528440295481)) (lf 9371765730346996776988))) (node (node (node (lf 112711552966797) (lf 9372080992216517935150) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949035) (lf 108860778528776) (lf 67623924949035) (lf 67623924949035)) (node (lf 122610245066907) (lf 8707809043382299934746) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 9224416983027188301898) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 9372081016405773746266) (lf 6107144219) (lf 6107144219)) (node (lf 46734412161093) (lf 1062926485121548300) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 9002956954059747770404) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293511)) (node (node (lf 22542605918217) (lf 882795697723179044) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 7748380186566983991310) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445818463007429755056) (lf 945866977925742634) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3424633)) (node (node (lf 3288703017) (lf 17248993398) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 6125057707475405668378) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 16778215474) (lf 69827243499579) (lf 69827243499579)) (lf 8043555122140730982430))) (node (node (node (lf 9346855575561) (lf 9372026953419035902006) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094009373) (lf 7231763265011608305676) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 137449289236506) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9003074072938827055186) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020239958028) (lf 1044923633363648520) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118211393167559) (lf 8707754992490189996044) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 1062940778772709414) (lf 66528037642281) (lf 66528037642281)) (lf 3391829)) (node (node (lf 101716168319113) (lf 108856349179937) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139655) (lf 909805195020877838) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 1126027458379579434) (lf 68727597867061) (lf 68727597867061)) (lf 3383707)) (node (node (lf 7718002739) (lf 8559928836122088685576) (lf 7718002739) (lf 7718002739)) (node (lf 16443416773) (lf 8560036932408750424090) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792886373586534460) (lf 9076707919149887209540) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8043744273325080887326)))) (node (node (node (node (lf 109961364504713) (lf 9298239969427482083368) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819292327) (lf 7453232278088559411208) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1062934181702942746) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 9002920943954426413126) (lf 2105593) (lf 2105593))) (node (node (lf 14295474329) (lf 9371873840927309676616) (lf 14295474329) (lf 14295474329)) (node (lf 17114325179) (lf 7231862344203410636812) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 11006263332) (lf 14967070927) (lf 14967070927)) (lf 3359023)) (node (node (lf 1319069) (lf 141296773971982) (lf 1319069) (lf 1319069)) (node (lf 128106595147913) (lf 135249326424076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 134151559610406) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 26941055082509) (lf 1157559257807093828) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 8707754993589701623822) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 13288128562) (lf 140204444672215) (lf 140204444672215)) (lf 9371765728147973521432))) (node (node (node (lf 1206988891270283277) (lf 9298077842039919706156) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622839) (lf 1098953083654127624) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 8707755000186771390490) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 137452242026566) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 9372081008709192351820) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 909804095509184524) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 9076689887159191650340) (lf 1827025) (lf 1827025)) (lf 3506497)) (node (node (lf 30239724216359) (lf 1157533966220705818) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188972619) (lf 7231862345302922264590) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057627309) (lf 1062957271447273514) (lf 132507057627309) (lf 132507057627309)) (lf 3539313)) (node (node (lf 11142112670088899674126) (lf 14094180434) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 63228026200147) (lf 127552879132686) (lf 63228026200147) (lf 63228026200147)) (node (lf 9445854497302812229816) (lf 1126015363751493682) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043699236229295472668))) (node (node (node (lf 43432789811215) (lf 8855355988668131672116) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 111059801817096) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003407855771) (lf 9224317877447106904090) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 9224434997425697816650) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 9372081032898448162936) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466949) (lf 1125976880844259340) (lf 178126521466949) (lf 178126521466949)) (node (lf 2007273) (lf 9003074047650059616292) (lf 2007273) (lf 2007273)) (lf 3539273)) (node (node (lf 89464347826477860678582280) (lf 17248321572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306155323595) (lf 78068681359374) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679219) (lf 1098989367538040874) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 7583703081) (lf 5682227753418909384712) (lf 7583703081) (lf 7583703081)) (node (lf 12544200349672429731908) (lf 7305649328194964455450) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139654890217658) (lf 7453376426261984362564) (lf 139654890217658) (lf 139654890217658)) (lf 8043591150937750011934))) (node (node (node (lf 44531361898505) (lf 8043699252721969889338) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 8559928838321111941132) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 747687701452734500) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 9076897078030818508882) (lf 3211559) (lf 3211559))) (node (node (lf 12684861581) (lf 1157560353292206088) (lf 12684861581) (lf 12684861581)) (node (lf 14362984647) (lf 7748542315054057996300) (lf 14362984647) (lf 14362984647)) (node (lf 1621357445551554600) (lf 7453367402570055188518) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359063)) (node (node (lf 8560118005452542083208) (lf 141302814277682) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 52232104501263) (lf 9529868302) (lf 52232104501263) (lf 52232104501263)) (node (lf 13724936103172250681396) (lf 16778215466) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 7379409277394614468624)) (node (node (lf 64324987412517) (lf 6125012661583527231496) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996333166656897094) (lf 84665751126042) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9445872513899808129212) (lf 9002956971651933814852) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9371927861033094037534))))) (node (node (node (node (node (lf 40133852274697) (lf 7600842277067709333544) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685058213) (lf 7748326140072920563720) (lf 12685058213) (lf 12685058213)) (node (lf 14564384967) (lf 1044919782924959770) (lf 14564384967) (lf 14564384967)) (node (lf 14093889002893308837950) (lf 9076843027138708570180) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 114908697059465) (lf 9150566947541339553850) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341815) (lf 693631311784656908) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 891802890870800420) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 134155988795496) (lf 3424553) (lf 3424553))) (node (node (lf 52231030431771) (lf 1157532865769537548) (lf 52231030431771) (lf 52231030431771)) (node (lf 40136939708425) (lf 9224281840953506480140) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 8560181054193896308774) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 1342130966160048171) (lf 2105394) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 113813078204559) (lf 7453367389375915655182) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114389) (lf 945863679390810162) (lf 16712114389) (lf 16712114389)) (lf 8043618164838932889616))) (node (node (node (lf 1269901) (lf 7527091331768779194412) (lf 1269901) (lf 1269901)) (node (lf 3825655849) (lf 945830694041763848) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 7453367395972985421850) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163))) (node (node (lf 116560313417880) (lf 9372062992111659581512) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325167) (lf 8707601870102859120652) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 7748515306650433257508) (lf 14967038111) (lf 14967038111)) (lf 3424565)) (node (node (lf 1315079681447624741) (lf 1157552657113350158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7969930299079227113608) (lf 693632411296284686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 115454224252970) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)) (node (node (lf 130303739076749) (lf 13288874054) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 8707773007988211138574) (lf 14027448521) (lf 14027448521)) (node (lf 139654621749430) (lf 1044946171204288562) (lf 139654621749430) (lf 139654621749430)) (lf 9372080980121890029592))) (node (node (node (lf 13758505101) (lf 9372062976718496792620) (lf 13758505101) (lf 13758505101)) (node (lf 16711622809) (lf 8707745983091911983112) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 7748542322750639390746) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293455) (lf 8707809069770579001418) (lf 3293455) (lf 3293455))) (node (node (lf 1515673) (lf 9372081013107238862932) (lf 1515673) (lf 1515673)) (node (lf 1515681) (lf 1098955282677317644) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 111061680865316) (lf 2105565) (lf 2105565)) (lf 3227973)) (node (node (lf 100617059377319) (lf 10805788698) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 8707601871202370748430) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 909835981346619434) (lf 62129722695761) (lf 62129722695761)) (lf 3342709)) (node (node (lf 104465417232550) (lf 1157554862176436328) (lf 104465417232550) (lf 104465417232550)) (node (lf 7718232147) (lf 9003074035555431710734) (lf 7718232147) (lf 7718232147)) (node (lf 69827377979483) (lf 1126027458379579442) (lf 69827377979483) (lf 69827377979483)) (lf 9371927859933582409756))) (node (node (node (lf 10671497359) (lf 9372080995515052818484) (lf 10671497359) (lf 10671497359)) (node (lf 4094124085) (lf 8707809033486695284744) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 9224416956638909235226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 9224480033421971603530) (lf 3522845) (lf 3522845))) (node (node (lf 12550660251) (lf 141303619682337) (lf 12550660251) (lf 12550660251)) (node (lf 116561924391109) (lf 8707745985290935238668) (lf 116561924391109) (lf 116561924391109)) (node (lf 1941669) (lf 91262820892710) (lf 1941669) (lf 1941669)) (lf 3342667)) (node (node (lf 128104447402149) (lf 141300398063658) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 1044913185855193102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255332403) (lf 14093533226) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 11879653521) (lf 7748263089678137262088) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 90170288537626) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084845) (lf 9002902928456405270596) (lf 68727732084845) (lf 68727732084845)) (lf 9371783745845017919518)))) (node (node (node (node (lf 1188989886728896521) (lf 9371783751342576058408) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 31339772796967) (lf 9002704737087451774984) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650899) (lf 1107970178647670810) (lf 16577650899) (lf 16577650899)) (node (lf 2105473) (lf 137452107808836) (lf 2105473) (lf 2105473))) (node (node (lf 7674638256168252850316) (lf 9372026955618059157562) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 7748326142271943819276) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 11006197796) (lf 6376054863) (lf 6376054863)) (node (lf 3162411) (lf 9224471044914414518380) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104910) (lf 17248124940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 9002956940865608237068) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 111061815083046) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490145)) (node (node (lf 26941055131685) (lf 1044942872669356065) (lf 26941055131685) (lf 26941055131685)) (node (lf 999913480378695822) (lf 107761669537806) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982617780) (lf 1098986069003108402) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371864802941729341456))) (node (node (node (lf 1663131) (lf 7600896322462261133356) (lf 1663131) (lf 1663131)) (node (lf 8120639541) (lf 882780298319118344) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 107762474844186) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023))) (node (node (lf 14429708441) (lf 8855419052257054507084) (lf 14429708441) (lf 14429708441)) (node (lf 466993) (lf 7305658327697637818380) (lf 466993) (lf 466993)) (node (lf 778273) (lf 9224254832549881741348) (lf 778273) (lf 778273)) (lf 3473723)) (node (node (lf 1315079681447624741) (lf 17248141326) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443753096) (lf 7748326143371455447054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788193594314408012) (lf 134148203626538) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3285391)) (node (node (lf 1062952877965025420) (lf 1157552661139882058) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432081) (lf 9224281842053018107918) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 1107996566926999602) (lf 2039929) (lf 2039929)) (lf 9371657643955939688476))) (node (node (node (lf 95118293082253) (lf 7600959373956556062766) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576050203) (lf 7453376393276635529224) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 9076707896060143026202) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490065) (lf 9224317903835385970762) (lf 3490065) (lf 3490065))) (node (node (lf 32437673631771) (lf 9372026973210245202010) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 909804095509250060) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 8560235096289913225252) (lf 1777825) (lf 1777825)) (lf 3162439)) (node (node (lf 1384489) (lf 141298250367012) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 9224110705267177717774) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279994892218925104) (lf 13288128554) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277175)) (node (node (lf 104465350049934) (lf 1157559260491448428) (lf 104465350049934) (lf 104465350049934)) (node (lf 14363033811) (lf 9076897040647423164430) (lf 14363033811) (lf 14363033811)) (node (lf 68727732002875) (lf 1126029657402867762) (lf 68727732002875) (lf 68727732002875)) (lf 8043537107742221467678))) (node (node (node (lf 13892837519) (lf 9371864823832450269238) (lf 13892837519) (lf 13892837519)) (node (lf 4094074925) (lf 134149546344456) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 9224434971037418749978) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 9076843034835289964626) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025421) (lf 1157532865501102088) (lf 33537051025421) (lf 33537051025421)) (node (lf 179225630408775) (lf 7453376395475658784780) (lf 179225630408775) (lf 179225630408775)) (node (lf 1099008067021340836) (lf 882796790993535014) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3277139)) (node (node (lf 128105521160359) (lf 2105386) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 1125977980355821582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 1062977062656868394) (lf 68727329415253) (lf 68727329415253)) (lf 3506557)) (node (node (lf 7717953587) (lf 7231763262812585050120) (lf 7717953587) (lf 7717953587)) (node (lf 16443416787) (lf 7231871359099246788634) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672658419772) (lf 8560199085085080240196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 9371864810638310735902)))) (node (node (node (node (lf 110512261177481) (lf 9371864816135868874792) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258023) (lf 90169080578056) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 909811792090644506) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 7748542346939895201862) (lf 1056881) (lf 1056881))) (node (node (lf 679963) (lf 8855355999663247949896) (lf 679963) (lf 679963)) (node (lf 8523341855) (lf 9224065668171392303116) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 945846087204618276) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 137455463252086) (lf 3326251) (lf 3326251))) (node (node (lf 270361) (lf 1157509776159227918) (lf 270361) (lf 270361)) (node (lf 128106595147973) (lf 9076861010750892507148) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255266891) (lf 9224317884044176670758) (lf 8255266891) (lf 8255266891)) (lf 3195235)) (node (node (lf 59926403964965) (lf 13153894433) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 7453376396575170412558) (lf 7583965263) (lf 7583965263)) (node (lf 13798732086666477846614) (lf 945864778902454322) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 8043483061248158040088))) (node (node (node (lf 42333143965709) (lf 7822338316140471222316) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 1044909887320375304) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 7453376403172240179226) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 9076861042636729712710) (lf 3211529) (lf 3211529))) (node (node (lf 14362591384) (lf 9372026965513663807564) (lf 14362591384) (lf 14362591384)) (node (lf 1564849) (lf 76969169731596) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 8707755005684329529380) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 12148121765) (lf 141297579278362) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 9002704740385986658318) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 909834881834975274) (lf 16980517101) (lf 16980517101)) (lf 3457393)) (node (node (lf 26941189349415) (lf 1062964968028782625) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9002956941965119864846) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 14093533234) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043618171436002656284))) (node (node (node (lf 918828892453732493) (lf 9371765743541136310324) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67623924949019) (lf 7748542312855034740744) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356811) (lf 115459056353306) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473689) (lf 129755928952906) (lf 3473689) (lf 3473689))) (node (node (lf 50031738724379) (lf 9298276037806919712880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857270853) (lf 9395650572) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 942187) (lf 127554355527716) (lf 942187) (lf 942187)) (lf 3342663)) (node (node (lf 57727112241189) (lf 1157532867380150308) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 91268994875406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 1044946171204288554) (lf 7986913395) (lf 7986913395)) (lf 3449251)) (node (node (lf 3288702993) (lf 17249026170) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 738675004102967322) (lf 64327135158341) (lf 64327135158341)) (node (lf 114248139091603013227069530) (lf 1108019656671526962) (lf 114248139091603013227069530) (lf 114248139091603013227069530)) (lf 7379481342685233922078))) (node (node (node (lf 26939175854093) (lf 9372062982216054931510) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107757) (lf 7305550241306580729868) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 9076897047244492931098) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 9224435001823744327762) (lf 3309861) (lf 3309861))) (node (node (lf 10537361549) (lf 1157552656710696968) (lf 10537361549) (lf 10537361549)) (node (lf 117661570236615) (lf 108861046964236) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129453998121) (lf 11140481062) (lf 62129453998121) (lf 62129453998121)) (lf 3424597)) (node (node (lf 128105521160329) (lf 108860308766770) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232104534087) (lf 945833992576712718) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528305913909) (lf 15838576682) (lf 66528305913909) (lf 66528305913909)) (lf 3408255)) (node (node (lf 11289920815357227335731) (lf 8707502788712033533960) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 9003002018649834406084) (lf 8707610884998695272474) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245805) (lf 9224281871739832057924) (lf 139105067245805) (lf 139105067245805)) (lf 8855419026968287068190)))) (node (node (node (node (lf 109962438246537) (lf 9372026945722454507560) (lf 109962438246537) (lf 109962438246537)) (node (lf 16577454263) (lf 7748380183268449107976) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 10335174682) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 9076707920249398837318) (lf 2105585) (lf 2105585))) (node (node (lf 14295670937) (lf 9371900862525073948744) (lf 14295670937) (lf 14295670937)) (node (lf 12819292335) (lf 7305649320498383061004) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 1098968476816916516) (lf 17114587355) (lf 17114587355)) (lf 3457327)) (node (node (lf 1319065) (lf 882794047180668942) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 9076897039547911536652) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 137450094542886) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)) (node (node (lf 59926672416781) (lf 945864778902454305) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448785) (lf 108861181181966) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1098987168514752562) (lf 140204444672183) (lf 140204444672183)) (lf 8043618169236979400728))) (node (node (node (lf 1207006484530069517) (lf 9371864818334892130348) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622761) (lf 1107960283043086344) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 108861986488346) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244301) (lf 9076897071433748742214) (lf 3244301) (lf 3244301))) (node (node (lf 1261056277933719577) (lf 9372026966613175435342) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1548465) (lf 945832893065019404) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9224263839749136498724) (lf 2105567) (lf 2105567)) (lf 3522881)) (node (node (lf 1324087980348211239) (lf 945840589646340122) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13893214411) (lf 7305649321597894688782) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 13153894442) (lf 16980484301) (lf 16980484301)) (lf 3178869)) (node (node (lf 11142112670088899641358) (lf 17248698450) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107603027) (lf 9003056021156922195982) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302006923448) (lf 1062977062656868402) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9371864809538799108124))) (node (node (node (lf 43433863553039) (lf 9150503893848021368884) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 9002920909869565952008) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407790235) (lf 8707908122574102265882) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 134153975529546) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 88520082333708) (lf 6107389979) (lf 6107389979)) (node (lf 117111747322053) (lf 7305793435686459179020) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908933) (lf 9224434976534976888868) (lf 1908933) (lf 1908933)) (lf 3162443)) (node (node (lf 89464347826477860678565896) (lf 1157559255659610148) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713566560397) (lf 882783596853936142) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255365235) (lf 1107996566926999594) (lf 8255365235) (lf 8255365235)) (lf 3219847)) (node (node (lf 7583703057) (lf 630578717441228808) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 7453223280784909303834) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144052860663316666) (lf 7748524331441874059332) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043600158137004769310))) (node (node (node (lf 82209907429036952849072140) (lf 9371864826031473524794) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 8707502790911056789516) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 7305658340891777351716) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 9224471030620763357266) (lf 3227943) (lf 3227943))) (node (node (lf 14832345229) (lf 1157503178955145228) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 8560199054298754662412) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 7748515307749944885286) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424599)) (node (node (lf 8560118009301034123400) (lf 129749620244513) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322848423588720590862) (lf 1098956382189010958) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13724918087124272185396) (lf 1126034055449444394) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 8043492064049366286352)) (node (node (lf 11363464596172608782372) (lf 693629112761401352) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12618104422856315822162) (lf 882790193923702810) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445872510601273245884) (lf 9076743947946906239044) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 40134926016521) (lf 9371765736944066543656) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154597) (lf 8559982879317617229832) (lf 16443154597) (lf 16443154597)) (node (lf 14967038163) (lf 1062934181702877210) (lf 14967038163) (lf 14967038163)) (node (lf 140204578889951) (lf 129755526299716) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 114908697043081) (lf 9298140900131284402234) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341807) (lf 7231817308207136849932) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 945846087204552740) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 9224480049914646020200) (lf 3457321) (lf 3457321))) (node (node (lf 10551960966121102983182) (lf 1157540562351046668) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57729796874311) (lf 8560235083095773691916) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 8707755006783841157158) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 1342130966965354539) (lf 141304022384690) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8191291231262545068174) (lf 7748515294555805351950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 1044942872669356082) (lf 136905641074869) (lf 136905641074869)) (lf 7600959357463881646096))) (node (node (node (lf 1663117) (lf 9371765739143089799212) (lf 1663117) (lf 1663117)) (node (lf 3825655833) (lf 1044909887320309768) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 7748515301152875118618) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 9002956972751445442630) (lf 3350935) (lf 3350935))) (node (node (lf 14228553880) (lf 9372081006510169096264) (lf 14228553880) (lf 14228553880)) (node (lf 17114325151) (lf 90169349013516) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 8707745998485074772004) (lf 14966972575) (lf 14966972575)) (lf 3473717)) (node (node (lf 160531650773029) (lf 1062927584633036814) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560226109437932765320) (lf 7231817309306648477710) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 127550328553514) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 846773498580074636) (lf 17248600134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 111060204470286) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 1062960569982206002) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6346391615862070296604))) (node (node (node (lf 11611119757) (lf 9372080991117006307372) (lf 11611119757) (lf 11611119757)) (node (lf 1531963) (lf 107761266884616) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 8560199061995336056858) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408145) (lf 115462277578826) (lf 3408145) (lf 3408145))) (node (node (lf 1777817) (lf 9372026971011221946454) (lf 1777817) (lf 1777817)) (node (lf 2105529) (lf 1125976880844193804) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 9002920925262728740900) (lf 1810593) (lf 1810593)) (lf 3260741)) (node (node (lf 11678318759) (lf 17248239642) (lf 11678318759) (lf 11678318759)) (node (lf 59928820162635) (lf 90169483231246) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722695729) (lf 945864778902454314) (lf 62129722695729) (lf 62129722695729)) (lf 3162487)) (node (node (lf 96768768655502) (lf 17248878696) (lf 96768768655502) (lf 96768768655502)) (node (lf 7718264915) (lf 9076861011850404134926) (lf 7718264915) (lf 7718264915)) (node (lf 69827377979451) (lf 15838576690) (lf 69827377979451) (lf 69827377979451)) (lf 9372026939125384740892))) (node (node (node (lf 11745239183) (lf 8043618185729653817398) (lf 11745239183) (lf 11745239183)) (node (lf 4094124077) (lf 115457848393736) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 129752707727386) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 8707908153360427843666) (lf 3408159) (lf 3408159))) (node (node (lf 14698143899) (lf 1157502079175065608) (lf 14698143899) (lf 14698143899)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (node (lf 2007237) (lf 882796790993469478) (lf 2007237) (lf 2007237)) (lf 3457357)) (node (node (lf 97318121824393) (lf 129751030005802) (lf 97318121824393) (lf 97318121824393)) (node (lf 8117504253868195217548) (lf 1062927584633110542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7718199347) (lf 1098993765584617514) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 32439284441139) (lf 8707493781512778776584) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 9002749782979330211866) (lf 14832804051) (lf 14832804051)) (node (lf 68727732084829) (lf 9076689904751377694788) (lf 68727732084829) (lf 68727732084829)) (lf 7600959365160463040542)))) (node (node (node (node (lf 1188989886728962057) (lf 9371846801737359360040) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65424767508531) (lf 9224065665972369047560) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038151) (lf 1125984577425588250) (lf 14967038151) (lf 14967038151)) (node (lf 1056895) (lf 9076897070334237114436) (lf 1056895) (lf 1056895))) (node (node (lf 7674638256168252850312) (lf 9298276008120105762874) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 8707556834106585333772) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 1125990074983727140) (lf 8523604055) (lf 8523604055)) (node (lf 3195179) (lf 9224480052113669275756) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1098955282677243916) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485877768) (lf 8707908114877520871436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255283307) (lf 9076707902657212792870) (lf 8255283307) (lf 8255283307)) (lf 3514795)) (node (node (lf 59926672416811) (lf 1044942876494856260) (lf 59926672416811) (lf 59926672416811)) (node (lf 999912930287337614) (lf 9002893891570336563214) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 1107993268392067122) (lf 2023543) (lf 2023543)) (lf 9372026932528314974224))) (node (node (node (lf 111061010333836) (lf 8043618180232095678508) (lf 111061010333836) (lf 111061010333836)) (node (lf 3825541145) (lf 891787497708077064) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 9002893898167406329882) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 14429905049) (lf 9371927886321861476428) (lf 14429905049) (lf 14429905049)) (node (lf 96718788214909369626001440) (lf 7453232280287582666764) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 7453376408669798318116) (lf 761945) (lf 761945)) (lf 3506491)) (node (node (lf 99517413531813) (lf 1157559254183215118) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 8559982882616152113166) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 135247849472042) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375473)) (node (node (lf 1062952877763625100) (lf 17248632906) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 8560235084195285319694) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393833) (lf 1126010965704917042) (lf 66528440393833) (lf 66528440393833)) (lf 8043537106642709839900))) (node (node (node (lf 112710479126669) (lf 7822347324439237607470) (lf 112710479126669) (lf 112710479126669)) (node (lf 67624193450011) (lf 7748524298456525225992) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066955) (lf 9224281848650087874586) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375385) (lf 8707908148962381332554) (lf 3375385) (lf 3375385))) (node (node (lf 50029859676187) (lf 9298276025712291807322) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 945832893065084940) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 8707809048879858073636) (lf 2105553) (lf 2105553)) (lf 3211591)) (node (node (lf 26940786663461) (lf 90163309215777) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625469003) (lf 747675606824828942) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011597390000) (lf 1098987168514752554) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309943)) (node (node (lf 3288719377) (lf 16375513121) (lf 3288719377) (lf 3288719377)) (node (lf 14631469267) (lf 9224470993237368012814) (lf 14631469267) (lf 14631469267)) (node (lf 68727731871803) (lf 16375513138) (lf 68727731871803) (lf 68727731871803)) (lf 6862963501421172195358))) (node (node (node (lf 927837191354318991) (lf 9371900852629469298742) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 9224470989938833129480) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 134150754304026) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 9224416987425234813010) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020239958042) (lf 891801246032773128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 179226167279687) (lf 7748524300655548481548) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908841) (lf 891803990382493734) (lf 1908841) (lf 1908841)) (lf 3293523)) (node (node (lf 128104447402121) (lf 141303619682346) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 882783596854001678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 64329148440629) (lf 1099005860212703274) (lf 64329148440629) (lf 64329148440629)) (lf 3539325)) (node (node (lf 3959873587) (lf 7305550239107557474312) (lf 3959873587) (lf 3959873587)) (node (lf 14564368581) (lf 7305658335394219212826) (lf 14564368581) (lf 14564368581)) (node (lf 114852675792889672658288700) (lf 8707773037675025088580) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043708244528061857822)))) (node (node (node (node (lf 110512261243017) (lf 9298140890235679752232) (lf 110512261243017) (lf 110512261243017)) (node (lf 65425170161703) (lf 747672308289945608) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 945840589646479386) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 8560199086184591867974) (lf 2105599) (lf 2105599))) (node (node (lf 679987) (lf 9298077857433082495048) (lf 679987) (lf 679987)) (node (lf 12819325111) (lf 738667307521572876) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 1044925280483164196) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 9224480056511715786868) (lf 3391789) (lf 3391789))) (node (node (lf 270353) (lf 738678859104550926) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 9224434963340837355532) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255266859) (lf 129753513033766) (lf 8255266859) (lf 8255266859)) (lf 3228003)) (node (node (lf 59927477723179) (lf 13154394180) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465169) (lf 7748524301755060109326) (lf 5436465169) (lf 5436465169)) (node (lf 13798705064518622036022) (lf 1044943972181000242) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 8043492068447412797464))) (node (node (node (lf 42334217707533) (lf 8043699245025388494892) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1062924286098292744) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 7748524308352129875994) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 9224434995226674561094) (lf 3293449) (lf 3293449))) (node (node (lf 14362787992) (lf 9298276018015710412876) (lf 14362787992) (lf 14362787992)) (node (lf 1564833) (lf 882782497342308364) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 98967590600869) (lf 141297579343898) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486246156383649867) (lf 738668407033200654) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104396091597) (lf 945863679390810154) (lf 139104396091597) (lf 139104396091597)) (lf 3482023)) (node (node (lf 34637770743847) (lf 1062964969438281810) (lf 34637770743847) (lf 34637770743847)) (node (lf 50033618231379) (lf 9224317870850037137422) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 1098993765584617522) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9297996768450533867548))) (node (node (node (lf 1171471) (lf 8043618184630142189620) (lf 1171471) (lf 1171471)) (node (lf 67623924883483) (lf 8560199052099731406856) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855819) (lf 9002956948562189631514) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 9003074068540780544074) (lf 3490073) (lf 3490073))) (node (node (lf 3959676955) (lf 9372063014101892137072) (lf 3959676955) (lf 3959676955)) (node (lf 178125984563269) (lf 1098955282677383180) (lf 178125984563269) (lf 178125984563269)) (node (lf 23757471850) (lf 9224416962136467374116) (lf 23757471850) (lf 23757471850)) (lf 3457353)) (node (node (lf 57727112241161) (lf 1157552658589745188) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 9002758783581515202574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255348851) (lf 1062960569982205994) (lf 8255348851) (lf 8255348851)) (lf 3473785)) (node (node (lf 7583703085) (lf 1157562559563251828) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 738675004639838234) (lf 64327403610181) (lf 64327403610181)) (node (lf 114248065300118170422165562) (lf 1126034055449444402) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 8043564129339985739806))) (node (node (node (lf 44531361898509) (lf 9372080996614564446262) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107741) (lf 7453124193896525578252) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 9224470999834437779482) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 134154512400466) (lf 3326245) (lf 3326245))) (node (node (lf 12684861595) (lf 10805641224) (lf 12684861595) (lf 12684861595)) (node (lf 13826064583) (lf 9002902897670079692812) (lf 13826064583) (lf 13826064583)) (node (lf 66527500509225) (lf 1107976775717503014) (lf 66527500509225) (lf 66527500509225)) (lf 3473749)) (node (node (lf 8560118009301034123428) (lf 127550328553505) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 1044913185855258638) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 1099008059235991594) (lf 68727329169461) (lf 68727329169461)) (lf 3506559)) (node (node (lf 1482805) (lf 9224011622776840503304) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 91269800181786) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 8707809066472044118084) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 9150566932148176764958)))) (node (node (node (node (lf 109962438312073) (lf 9298275998224501112872) (lf 109962438312073) (lf 109962438312073)) (node (lf 16577388711) (lf 74770146476040) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 1098962979258777626) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 9224281872839343685702) (lf 3187075) (lf 3187075))) (node (node (lf 14295670941) (lf 9298239987019668127816) (lf 14295670941) (lf 14295670941)) (node (lf 12819292319) (lf 7453223273088327909388) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1107975676205875236) (lf 14967070879) (lf 14967070879)) (lf 3309875)) (node (node (lf 1319057) (lf 1157532865903755278) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 9224470992137856385036) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 107756703334442) (lf 68726792478797) (lf 68726792478797)) (lf 3178857)) (node (node (lf 59926403915789) (lf 945864782056669254) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 9002902898769591320590) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 1107994367903711282) (lf 136905775308983) (lf 136905775308983)) (lf 9371864807339775852568))) (node (node (node (lf 1207006484530167821) (lf 9150666019036560490540) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622837) (lf 1125974681821003784) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 9002902905366661087258) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293453) (lf 9224471024023693590598) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028833030774792) (lf 9372062995410194464846) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 1044912086343565324) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 7748542328248197529636) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 161631296618535) (lf 945840592800858138) (lf 161631296618535) (lf 161631296618535)) (node (lf 14698520779) (lf 7453223274187839537166) (lf 14698520779) (lf 14698520779)) (node (lf 139104127393965) (lf 1098986069003108394) (lf 139104127393965) (lf 139104127393965)) (lf 3195253)) (node (node (lf 97318524477583) (lf 1098993765584617505) (lf 97318524477583) (lf 97318524477583)) (node (lf 7718215763) (lf 9076842997451894620174) (lf 7718215763) (lf 7718215763)) (node (lf 9445854496202495295672) (lf 15570108466) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8855419025868775440412))) (node (node (node (lf 43433863667727) (lf 9371864822732938641460) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126004373065261210) (lf 9076707886164538376200) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 127553684439066) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 137452510462026) (lf 3440925) (lf 3440925))) (node (node (lf 10671595675) (lf 141296773898254) (lf 10671595675) (lf 10671595675)) (node (lf 13758963909) (lf 7453367388276404027404) (lf 13758963909) (lf 13758963909)) (node (lf 1908901) (lf 135250937036836) (lf 1908901) (lf 1908901)) (lf 3195211)) (node (node (lf 97318121824421) (lf 17248337958) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960629963) (lf 891790796242894862) (lf 130306960629963) (lf 130306960629963)) (node (lf 7986896979) (lf 1126010965704917034) (lf 7986896979) (lf 7986896979)) (lf 3244411)) (node (node (lf 11879702701) (lf 630578717978099720) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262711230532) (lf 7748371185964799000602) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 138555311210682) (lf 8560181070686570725444) (lf 138555311210682) (lf 138555311210682)) (lf 9371765731446508404766))) (node (node (node (lf 82209907429036952849072136) (lf 8043708259921224646714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 9002650696090946486284) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 91270471270436) (lf 16980353243) (lf 16980353243)) (node (lf 3260711) (lf 9224480037820018114642) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615939724) (lf 88520081621004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453701) (lf 8707773006888699510796) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145129) (lf 107763280150566) (lf 16175145129) (lf 16175145129)) (lf 3359067)) (node (node (lf 8560118009301034107016) (lf 129751030005810) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300615) (lf 1107963581577969678) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936101522781667380) (lf 1126035154961088554) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 6862963493724590800912)) (node (node (lf 11363716799950966136882) (lf 7231817306008113594376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 891797393312661530) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 9224317900536851087428) (lf 2089087) (lf 2089087)) (lf 9372062969021915398174))))))
set_option maxRecDepth 524288 in
private def p26045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15040d2861b0c2e22e445a82cb058e13640bf881509e613844e447578c5a1cd23a9c6190c3a150401886170c3622e445d85711156027c04e87bd0f3e044c23c827701e61094119865d0c5219440608753102a000c021878c8ea71864163861d0a820694165873389b205fa33bc5c10c2e186445d84c5097a0b0415c825f08ca21f42e788ae82070b2c16081a880a703ac0c5852700660154485404d8c2e18744398f5110d60e7c30d887509e2186443b804d104e149c30681d70a9a1ccc315865302061e6c1198115084202f2026c6170c3621d4424861910ee0b2c160804d0ae6215409a81a8809b185c30d887502061e6c11980530c3a21cc7a8886b09e210841cf88490c3221dc30684cf098a27342db85250eae21b431686d70cee0c4402682d106dd19de30b81030f363d444358001000a3cf43c141038fbe185c30e88730c3621d47a8886b09e21084424861910ee183416582c10ea619dc04e809b10aa1ecc138822d0b6e040c3a881b10c52048414b46778fbe185c30d88750c3219dc43b475380a61f7c30b861d10e6186c43a88490c3221dc4138527139a19de2b9809d10a9014e26d8052809b00c430b861d10e6186c43a8f5110d613c4210839f0c1a08cc2db87530c56040c08a86490f6601343c181dd0101040e01886170c3a21cc30d88751ea221ac27884210c3221dc3068f43020614943c1805110d9014e2b487df07a6185c30e88730c3621d47a8886b09e21084424861910ee133c26289c50a4e1494413886d10de0dbc018805100a61e0c3d98103046208b44038855025e19da437c3f30fbf185c30e88730c3621d47a8886b09e2186443b886f0ae21f7c26e84e713911f7e30b886f098a133c42486170c3221dc30e88731ea221ac7a987df10d93d5601383649ea7149416989929ea3185c30e88730c3221dc7a8886d0a4a21244e54f519092133c26282df0fbf0d94013836e8207186430b887704ee11e430e88730746077408b861b10ea183416685b70ea21d4c314862b0cba192438480f100fa12d4064810300ae3cac3ef4f4f805a03fa7a6c0810c9218ac32980be9e970bbc7a4c2d912d33aec36648498c2e186c43a861910ee0b1c160884909ca1364270896913913d1e32880bc9e8b07741d1854c9e8709dc23c85b70be61d447a0c7670ec93cfe75281869e7b133c16682cb00a2024279dc2db1e731b2c79bcee902553cd634a81409e6719d477ac7030d9119de4ab8991024a19dc77a82da9ddb15cc4e8484989c2185c30e88730c3621d4278886b09e6201c277861910ee133c26584c5059a0b1c16084e309ca0cb41048001002a005c42a87830f3615cc116811703ba0e8c21280c10ca6028431588490c9203fc0188080937311e407946c189ae1b044b7c75b0e2525a62b9820910a925664b4890b03262562424c2cb0572212401489618392052a424c9610c2e0b2c15c802912de24bc0e181b9109126064dc809713013b3e1a68ece8c671d6c31946838d063bb41774f3188160bea797c48101c603fa072c29901ca0432792cf250d6d3cb679180f29e570ae425e810c92ab255425a4705896a180411187049d47046c2408ea2852f1a8c1004279823609e414b82ce83bf077c0d64ea38936134a2a9c61d0aa5213635a82ae8fcf135c75181848fab1f9c02e805b0fa91f9e3f3805910993ca6097817e8c5f198c12c862f0d5d3c9e31887109e4b18ac3a94f23896a19743b387069e3f11a478f4f218ece1a5a78fc4871e3d07f614281fc9e3f104c1db84b507b62556383870d8ece1bca23ac62f0e1a12d21abc27508ea14ac0d183570d321ba638786e884471dcc3b841fd84ca088c0f382af03fa1a8c3b386b492a725544a982ce9e3b095468f4f1b883a0f7a78cc50b0b7d3c5e07982010cbe1d54352427d825e09f41044f1589ca13ac1b24f1385ba0cb2152c2a503913c4614b825a9e1f0cdc765cecb030d37761bb8ddc9dbf135c76f813e9e1b09dc78646a98ee61aa2302c60f0c093c363088479055e03cc35a8f0b8ece1972784c6150a960abc39a87370d7114be30886150a5d3c1e1f583ce9e0b1d9c3984f038e961d7a37fc4b50dfe1dcc3824f018d1a1c963ad87249dff3b2c19c4efd8aae135a369c7030da53abe38b86238c463aba77dc1b903113be627b82ee8d2b3b6c33c46278c4e1a5277bc69505ae3bd631386ca9de7146419d8ecb03113bc676182ec9ddf189c3414eed8c4e1b52321c75d0c853bae1bb85111dab3b5426b46e18e961b82774c6270ced3b9e0ca8ee582563b8e76d868c8ddf1c0c37746ed89ae1c6439686ec827b04f4770c4d71dbf19ec3ae87149dbb0d4476b4edb8eb619b276cc9470126261231dc75b0c753b5e2888ec79d8e0ce2750cea10dc13b5638d8ed38dc60cea768c6dd0dc2187c311866d0d821c5c09482db0ade135a767c3391d9b3af416b4ecb8d261b8e38186e29d930d2c19c4ec78dc6135c312871a9d8b0bc4761c6cf0dbd3b061a58ebf86720b6c75ec6dd1d771d6c3604eb98c36185c20485a29d6f274c10a89849d6b053409f46218d1e188433d813e9d670d2c16d4eb18e2a1b3e3ae86ce9d5f1a440c34ead89ae3a8c0c44eab8e961a42754c6231d4f1c5c26b4ea589ae3a8e3488ea18e961c5a74fc68f1d3b1d7433d4e9b873e076c27a854a9d330b2c163814502ed) (q (ReplayFast.packedGroup 6 0x3cac45e878f0f8e1ff402d80cf122918963ac861f8e1e195a13ac9a70606271a025c27701e50046271804b0ae2004427084cb099e0c9430e861705960b1c47c899b13520c1445084e504ea1ccc40742758c3a186c0a684f30a1a2722008c04b0ae2138c30f8345099e132c26c832309c227244cd89a90c960c0c00884e512b9004630b861d1142053423883d30c1a0b5c36486250cea04a409381f704ea029c1d180110f15192e30e86170c9613c442a464b8c3a185c42488a081330b2c1638f288097138c025861f01320f4c26784c506ce125626282cd05823d3c05141d78ca61d5438440998c3e01241e980a28097026430d861709c6187c23884cf098a0b343d187c904ee012c3ff80c30e020d9c01280231e55012e30d8617099e131416682cb092a00040258367005a1ef419e802b122a22fc046805b0f21012e30b861b0c3a235c018804b008a03cc42287910cc2075c1d180810c5b18b432544958c2e186c30e88d70c1a133c26584c5097a0c94452841b073e1c041b3803100463cb41c38495117d1c0630d86170996133c19288a5005a1ef449c893b060a23a2318c6310e011ef6064861b0c2e0b3419f802b11a23cac06787fe8f47133c26282cd058201247a783668133186c30b8113022a1f243d1883d013223942bb88628c3f138c42f86190c3a150410380530c2e133c26584bd05960b0427284d90646187c2b889a913360b4c0d38027004626c4497838706ee226a30fc4cf09960c8c0c5861b0c2e0b2c16382c105721ef4452899b1322254c27a856d0aee0494336861f0e26135c16582c1034e259401385191315217e103861d0c36185c46b857113a120ce06187a48f7b186c30b84cf09960b4416983231149081e029861d0c36186430b860d099e132c2b484e710be163410384e109b61ef44c989c5115e268c1918303113a2284453846f073609d4081883284eb075c13a85f30eca18a43988548915f1ef442f88af116b102c1e647bd89c2217c30c861b0f791e0e060878301e522be27089808e931d743a448ab84161662036c2cd05f602d403680df1e551ef62c682070f7a014a42fc4e100a6217c1f689809133133c16682cb05ee006c0208069011921f630d86170822168a43ac0c3016d1ef608187538c3a186430b87530f7a2362439cf3305b1217e30c861709d2217c292852910df040c423485f8c3a186430b88d902061d4a42ac4f710392126279880e907b186c30c809b0132163240ac61b0c32185c46d859311911ef629488468ea7187430b87528f37187430d850d0c2e235c3d0881d114213dc00488f48ea7149429588408347087c2d340538c2e186445d80530ea6187445a81a30a4e040c41e41a380a61d4c30d86171172186445d82c70582068c10488551399068e26d81a28f1b191c16b467785b6191e79981288bdb014c3a986170c3222ec30e88b505960b040d8883d0a4e25620d1c0530ea6040c02987530c2e186c45c86191176187445a82cb058e20f429389c509e213cc44c881502fe000400a89590c3a185c45a878d07461d4c30c88bb107a149c471827503ae1834018879b0102009c01286470cee18a43b285ec80a71d4c30b861b1172186445d861d116a014c40a84f3034620f429384df13891e7e75884d68d2f008c0e4429789ae091c75741a3826a186c30b88b90c3a22d4029881509e6186445d885f0ae613a426f89c880a7014c01881210c2e186c45c86191176187445a860d0f3e2264210839f09e2068c41e812f10be15cc138822d0b6e1d4431482968347075c29382750346153478286968f3f014c01881210c2e186445d861d116a1ef400080150f1a045c0ee83a30102191c31486970f3e217c097883d0a4e09d40d1479f8c2e1ef400b879f002a1e3430d88b90c3222ec2b988488f7b014c30b861b1172186445d87bd0ae615c442f88ab025e027c26782cd059621bc02a47bd80a6185c26782cd05961ef43c6886f8046023a3f6c1131e2d1ef63a986170c3222ec30e88b50f7a04bc41e8527040e27323dec61d0c2e22d41d181dd022e014c01881210c3622e430c88bb0c1a217c138822d10921e7c10086a30d4a18a431586470d6a197c03e82af0fda26e43de47ed80ae186c30c8617059a03d404d8f2b0b1a1fb408089489093186c30b88b9084a08b430c88bb04e2045c09082010d4618a47a340538c36185c45c861d116a212427988150262014a436c4250181014e02986170c3a22d43a98619117620f429384e91399014e30b861b1172187445a884909e22264279881510d61e343a98619117615cc2b8885f115604bc41e8053013e1ef2435c4cf059a0b2c00a80909093137c42448558ae6217a424c2c10ea60b2c30b861d116a186445d89c50a4e06b441e482789ae3a8419b475390921d4c30c861d0a8204d441348498c32185c30d88b91176217c2708eec904f186430e88078a820b2c16081a68fbf0b5c3d9cf33024d1d4e27080310c3218742a0875300021e6c26c86170c3622e445d88b5059a272447284f109e6226440a8015002e1e343cf80250046011c0ee82331e56252449787bd1e1a04043f6479b8c36185c45c8619117615cc2b8885f1156027c04e87bd0f3e044c23c827701e6109411980c10f0719743b386508ea7186c30b88b90c3222ec3c185730ea6217a3c1c6190c3a) (ReplayFast.packedGroup 6 0x246a1efc38d03960b8e30c861711821e2c42942ad8e720aae387864c845b07741d1807c840f045405f42018066211a0d6c9ad08c2250422088d2821708c41198821002e1e92025c4cf098a081c27384e11eaa012a083c05b1001036e20580b4813f04541198425017a18942db40998e1e198a025c4cf098a012a029c0530f8a1ee406d87ac80a7014c3f280cf1111012e273804a80ef01dc04c825504ae258a04cc97104a2261a048c6190c2e177203cc6190c2e131425e85db08c901de49a894b04a624da03ac0110c36185c44884f31019014e06a80cd0ff500e612b81868023187430b84cf098a0b3416582c10f4600e43e380ff00a601d441e8207002200a4364808d062e006a008c2c10f46131416686170c3a00e43e38075040e03fc30c88d9099e01ec01686c906d60fcc00888c280eb0b043d184c5059a185c30e80390f8e01d407f861911b20384797888d119a173c2ee89d680a701d43d1807700a6244203bc0770f46186430d80790b1a0fcc36440798c2e187401c87c70f46131441e8077099e027c24a84e106d5014e30b861d099e0b2c16687a301221e3c03a805280ef1e8c16686170c3a081c03a8911099e0b2c048878f00a7014c47c40758c2e187401c87c70c32236430d88d70ae215cc399405380e624bc26287a305820b3430b861d00721f1c01480fe809713841b740398c32185c30e88d908f201d4314860d0c36235c3b2804b0a3609dc2f98571118600e43d182e30d91012e03a86290cba01dc02986170c3a1e8c16082cb009606c44208199033e2532029c6170c3a1e8c16082cb009606c44ac88408073012c3d1861d0c2e0b2c160805300f206c442087530072242a03cc04b0c3218743d188068097139403c80750c521bcc30c86170c3a236423c87a30c36235c26784c500960dbc16882dd118615c478d404b8c2e187430c88d900ea18a4029865d08f2044c3d182cb0582012c01c81ad108101e603a86290eca1bcc30c86170c3a236413b84790f46186c46b860d099e1314450842100f2230c2b885f30a3613ac1b7805305a60f7a03dc51b099e131416582c1005a06b41b5875300a501e603c812100ea18a4351865d0c32185c30e88d904ee11e408987a30c36235c26782cd05960b0415c804b01de032404c886100f61e3c046806504b621143fe407b8c3a185c038803300f6210204cc573045a080203dc12f013a008203cc0750c52197430c86170c3a236423c81130f46186c46b84cf059a0b2c048878f00f2230c03d857310c2012c0198841025e026404e879a81331e8c30b861d099e0b2c16680910f1e186446c8479022601d4314865d009600d42f680791186132c26f8f1280f7187430b80750c5201e446187650cba186446c827708f218342f785f30a36170430b861d099e0b2c16687a301221e3c30c88d904ee11e408984c5097a012c0778035019217b41b783f307d6118c4e18443119901e630b861d099e0b2c16687a301221e3c3b286f30cba186446c827708f2044c30d88d70c1a13142b8841d0be6146c02583df006a0b441b785ec80ef185c30e861911b209dc23c811301e501d630b861d0226186c46b865100ea1e842128233017901d63d186170c3a133c16682cb00ea1e3c061809080eb185c30d861d11ae026446384170e0e199c30c88d908f2044c3d1860d00ea0aa4114804d0156030c3fe8491096a042c03d807711cd01d63a886170c3a01d4430861b11ae0264463841700f21c1c35a86670c32236413b847902261e8c30682c105720abc38080c30b6a164c02680ab0ffa124414484b5111a096c064862b020e01ec47340798c3a185c15681d903aa207442086170c36187446b860d0e02030c03c85b68133185c30e807510c21d4435a861911b209dc08987a30c36235c30684cf059a0b2c05680af0ffa0134114828f055e1c04061809d0122230c3c7841d03b207542db881d108201e6277809880eb1ad433386510c32185c30e88d904ee044c3d1861b11ae183426782cd059608b442487a1087a12ac20b88c7015a02bc3fe804d051e0abc0858057011a1e3c03c861d0c2e0aac03a810b015a1ff203cc6170c3a186c46b843d0842228420b88c70956194442487a1045a1ad4333861911b209dc08987a30c1a02b405787fd009a0a3c157810b03b201e440e801711cd18ae38386670c32185c30e88d908f2044c3d1861b11ae183426782cd0596164c02680ab0ffa124425a810700ae01dc046878e887b185c30d861d11ae08b430c88d90ae618343a885b70ca221243d087070fda13bc30b861b0c3a235c116861911b215cc0fb827708f2044c07587a30c1a133c26284bd059a0b2c16380c301221e3c01a85ed10aa228432583a102fe12d409080a904021b2435283eb0c56197c3b480ef0bde032421e87bc90ab133c265832d05ba02a23f6c4ef0c2e186c30e88d7045a186446c857304ee11e43d182cb058e1fb4061812111ce05fc0ac881c909308b4089842501792116066888c8d0f195439b86868f0704543c1480f855e02fc35b87ff8eaa194a3e4c6b7055d1ef62e0846311991e8e0128ed88f233c94157478b80ba24b23acc1151e991cce461809f10c11c0630c86170c3a236430d88d70ae215cc461809d10c11b2630e8617099e131416682cb05820d9c19f802b005a0cf4466808d01fe))) (q (q (ReplayFast.packedGroup 6 0x12e08b803508ee03ca021c3ed079d00de1198425096a075c05e40158d060502009c2e509c60daa003c0070c32185c16082b9005200ac12d889300ee01e404840078c32185c30d88db00220b2c16380370026001c00a84dd124a13c427988a710420c5c0bf4015800e00dc02586190c2e186c46d82cd099e0b2c0278eb9020e00543c9808f00020c6c0214015800e004c46f80110c1a13bc00a841d0062146c11682ad1e8901463d982d8809f001c48f804b125e186430b84cb098a013c49040158c32185c0038015100223f4028892b000e23f400986190c2e0b3426784c50582016407f89150f96033c01a88d311760cfc1b340598c3a186426784c505960b040168045834e0d9c2a04015800e004c30c8617059a12f416582c10572043401288fd01be1f2c0d38200800f00dc30c86170c360b3426784bd05960ae400380150636023c3c9804500b2043405680ab10ee169c40a88fb00e600944894059806e001c00a831b059a185c30c84cf0596023c3c982b91002016442981cb0c32185c4008007006e133c16582cd002a0c6c047879300b6230417988c90922186c46d841700260c5416384cb008a02e402c885300220e8c08b804b0c1a131416081450412208443284d900f6026c1fa81030f960f44423826f068200cc796836508ee22ea03dc0130c2e1864025861b11b623142ba895d024621ba022c013058e00dc0038015062a011402582c1098a132c1fa806d8412029a022c6190c2e186c46d87a5084a08cc01b8007002a0c6c26782cb059a023c3c9811705ce12f415c83b508163cc405e88c9016a193c08687730df60fec24388d308b20e2a00ac0070c32185c30d88db00220114279882100260b2c163817f006e185c30c80150f26005c0bb804b05820ae44b08e9905c60824179806d01410116009804b1392255c30c8617058e0b04104897b03f62192003c03705ce186430b861b11b60044453839f09e21084003830f0dae1cdc32a804311c201143d282330181011630b86190022186c46d88a709e2001c02180c311e9010e01b84dd05f2012c26584c5081602fc1fa80c31132028a003c6190c2e229c009803700960b3426784cb098a0b2c1638001011e1e4c0398007104205fc17c82f7081613741fa88c50086241448883d5120d010e26784bd00f5004e30c86170c36236c00882cd099e131425e82cb0026023c3c980430216229c26f84f1124a01cc4848045004a009c0d689b28217133c00984cb09be13ac1964107925e24942d789328087004c01b84df008502fe476804b11f2186430b84cb098a23c4027c3f507aa2312021c04b11f2186430b861b11b6004416582c711ea13cc2d7882111f605f420881a28027048430c86170c36236c00880010086076c0278015002620843d284f30462041c08a84250d0e0302027c043006e0c5c02781db0002186430b861b11b600443068793022e02fc2798821002e1e94119842501821d6432b870f0e721524028c0310c32185c26784c50a3601441b787cb006a22ea083c23102b902fe01b80430636271a021c001006e0b9c30c86170c36236c008860d114e0e7c2788421061e1b64387873900861e4c0ee854a8087137c30c8617114e0b3426782cb011a01142758042808b00dc26784bd008a0bd403dc0270715010e00886190c2e186c46d84f10096132c262899107ea010c4624045881600da021c6190c2e0b4c02288ba806f0b2c15c86170c32133c1668037011e1e4c25e838d03920b8a01bc6190c2e186c46d80110002010c27884f3114e20840ed8017002a1e943c98115046610941d18f4d0c2e1864008861b11b6010c27888a709e6208400a8793006e058c1884051859a1314160807b01fd00de01880110c2e186430d88db008613c445384f3104200543c983a3002e1e942128233022a133c26584ef0646076c00082cd098a12f416080c10ca61d54324807f006e028c24a80ff070e037c08388c0806f00c430c861705960b0416e88bb006e069c42340438c32185c30d88db017e042c05f81db009e185c30c80430f26045c00080510e1e0d7439d86bf0d16195c30d88db0692208400b886d0f490d76008860d0a950d260ad81390621014630b861900861e4c05f834903b6000430d88db0d120c4409c816f104208c40ad4043817e000430c86170c36236c16684cf0596023400a801310421e9411886170c32011445d861b11b61094018804100861f2c423847706b9013e00086190c2e186c46d8011059a133c16584b309620e8c1cd87931176023400a801300a2013c01888210f4a211c3e5823106bb09cc3c14349817e076c00886190c2e183416684cf099612f416583230692152c1d1839507361e4c46088bb011a0d741c343498002186430b87350e6e20cc32a88e10c32185c30d88db046621b20edc0110c32185c0ed81dd104200543c940bf8c32185c05f88328623133c25e82cb05720f7a05fc0bb087a186430b861b11b6183411988a70842000408a80bf00220e7c32c86bf0db60c3c38884cf097a249418884b506f60e3446043118022186430b88a7073e000430d88db0842045411980bf0cb21afc36d831101760b3426782cb00360234022802711760d244d6443d8036133c16582cd011a186430b8045008622ec26c87531395107648c86190c2e040c423892b032a) (ReplayFast.packedGroup 6 0xce2132c19906a209942a3c437067114be0dc8184841f032432286831d4e1a1c75584d71dea097c3a486850b8213a414885af0a8e083c29742919c72076c704420f832e165c2ca820b0c1e0a44301814b02921dd43bc81b3029a1a2c0c484f904b2149c10781e70cb215ec4e7452f830a14c429781b309e21ae40a546bb8b2e165430782910d76180a3a0c34b012e362a39ec3f9076e378a39dc0c3003d1cde27587188e6b008c548471386160bba132c1870a66091c132454589ae1b8c77a84eb012a1514616834b066e16c61b882f705fa193a2a2c4d70dc613ac2d98ea70d0e3aac12f87490d0a16c419c8337087610e41b882f705fa13a42a245b186a20d2c2d845b387ee0bec1b8833b066e11041a8834b185a16c60128ae68a8b14bc0cc87130b5e1cca297c5470a5e06140c385310a6606cc143854504d6051c0a684fd0b5e16c42d989cf036d1cce0128b188e5f0c34500472d8b5e15f2393c3771d8a0cda390c02515a11c7e1a8871d80e600f238dc1950e151c6638b809719351c5e3228edb1d4e3aac36cc1950db11c5618282ee895b170404b84ac8e27165c1058149029a13f427c82fd0a521ad635a82f6895b16642cb860f051616cc12c86a90d1606043ba84ad0c051c4604b8c928e1f17fc455470b82b2049a1dbc34b05b60edc19c4709829a049a383c0971b7d1c0e7558edb0db11c0631f86928dfb0bdc17e82d68df7052c0a481b3029a061437acee3024d1bce33a86930db11bae1a586e79d9a0cda36dc6270db3049c36bc1850d93053435fc1b3028d1af62d7825f0e92165a1c4c09517ed084e2e085970b2a084c10783888a8f151c0c785308d7711d43bb46b98416165a35bc19906a214ca35ac371066d1ace1a883368d63025c67a411586ee0bc2088c0f50151013e088804e806f045401b40c1883e0302047c615011d027e309809e80f3184403c46ab8c363c62078c11301e103be08980ee8c03183c30046038c1e180a2dac6130b69020608b808080fb045c03e454d8c2a153205ec115017917be30885ee8be318442f845498c2a1522332c6bf0cc91a9638786ea8cd31c3c33446a18d621a82320c6b10c8118e635886388c7f1c0c31f46378e0618da351c7370dcd1a7639b869c8d371d5437e46918eaa1bd2345c7670d551a2639687408d0f1d2c393463d8e9618f2342c75d0e4118d63ae86348d071d6c39e467b8eb61c7a26bc71b09ad12d638584b48cdb1c2425a466b8e0e12d2157c6bb055d199e35c82ae82130444084407f822e01fa048c11f0121198e30a8f448cbf046c79740e58232039213ec23d04f9022e08f808a811b047c04640ff823603fa2a8c61d0aa1153e30e854e8caf146419c460b8c2a3a6a2fec6190bf916fe30d85be8c13185c30545bd8c3616f22ddc61b0b7516e630d85b8821b046408645fb8c2e18222fcc6190bf517de30c85f8871f18642fb415b82b60abc35b82dd8eaa1a12132c5e30bbd06de15784b51e4e1af209ec13d1b8e06dc6d88c9502aa065432541b7836e09940ca87e684cb253c4a884d70e2e1d2c34881850312063c0cb82dd042e08441c741b79936065426b87150e2e1c4c3ae874b0eb619ec348866d030e06dc09dc13b024d06de0ca81b7036a194c0a0897712f205440958265071f025415782590d521aca1c4c5ff086e10ec2f08603048e1dc40c38773032e060635982ae827b08541c78657012e399c1c4813d030207ac1cf413d82aa04f232cc2af0d7e1af232bc097199d0e3e10a86570cb2135c38a875d0cf6025c1c7825117be050c0dc865d80522d0232cc657012e333232bc19509ae1c5c389874b0eb61a44336818703d604aa329c1550281194628a85170a1e355a1c7c2150713135c38a871701261d743a5867b0d22050477d8155168200a45ef42b5856a0e246ec85671cfd0e262b185651b710ad62af85610aba36ea0e6c38f09760e220e3c1c7056a0732327c34b05ad06ee0dd872f0ee61a6a326c6cf0cdd192e11681268c8b1c4c26b463192d20bba315cec3067518a67a482ec8c4b25a416b460d8a2a26ba2f9c5e50a5917b618185b787aa0b622a5c30305a904960fd812489671c0c32242e1899e132c1708322896316bc2cb449582ae0502248c72d0e99118e396876088bb117476c4461829a3b7a21ecea51df510864af81b912d9107617886cf0d1d0fee0ca818687bf0d2c76b439f825608b626b896f0cd9004630d8617002223442798818809b08b41008619009a08b42e38870871b187430c80111196171c441436b9d3a1b0a1aec6c105b50d262228ed486831454222833a86533aa43af43278e2e3bf2096c15502590c460aa8126847f187430d8619047d0c3e38c84d685c73b840a042dd9dc2050a166c71d09ad097e38a84d6847f235440d84f7113d08b630c804d10ce171443442018ba6173c00341ad8a323c3a0d1c2cb00ae0ae40e4832f098a12f4160825f08ca068c10081ad10fd080619784c5097a119416680571e5606b43f0805f1095076e18182d683af24341a889ca83973bfc0c341ad928e11144ea41a3928e095c4ea410b89ae3ac417641078faa1e1a060c113045e0302079c32709920ca205fc6150a9502461d7808c811f07442a4407b8c3208fc2c185ba80f309dc2f84077896e12ec1b54059885212841d284d2809f042422386310cd5)) (q (ReplayFast.packedGroup 6 0x1dcc6c5437d87ee0a461e983cc842f3a9c755810904a21dcc616845b005200941e88b8d15ce0fdc0cc8351030a0edc0dc8cfe84270fdc108c45b07a1083e1a587ec832f2cbc0498b768213045c084819709be39a20cbc109041e045c75386451d561b8434181850312062c12382111a2613ac6fc834b0cae10dc23081968423045c084820f1d4e3aac0c28189048e062c322868309ae3bd437084eb1bf20d2c327865714ce10dc0b18197826e13a40fb85df1cee178c429418f8bc2176c23f82808213083c08b84df0ee6084c7538eab030a066437082110312085c0cb818f04be1d2434385c10b6602543a08657066e10dc21d810906f9084e08b84df0d621cdc38385451d4e3aac37081850312063c0cc8197042e3a9c370811709ae3bd439e809504be1d243428eab09d212b41058149029a084c1a58303052216bc27e4213932a265c7048d8b0e8216bc1098ed6842f10e40128af484230fe42e08ea709ae097c76f8eab0da63a743a481850312206417880950286063c0cb809706ea085c10882590d521a2c3ba86030b2a184c27b897703010e561ea857e86fb091c2e085e10bbe17fc2f185990a5a085c10a839504b20df435286ae90a716bc2bd484986a20d2c564484786a20d2c555420f822e137c1074815812a025c60e45b196de0c144f5420f8b62083c40a884598aa21060498db4907b082c0a0481d81262dd240ac5b1041e389475386e1004a00a45858bb306a21ee61bb8336841f1dcc75384d7041e1b8477a8439012a317c3dc8c2c887330f440e8de2841f1dcc26b86d3107a083c35881b908720bbc0148bbb06062e3221cc4d71dea3a9c37088151bc5083e75386e1022e1c1c3a08657087610e4107483d89ae3bd475386e10ee61cf2419c0c3003520861828a06903b1104764481b812e2dda40cc3f905dd16c608b84df0b6120561a587190cad1cd60b281468b631cd426b8ef50ee637e42d8875e8e6b151439a86b08c9f0c34327480d8dc20ce22a2c1170a8a1c1a39ac1b9101a1cd43d6809518591cd640a87351d4e097c37080951d3a0cdc62f837105ee0c5c50581570282085460e473586a2025439a4815812a2cca406c1b90ee61eb40148b8c8ee713ac08b47178dba3aec75942f3833200f209ec7730dc9045e38b82f3196e045c09e8ea709ae1b843698315168e008c553819906a20edc3c9865685e71c5c17947ad86961eb23e3c40b1e620be41d287c6900f0f4c1e747c785f20f4418c879a8e2f1c5c09e47c58bc2176413d85fc85030a042fe4271847616ea08bc11704e233423dcc3030c9d09c62e081950f7209c46fc47b989ce39dc0ca86451db61d4c6da46238c4619c2132cef50f8d04f63dc813d0f8a32dc26b86d3062a2d1c75386870dc23aac1328023154d1ee609e87b890030d2c3fecea709ae1b8477a87ed86721f9e21b87c68f970fdc17747c7879e0f4c16d46fd86e21bf23e2c13d05e71ee475386e11e620dc419d84370f0e0bcc1e8404f8916013a3dec40b07a11ee608b8cd08f5b1d7c3d2c4d706e23bd437e47a188b60f3a3c3c40b05f11ad61f383ce827b17040ca82710279182e17e86b484e30d2c75384d70c8a1b843438ef51db60ce4299853105ae0b6c095812708d209c42bb860a862b0ddc77581518f260bc209ec22d027a065418a8ea70c7a3aac3708687030e061414381b9036a054426e87868f270fdc3c94315827a137467f43118e4a191209ec315032a04f43d08ea709ae19143708edb0cd20c44783843708b6112c22886571db20d141f586d305ca0f3417e83f708520bbc4d28a53063a134a0a8c19506a200fc01e86b7024e0cdc298811304ee0e5c0aa81511e111e8609e83151d4e19143708edb1a120c441f583cf086e195c775835116aa008c559479b889611442694793886e0f4218ac315022e1e4c20584dd1bf11e4e18a840b02791e3e2ef85fd0562182218ac19505f21e4c18a878e8f270bec1b88ea70dc20cec21b83d102791e3e18d8cff148e08b43344311832a33fc1888e02827b045c28d85c1027a344a35ccea709ae1b8477a86b88e330ef416d470f85fa0bda0b6c16d04320522381c0971671177636982ee876f097c26b8ea70e921b8c7558687067206140c38533086e06cc12385e302961c3c2ee41178e32045a09dcea70e06191208bc6b1022e04ec654834b09ae3a9c3718eab067211045f283b7030a06643c5c025154d0ede0dc8029168d04ee358819504be135c75386450e921b8c75586871db606140c382470f160ce429984370bc617742ff813b09ae1b8c3c5833706e23bd408b83f707f20edc17d8de28f1706543588ea71d5606140dc811706a20d2c3c3cae700462e323c1c2d7007a1dde32086ca8dcf0bec17c837105fa1b9a08bc1170d611dce31381848ecf0c4c17b466982a6049a08bc3b509ba146c2e0813c82133a9c75581b91df6025412f87491d3a190c3b3814306f2085410b821104b21abc34586690eea042430180610b2a045c309884c8ee310dc19d476784be135c3218e9d0dc6018c0a1833b051e085421d8259021219a435747658372050a09dc13b0b310c5618a82f88ec31e7c177475f8696209a3aec6c10c9d1d6e21585ba8eab025c554460b8c1617bc7a087308ea707ec095475182ae3b7a3a6cea703723aac0c2474b86060bba35cc2db077a) (ReplayFast.packedGroup 6 0x136c26f836505720b0416580070352186c30c89d112b626644b6834b032a20ec41c85730ae219da081c007139604d42738999026a13a430d8619039616340fb81030022053413a895b05bf08b409441cb802204d4274814d07a6256c4b681950f663aca09ac9c7002204d409984cf0dea131478a813109d6001c4e889cb13320d2c0e582df09e2172216fc61b0c3222dc2938838852f0d3441341cb8c3a186c30c88b3116215cc42d413584ea256c003813512da06544e541358206191476d87090021040e00385111395011677a82d880231bd4003861b0c32185c26784c5135e272c2888817138e01144e985a3002213ac2748f15133227441a581030bca27542ec85db086e169c123813512da149c0e541358c3a186c45885711151040e30e861b0c3222cc40984f3116d004600389cb12b625b40ca8817008a274c4ad810313aa09d44e3800713961bd44d78511098a12f44b68297002210dc22f8eb9134e3bac763845d03ad040e30b8275000e272c37a89af0a2218642ed824712da065479f4045902e271c00389cb0c3a186c16582c1026a13ac27389d10b5e0114081852b0a4a06a441f4103826a001c37a89af102e09d44e58511138e13ac4ad86450d06139c4e885af0c36186440f88530246040c4214045902e271c37a89af000e272c2888275026a3a9c37084e713a216bc30d86190b2a0b7c2a389d50bca01144514547800e272c37a89af0a22186430b85470bb1165640b89c7026a139c4e885af09d6001c4e5861d0c36186416582c1116e202c4584135902e271c13a800713961bd44d785110c3a186c30c84cf098a26641b2834b0b2a13a44e885af116e204445886450a4e13d475d883905aa04d42bb885c8b2b1bd44d78007139626641a584cf098a0d9440b8275138e144430e861b0c32256c27686451db63aec75982d707a601142c681f7073e04a429384f7116109d600389cb0dea26bc26784c50e82274427384e913320d941a582750b2a15844c245958b2a1a5213ac999000e272c26784cb05960b041918275035217262e48830902f1bd44d780071396187430d84dd09b614344cc89d105fa0d2c39e896c9017149c0d4883886230c4429947e589ea049a3bac6870a611dce0a980148e6f17143f246f5805a3b6234bc3ed07991a564e98eb9137918361bb85dc8b93187430c88950a4e225a2cac56713091176011892c871b058c00f42b9800e272a12ec6830c8904be09781a8847f055409f404585fa186c30c823f09ea13c440f4007800e0b2c15c84e30d2e0112100c55509ad01d628c8074827b05540938695027d01d609e83368023097403a82010021097630e861b0c32097410085c51116223c279880a84bb18641c6825d09e6205c2e3880884bb186c30c88cf0b8e2212022c25d09ca0112085c30302150d862d7859484bb001c16582b900560722058c3d506b9013679c82d6800f001c27089d0800f001c026887d13a501362aa825d009a187430c896d016211741668ee9024e062c0c9854106c2243222ec6190c2e145c4ea845d0bb112c62aa84b08b4f132c26283cb07e910861e988b486cf15641ea83c88347156c322404d809a138c30c8617135e25b44ea89990bb61764123843703460976272895a8347146405881a3031606b637a81868347187430c854109c20d144e88ed1067102c639b8772809b133c25e804d0716008c267804d06e2138c4cc896d135e187430c84c5121a0d9c1a68541031606b41298984809b138c00384cf099601340a382f701621dd402240b18b8225b44d780b1125a00940d140b1800e013417d82f7028e052c058802310d501362e48421125a170426284bd009a00a4232404d8b82001c16382c1057209742d38861044201322e4c96d135e1834003887d13a61574434861d0c32135c16686e30c4e195c2e4818490d3274c2ae82011d5917260c585c890cb3d04335485f8d820b622ccc85f0b31218e769869290c321f4003485f89220c3a42ac3f70b2d1fb620882fa8eeb058c26f832c8ee713644e345a792be082c30d86171d6e10442d347078a32209a324cf35024d18e612f868509f902c6058806e800f136400345dd9de20cda2e8c6390da9001e27180068b930d142a041a782c6051a0d2c07f0466109432487ff040d001e0d3896d133226bc4d389c7060617744ad81a505ae146430c86170d8a3bd437084d70cae10dc38385c90ba2001a0d2c61d0c320d141a68541034a24322eec999134e0c0c4b681a70bba26ba3a0c55b1309177628c861d0c3213844e8873d068a15040c5874105b20f4c1ea89bd079a0fdc2ee867509ae15bc09547418c32185c3628ef51d56135c0c38557048e176c4ea473d8a32186430b82d70d8a3bd437084d70cae155c21b87078bb22752022c61d0c32133c26282cb058201120d3c61d0c320b2c16084e309b2139401381a70a820d144e3895b0e0e1cde0aa814d028e257a383c96d1332269c4e3895b121a064c18187de8d5f064c32546258606189417646a581fe09fc053468b88f61192301c02b021916ce151810c89f316bc27c454580e200f2256c6410dc9118604a8b7488772a1404a8ace876f066479f4217842a0502084c2171d4e1b841a5833909ae3bd43f38108842f045c10b83b71d4e3aac0c3819909d62b9c0128439812630b210bc217076f)))) (q (q (ReplayFast.packedGroup 6 0x14c15782950bf2171403c876d0ec6088c1ce848f0fe6167c004807b00410e7608f8119019e0b74066877d021e11d41d186010042163c00442af857e131c2c185e10bed03c608f8119019e0b74066877d04d2174c0878667109a0abc3ab800501e21e5c06782dd019a04643e687e90182146c26882c90a920084284855081e3047c08c80cf05ba03343be82690182146c08d839d07460f2401085370a760a5406a803301e10b76067811901961f82010c11902361efc06687f48013033c26682c50b7a174c08f811d0a0e141401082dd11ee000c004878885bb046408d87af019a1f32149c0cf0526221214ac0cf0232046c29242938232046c3ca40a5823604741e980a484e3064c1cf422f8d061d1a0ecc40d07a106c620483d0835307742a441a587d20f3a0aec5611d4d04be2878810820b04142e785c70ff5041639b87e082030abc074c09901dd033e08c811b01d22512060c119023603a44a280cf01ba0302067c0c10232046c06780d30f51033e06c80c18d361344164815d023a1a6c3ce80c1110a109411981b102361ed408f878502321f8408782bf098e0b240ee83a3019e06a42fe8101020a09bc13980ed10ae20bc3ac8003025e2022080c11d0f3a047c3c281190fc20404149828f034a212c43384db0002000c0be8808820b07743e940cf83ba10941198277019e04143e940cf88f20e8c01b40c183621a6c08e879d02361ed408f878502321f8406784cd058a043c15f84c704e2030411782270456202443388570aa6167444180530746125c0ec85fd0b7617240d4858f10f211e4211845c83b304743ce811b0f6a04643f0810f0ad2161c2c18881035211cc20f870083631a6c26882c90c2a05762a7888281831a6c14a827103b204743ce811b0f6a047c3c281190fc2033c26682c5021e0afc26382c9055e21343e482ab0c3e00147a082dd10f21f044048003018222043d585fd0b7e06a4277850508f201e40ae888302420e8c2938081105e00c40d847c18d360a5413881d9019e1f0214ac1190fc2046c14a828f00a61674433427182361a6c3da81190fc20afc263826f04ee215c13881a88f8304743ce811b0f6a047c3c281190fc2133408782af109a187c7a0800510f217243d58881083e02f2002c61f084600123d5c5690b0206a423c85ee83b3047c3c281d903ba20242a988828ef3133408c822f04561f343ed85870b911dbe26682c502321de43b786010b1e16ec2b485810f55166e25f82b70b361822145c11902360a1414587dd0b3a014a3cbc22f0f2d09c62c185fc80f70464066811f0efa09a426682c500f616f413885f90ff213bc2b485ef0ed61d5c3d9459d897e0adc2ce86088f5717bc3fc4005800a081a34dc0d10d351e5e00181d9101d1a6e08c811b0cdb035c3d543fd8cda1a6c1fe40cf8b8212fc15b85fb019d1e563e080cd0fed17e606684790ff1174e08c811b023a1e5c06687948aa7134416485070aa5033e08c811b00a6131c15f85c10bf2171406781190fc2046c06587b48b8b046408d85d30b8e1492067c1190236171406787e290d715842ad8ce290d3064c093432d874a0cb2430c0c307a21ad420387b68ec30c0c3b043fb8a260fea1d2c2f9074a0bea267c4d5099d2176290857e85d73d24175485b8bea177a421c19906a2202a41fc6850cdd20c61e980a8903f0b5c19982ec902f067c0934813860a054c3ef40db8232047406d48118bca155c188480b8cae146476547d3817a1ffc3e447c784ee17ba3e1c30d060623ba11cc23902911eee11e823502911e9e18685af05b21e9c27e41af86360bda0d5c1ab057a06ba3c1c34d0f051ede00f801908520ebc16747b383ba0e8c05f417d846e07840a2817c885f10bc21382f88f4f3bd439147a38436052a196c32d05f11e6e5bd87419b520ddc6cd44a9854e12a4086473d869a0b5a384c4a50b651c162f2857e8e0321942f746f5861a0b5a376c07300191aae6cb83051b0d03ee10280fa86db104405b436986da130c1b44695860a0b5a30dc61b09f9198622b83d08c8f05bc0a3462d868a0b6a311c14d05fa008230ec30309f60bb430dc6d30e4518661a583368c2f3a7436782ef0b2605022f8c59f04e1176e20683cc8b93090c35540f188f23d047858f210be203c412b81a08b4f144c0c24595885210cc05b40fb81f60282072c4a501c916360cc82f30e0206122b9c4350b7d15c622b83ce800f001c3e34547800e1e6a02cc00700b1134e0038ea284f3001c13c42cf800e134a131c007059d098613082b104c514960d487f8819f033c3db44cf8c4604aa265cef50e8513162bf8f370e8912f632382d888bf058c0a4445d892e0a5438243c98f761fac066887a81ab1e9c3e980d50f9d020e041801a86cb1494293882285c318b433042cb887e3b1a163c157027d0b0637683c907ee0bec1b88ed485733c0c75581870a56175a13ac2570311075e0ca86fa8397157426b41a9910e03343e141038a2a11142ab8ec680db066403a40118a22209a003c7a312da040c00884eb09d20bf437a8007135e27444cc81d70e79004608180110a06133c26582cb058e0b040bf801703520c8c17084e700d906a6165810300220b1c281817f05fa053437a8317000e26bc4e5895b133225b409ac19506961f7a081c6f5135e00440a686f5000e133c262810309ba) (q (ReplayFast.packedGroup 6 0x2e921cacec716c10d562f285d685bf0f4c1e78437079a0fdc16f87a108e90b7e59f8b4d0a2a1d845a184d90bf50ae628a876085530f3c152c43707bd068609585330d0e19c20bcc5830255029602481f7014a15341ff817909b2009c0d083d516a62ebc5d08155060604a433786751db61b3c77a881f0c8906865ab8ba9177a12ac0aa82de82f3134c2a68179176a06842898b628343191476d839482f3025c152411189a62dac0be810f8a260e7a052c049014a043c0bc8b96821f13640fb852b021e2d4c1038bae821f13640fb81a1040e206a052c0490a562ecc0fb809716fa2de415c810f06a901262a982a9009213641e980a7014a03141e640a587a604440528419176902961ea8b2d01260a92024c0a507a616841e683cf0152029c20585c5085a126416782d109da009c0208049015e052427f8503039a0eca2d0c54d004e0a941e980a909a60444023804902fa16845da8ba9166a2dac220834b04a2202a2d0c3d503f62e841a5882282fb134c0be81950a4f0f545b544d397620f545e243ff973e0f545cb42a596ea0f545be41698292052c0b48501054a169213dc5a10bc2176413d8f10855310ac26982a885bb0ffc21783cc855310ac2a985bd004a009c154819789b217dc0cb40c5818603140578149029607840bf419789ae3bd416c81970606149a154c2d109da17e415483fb03f60b740498b308bf317ec2fc843702de21822fdcb4507be2cfa2fccb3d168a2cfc4f48511060a1d7229fc53f174d17de2cd80930be32cac28c8b228ba70a4c5a28b21167e2d341a585c9888a3b1a16ec29d17520b7415c45c797860a740138ba68b8b0f9c07e80a88b7b04742de44d38816134a2dec11b0141134e1e682fb074a0f441f3842f0936134c167811d014111fe10f8148871f11fc1c7459f881a16a22cec30513e5166e5b9851916b5161e76d8ebb0d0604a416c84f70af9160e0ca8b5e8ae705bc00f45538a760f4c08885519666153e0498b7a8a9b2d241ea8b408a932cac0498b728a7710142158027174e14ec29fc51916d114ee26b8ef505b20bf43c34405804e2d1c2028b548a730c1416c442b88562eca202cba717962e7414e8bc309b22eec10381fb16f50c6618c840505f114de33a81288a571c0c5a045279652024c5b845258a320cea28fc2d91d7a0cea282c5050a0e0a74284c51916cd141e5d2851316c1141626b80951dea2cc47598b2a89e7085425844c783422d4a262cbbf09b22f1a257c40307c60f32255c51916d5125e20183cc891f0b644b4881885bb0a745b981fb05b911de1828f4a88eb2c840498b3888bb11ec167442b812a025c211c025164905e60128178883f02545954419812a2cd21fdcba9053a2f121f4c09716f10f2620882f8877b10241e6439d825215d427e439596ea05f43a9438b83f60de615c82dd85ba0d5616d86cb0d8e3ba4344885d02550b76291851f09890ae618782cd06ba1a24774857f0a5604aa157c20b03e90ab61a5829d077a3b1a155cb3f053a2d12087c5230a3e04ac08786890ce50aa65b98b79053b14441a5835c852b02545974293852614542878ba485272eb42888bc8851710fc28a8ec0849f2034362422b84a60712113c253030d081e0aa8303097905f60be8b6283ab1f2c1e641c5832a3b941fd41c3812a2c920d4c30502a612f20d0c097169d05f60ca8bb082f705ec28b8513179105ee5b6850f16cd05e604a8b28828b144c15c41098a22042208bc5110ebd043e2ac8394820b155442940f18aaa1cb2072c511022d035628886b6806f184c01b403383ba00ca069c5110c31033e1d181a8819b11e43e340c182f60b0c0bc40998332169a040c519066d01e623c807880fb09142b9407b885617c202ac61709f9014e18682d880970ea4046403588de0d52019c3a300fa0ab40d44021818621d407280b28013087c0a5400583a202fa001c1e1053a05140e14001819e000406e8001019e034c06780010232046c06c87a88003046c00087b5019e04643364001819e030428d811905ba174c066804b00a60024154824f05160a4c2128033052a17e403c87690ffe081c06782dd019a046408f877d0ba6012c02980090552030428d824f006617e414a80790eda00143f4876b0eae0a1c3eb82850fba000400187cd02fa13bc2848663004100ce06782dd0ba60334025805300120a2c14984250232046c14387d7050a1f74126811f0efa09a4060851b097e043c268805500420e8c01980d50a7e1fac01a847700f61ce415586e908ea01f41aa837900ae0cbc1c587ee80f7047c08c877d07460b2415b854d09e61f340a281c480670e8c01981a10d323c84155873101021534000800309de05f43e640558232047c3be811b0a6e14e43f58055006a23fa029c11f0232033c16e80cd0efa030408d86150c2200843fc85370a721fac02a803511b9012e08f8119019e0b74066877d018212fc08d82b703aa077406a80210a72012c2ef85fa8097047c08c80cf05ba03343be81dd0042030408d81d501aa14ec3f585390bf20a54134851b020a01e43b680990095002608c80cf05ba033413485d3021e046c15f84c7001212ac2578419083e109421187f30fe20a4c3f4859b0ef2014c32c876f0b8217142c085f68013046406782dd019a174c060851b023603c4113823304561f7414987db0b3a) (ReplayFast.packedGroup 6 0x3092442cd0b19f60d4c5574883880e0f42440c34d1d8d21fe1a68338901f06e469547fb805a2f523b9c3050ee51636289858c8f7f1efc72a4701901e1fea2e9c7010ba50d862aa83608073145c01c48538a26214a42ec51310b91efe28887be8a9b159c2a642758a2e09d2107c511041d17d62fa85d88ddb0c340ac86ec90fb0554324487b82de052243cc4df09b2337200ac30302aa00521aac50f06a921de28b850f1a9521c64388e1f0a323542438c5170a2a3512437ce3b0a2e3532436c5151ba5219e28c8d2a90c30d34558485d8a2e3a2a42bce550a2a3a2a429c5170a32396a405c2551af11fb61a6819310151e4618d8a04870b0e143f645b58f2216d2426c1fb0455212e2af8dd0905f0f546e7481b888a0ce2408cd6b0aca3492407c5610aca3a52406c385035d2026697855d1a6118265c0855716f90a6e14d86088fff36e42aa8db68ff737442ae8dd28ff3352c26c8d488fef386426c8e168feb388426c8e228fe732c426f8e208fe3144476047ef8ace156c65884e91c4d1fae2af8dac8db3144c36c47e997d2137c63147e5882216a2088c353033e04423f1cf010a611f4e28c87d30a551f8633a86930db22fc23eec19503091c5e38b80d28fb70d2c288860a8faf367426d8d968edf1dbc27084d91add1ea628887a88fa70d2c30546f988120bea332c6650df11f366a584e11a9d1e5e28987968f9304ac3e3c6750c173bd4371860b05ad1f060dc823e8f7f14646ba47b59876138461f47af85820b6a3d5c55f02111ea62898d588f3b09546a84797832a141a3cac5ad0bfe168a3c3c78709ce138c634423b847616fa315c3770c560452269c4d319491e261fb81148d471a8c27584e319851a8e6f784e5194512d635184b48f0f30bc2708c2a8f0b0bf4282477d8efa394426e8df08efb136c2738dec8ef31de427284e91cad1de666184e1198d1dd63bc84df0ee91de63bc8be08e6f1cdc26f84e91ca11de626d8be68eeb13a4630476f9ada136c6bb475d8ede13943ae476f9c9e137c66146918d220f723b5cd6109b2358a3afcd5709b235523aec4d919811d663ac84d909b6395a3acce4f09c239423a3c3dd138226fc4aa4737998e136c66047039896136c62346f397ae139460d45f78de613942fb470189d2139c5ec46f397b2138c5f146e98dd213842718caa8dd3329c2738cda8daf3aac04c46b78332160a34dcae109d62a8234cc69919a61394739469989d21384667466d8cda334c2758dfa8cdb13a42738ca48ccf321c2748d668cc7198c66984df1cd5198e27484db199919663bb803e8c3f2a4c2738a868c33139c2708ae48c03115c63b45fd8bfa136426d8c688bfb31842708c5c8bf72a642758ac88bf3055443445f789d630aa2f8cc9909d636222e9cbe709d630ba2e3ca8709d62a022e2c21f0df5154e2a9864480970794025432986520d522d2c0190122007a2d0c1930dae21a22cec35303b5160e28981868aa73aec0ed454d8ab6159473e453f981e143c603401d80e2007229dcdb10aca39ba295c1950de5149e6a18c3304a23642101c203026d14262b385591b81141e12881868a0b01c400d45039b8e144c69544ff992e055c63d44d389c6333a1cec1590739131e2b3855f1b1d12ae65484e319b111d618282ec88570c340ac87de8223135c75386451dea1a1c76d811105ad10865ba8565176d107e2b18567170110662ac856719390fee2ac856716f90b063ba86c48557143c73842a99c62144c6a641118fca14c2052c2fd05c9012602480a5022210ac15484d908160b740fb82d105f20bec1e683d1074a0cb417e83d307ce027424d82cf023e245c00c814d09790aa6168842b05520afc2768025004e3cc420587bd000e0f3414ac49b0d1505a628c864482770bf41fb82f88223029408884210a75044602480a5022213640fb8027052a153409d8169055605540948edb0c8a14642938b62852b01240528027022213640fb82c1098e00941fd82950be2146404a8b62852b191476d812902aa0a545d743fb883e2e82160c0a5004e2d0459f802516422cdc2208519058100ce01984fa85572ebc1ea8bbc82fb05540a989f28223044421085c6822307dc0be81110a9905f601382ab03ee0fec1bc8bb1004a1412088c11107aa05f20b4cba907aa2e8209dcb5707aa2d4a052c049014a10ac09d83d3079a05a426c87bb018a065e104827f014505a601383950f76009416884ed085604ec1e983cd03ee05a43228edb025205340a4820904fe02bc051413b804e00940cb813a849b1b04029417982b212f20adc3030b3904ee0fb802702762cf45ca8b9b1d661b2c77481788277009c16884ed09de10ac09c81f707f600941ca816906f219141668929124e2cc45b38edb1d761a0c313813b02520b642be818d032205341828231028e056c0d9824d031105a659f8b450ba617ec59b80e5086e2d2c1e8827b02d1101610f81d687ff18dc33a417d89a605f40878b6285bf04ac291869485a7161c32242a98f760822052c04903ee029420283d3004e0b4c59e8b51172a0aa45cd84d9173205540948edb0c8a14645af42d3804e0b7c26c853f07a60f3c21b83cd07ee1d8426b8ba30da60bbc1698ec685bf0b7c1cac5070a22142216fc3d305be0f3c21b83cd07ee07dc32284d71db61b4c371812b05de0b4c1ca81950cae))) (q (q (ReplayFast.packedGroup 6 0x38dc57987cd04a61fb2215cdef1bc218ac5c542b986060be41fb82ef0d9a3aec0ed834d057213840128b168573159415c40e181c2138404b8e7085f70c0c318859c81c3024c04b80e108562a342748bdf05f20bec43183f70046009c5968819188a300c1a58727032a30dc38b860b0fc110ae0708025012e2c2a17dc4e7184e009457040e190c613a42738097012603846138bdf06a6067c2158a050186300c289871717e214ac141863f05ae1e1401e40e190c613a4273809705f632942c48a430b1603822c4c0970b12162e1a8802d1bd516260cf870b0cea18fc38e8029170d0bee274809706a603842c5858906a6218c274809705f6284c18682d70d8a18f438e802b1681162e1a9886309d2025c2c582fb197e284c186878300e6197217dc42b05f5162e04b8589833e066464340e1806213a427084e70ad2025c061802d06d206ac070819f0332199a070c0970126208c2c58589106a028c07180e101be20ec238883710561f442e78289009d208e050882301c207ac415486389b6025c734485380ba0032253c02515410bee04b8a6685f30be401688530126025c34b82f905f6136c27484e109ce309c6288bdf004e2a341a9842b140a05ac43a802b053e0434253849f096e12ec1b7834290a7024c04b869705f613a44298bdf032a300a429c02d05f10bee2708e7085f31a5c27080971ce21a5c27484e7012e206417c8ca51bd60bec0ca8d3685f7024c04b8c27004a2b841a882fb0cea04ac0f684d685f71b8c19b837100520bec6ee8b868e2f055443e8717024d20662888e4685f31a5c04b809305f20d2c1a98c450f7f009457d47179db607c432242f98d2e13a404b80930e2e0be416b86cb1d763ba43df86e7188a32fc0128afb033e01340f686448f7f136c2748cb11c421efc38d8d4685f3136c17e82f91c420c343dfca4f186e030c0b580df0146162c05047178d2e136c04b80930f7e0c141818a6318a2390c061816b0052037c5d780a306ee0f4c38b47bf8d2e136c27482d70d8a1b8440c87bf066d206604b8e43197e154c0f981ed038a354a3dfc69709b6025c04983770f7e31440148bae8f7f1a5c27480970126154c0f68c5500522d04026819f004a29e216ec2dd07a11ede016810c8f530094011810c83930ac415e81c88f2b078c046478196b20ddc68843e587ca0f3a2dfc4d50e4d16ee2ac8567147501e6089847910ca01e22c0c5810b7d147e28f8a8117aa06645f14245886a09142dd47698f021da46a5819f15711e0665a8a9d033232123b4c19503262bca348c5ef0d221da2165c56305951dee04b809518291db604b8095183d110e09482d903ee110a06ac19901aa173c0c347538abe1e7c40c414382863a7c44844ff89fe054c0ac8cf08d5719445168a2f060628d2328c6ab06160c346c04075832a01d22dec873025514a6294810c8b430d2c2ac835c8b0b34a40fd8d768ae703a43b645478a8e2b6c1288a948a8f095c1298a848a3f147c0cf8193180d147e5478195150514066b180971a51134610f840d0172039c1e842838d963ba43628eab0b41011e06180a1008e0a0c07f44cf860a0ddc28f449b83261d4a1d2c3d709123c8a18cc3d307ee221a14acf310f7a102c003831909360a541d2844d059d05ae06180b482cf059c0b58262852b0f3414a83d085770aec11e80fe899b214c32888570a22357a1f7c0971a45000600083ee897f00043db40078002001a22ec0010a8d01660008058859f000416742638002098a1c3c0c30ae50b7600082fb09360e941e682dd08b90c9628785e50aae0c3c34484630af21e542ea42c9843e05242d485010486161421885be858b102410842bf8a1e135a15bc7a90f7d096e2ab835482cb0d3432b411f8036053408ec2fd0979032e065803a82371b9404041198a221aca083c15302510006000898281b7064c267405f90c63bea001cea50071000644b80db134a00043c0889680030afc15b800104b6046444b811d058a02cc15b80b5081a088401482c9000607240a340038232225c08f811d01b6046c16280b3056e02d42068221064a006c1fb802d097e134401483870592000c0b2817f020e224c272805f0729059608c8897023a02cc16282b7016a103411082bf02ca136c2de4325899a047c268811d0ef60c9208dc897023604741f580a291330fac2ed4897812e26ea44ac5551dad01b61a881b900d9223e1a88199025d041e44781071311224e26684d10656223c02f8931124624742b08760912314640c2488f820e263c18588ea911b14bc431ce9f0ec91f5643181848f8706e409e45bd841216f23c0c1190236047405a83cb01451dee00c816f06450fc61e9867680bf047c08c805e827f06e409f41078f8623cc18289a080bf1f54083878100be1dea083c11f0232041a1f7c3ef07e20b3a265c053099603c2445c4c30655221e1818f4a8d4f0d3475f41e1829207840a5461d804a009c2324529853e02da1cdc0df021909b60f181c88453103410841ff82aa0c0c312861d0a520bb4314839b0d9a1b5476d867b1dde04a427e8141027e09b4114857503d207fc44386a691130efc12f48878eae023a294c6250a5218723f1c7e3030918de31b8ef5001e0b6405d844387a6029a07fc0a1014e121407f4441910e222422084431be922266ff84451bd5221e6198c27087e) (ReplayFast.packedGroup 6 0x19142b285611e0e0fac014845b0bb62f42164c1ef01c619d4371866f0d9e14441bb833b086e0b240f780e30cea1b8c2888377066e0d1c1a7833b0cde1b3c76d80e1012e024c322811505da15942ad8487082a111c4e089bf0dfd084e0f780e31db6144410942c98f120f42109c0e104261914125c5610ab60a941148e0e8447103416485da8427038404b81a31bf507be070809705f207bc6fd855b00522e1c0128ae1002234da0f7c61d09be0be428880e1042607bc20685db04220f441e98437054a3bac76383510b16088c12542a58aca156c70841ef8a220be430e84df042603840f78e0f0ac200a426b8b8f0da60c520f7c51105f2187426f82130ab6191426b825f0d061b4c3a481ef07a6088c15283f704220f4421b8eeb00522e4a152c115054a0c941aac4b103d203c2192c02917210a9626f80291711088e288855b1d4e3c0c26b86d30c8a1a0c39285e50af215fc0f58355086e0f441fb82f105de0cc429684f11c0507be28882f90c3a137c2ad8ea71e06097c3a484d70da619143418213012e0f3c3d083cd086e0fdc7638ed505de0d441a7834706ea092c2f2835503d615fc20d83db0de21c3411181ee8497009457541ef8ab617941aa85d503de092c30786050962263433542138b2e03846ef8de50ab6191412f8ea70d061d2478183251bce084c1e983cf0f420f3421b8de907ee0a92352c1ef0961084e2d7855b01e215e40f485e50962084c6f443258b2e10342ed821107a20f4c6f484370649187617c80e10a3613b41978097194a0a546508cab0ab6144432284d71d4e1a0c3698f030c3a0f4c35283d107ee04540148b3a8d4b156c04b8ca5086e116c656869b8bca0d5430fc1eb0afd187628883cf086e3b1c1a8802515350be628880e109ba13ac17c861d1e0e0fac054859708b6176c0fb8cb3197232f44358cbb04bb179412e81048c3b00a427580970cda2d042ad80251542321c008c19906a2144432282cd002218ec313803d00ba169a17cc02909d6025c30e866d1682156c17c8351004a1a6a30ec02909d6137428880e11e0e0fac054843708b60f342ed81f707ee21ac30f8eeb0c3a2d2230fc62b168518762888eeb0c8a2d2c5a686830b9f1794082459788160b7217cc3770021038e070809705f207dc0f681fb0b2e02a407080971ced02a678383eb01c602a22cbc1210a22146c19784ed1bf60a546f2802515d20d4441383770b1700a45c742f9825604a40cf819505f20ece01284dd156d0be6090851b01c2025c2768025157a3c1c1f582f90bb615842ad8b1c85f3048428d84ed029a144417c8159086e00940148abd08a611341f583cd08160ecc06184be8767278477589d885f310dc0128b0707d600a41e683f708160094578862b14f50ae6288855b04590a9625881ef06a9029626b8ec70da60d1405282ee82230fac3d040e185720ecc28882a50222038417c84e7081610342c58de7008600942b084370b9e2b722c5c0e105f210341d982a502220ae41fb84e70086009421b845b0b1615942b08e128b1714443158ec706a200a453943b385f20384152802d02220ecc15c83f709d2139c6518043004a102c206845b15be376c6f98df5033e1584287839f0c8a135c12f81e91db61b4c3a485971df2049a152c11107660ae407082f907ee139c2b480930816103402183ed184630c421b8561054a309422484571866143c26b86d305de0c2c2c589fe854b14447638eeb06a22c9c011861e82230ecc15c80e105f20fdc04986a502220d2c374840b081a310402185610549044635283b30572038417c83f709d2024c205840d0e4e187417d8bdb1882010c2b084570222143c621461d81c20be420586a5012618740138a888c3b0be407084070d4a0ecc15c83f701260c0c3c282ef0d9a3aec16c83d3079e15c4224861d15291c9e07082f9081a102c35283b305720fdc0498c35189a15843b0851318011a961d982b901c20be41fb802d0d4a1c9c18182fb05de1b3475d82d907a61e843c187858aca143c3b04783804a2c12393c6a505f2038401683b3057213a438b8561081632bc021802508b62bb470f850f02211c5e206840b1c391a961d982b901c20be41fb834b0cce15942b086e9081a102c35246e9860618c40ed46a59c820fb43d046678a2220021d9c0e105f2102c15c80e105f2136c2738093076630a42068025008600b47028ae3086e37b42b08edc8b9f0d4476343b38572038417c83f709b6024c1d98c3900860fb4206843718c615841ef8c47089215c4632850f09ae1b4c38a8a070b17030c2c4c0270a871a9405143b38572038417c83f709b613842738569005a162c70b87370086100c203802508b611341678afd06d2394c2c48353033e143c32284d70c763aec39286d3007a0b5c29882f100e20bf42a183710765162e07083ed0572038417c84db079e1e8421b83df0b1315942b0840d1d0d10ae07180a28573038426d84e109ce15a404982b91c02317402183ed005a1e8401284370eb23a0c58785650a2a220215cc0e105f2102c07084e909c215a404983ed08561ba45f18cb5005a1e8415c8778885713840498c6701c2139c27082f907ee0fb41e78437005a1e8401484cd0856162472d8e190aca1d822c4c4e105f20fdc070802d09ce0fb43d083cf086e00a4266842b0932113430e85690572)) (q (ReplayFast.packedGroup 6 0x440908097066a076c31286cb06ee3ba41cb8271025205340aa839f0ab600a402489f104262d4a1cfc02917690e5e0708011012e07ec73b4335814a0d340708097066a156c0128b0c866b0c0c1a68025005229e455e837705da14643cf4109814a025c084834b069a0cd426c8314866b025c1aa41098022038404b810903e607b42ad8e6b09b239cc0e28d668213025c084851b09b21fd40148baf1ac20ddc383422f860a054c3c64109812e042473841a182de084a084c011014a038404b851102120f7c08b864506ba12241b98edb1d7611a416b83010e8e07ec117812a821314440088121014a038404b8093133e26741258e27004a2bbc0cf812b034219d42f585e90c7e3bd4371803f007a3acc359833901de0e5c1d24011805a029404b80110cc6156c19a81090fe60e7c66684d9199e045c1bb865c873f139426f8e6700522ebc1b1c377022d0cd665f84df1c85042604b8011066a02941a68108866b129c26f8315804a2c1a084c0970022198c2ad80a5062a139426f8e670a221b9c7528d610822066473685830212094c7374315812e0044331855b014a333426c8ccf0a220be2008c02d014a0cd400883150fdd004604b801109ca3342008c347014a025c008834b069a0d560128b08802302941a38335012e0d540088363004a2bba1b1c5110f590d567118d630a320be63d2882680231444360801105f2351a008c02905f200445cb4347805a025c7234335805a029404b8303066a0d1c65f84e51c8a0d542a983530f7d0d562728e450a26354a1a3c337068e146464384e51ac50d1e19b830304be1b3c176837700522ec42728b40866f14441a58552866b00b405280e1012e13542ad8e490d320d2c014860d17690c961a5860c862b038404b84d50ac2156c72486991cf60d2c20886e685f30d2c37e81168593104410f80b700fa16a215cc35305710aae1558e788573067c0264271861a05643c6425d812e3342125ccb103f6389a119c59d13c9029601680a4845f067c067c195004a2af2054c6350d9e0c2c42982ec814b02a405280e1012e39246f5855b09d6138c65f8e4503f620641cf84e31c8a13ac65f819f0f7d02a606784e3015200b416440cf815200b405280e11be2038c28d84d90d4637b40fd802515be34d428b81931bea04ac10887a10ce610341e9868901e237ca05ec159061604a433786cf0c6a1a14177800f001a13ec27e8417046602f406787570ca9038e6f785131a6902a601680a50152038c27184d91bd9038e052802d01521df42ad80e3045e37b426f8ca303f608b4095819f032a0eca117c02d09ba13ac6608f0703f6116c729822b1aa902a601680a5015208bc2cb84e309d600b40708e191c3632bc2ad81fb1e0e0fac22d83cd1c3e097438b422f8b2e376a054c02d014a038405486a301c6138c6f8824b03f6191412f8edb0d061d2413840a9805a029407080a91e0e0f3c1e88df104960f4c1fb840d0c8a097c6f986830e920d52054c02d014a038421b845b01520f341e983eb1be2092c6fa86451d4e17943418f030c3e175a054c45b086e00b405280e107ee02a46f8824b1bea103412f8ea70bca37cc3a48f030d4a175a054c0a509d60f2c1fb845b089a114c01680e10152100c20681f7059e08bc2b0815d0c8a135c34386830da60bbc17e82e5068a0d8c15c8cc70b9e332a15cc6451db60e7c094819f09ea2c042f98b04845f13ac7328cc90aca0e7c0cf81a3804a2c0a071c02d1caa029607181a3045e0ae407082f909c63c1c1f58029086e0f341fb862b178a156c05242f9865e138c164cf0708b6133215cc22f09c613ac26e81a301c6038404b8e73136e26d473384d30ab607ec0148bb1057214646b142b986ee191426b8ed51db61a0c369812905da045418384f71e3e15f2117c0971bf20ae428a851901c634ec117845b1a8508be26c84e50572145428c81a301c20f3c1e883d307ee1034706822f190634fc69c8d410a7a14d40fd80f10e7e1d143678ee905de0bc409484f506660cd4456422f8bb217fc6418d3f1a7235040fd80f1045e0d8215cc0e30572381a0a8c4d70da6054476a42b98572136470142b981c2092c0718645059a3bbc12f87490572139425542b98d063b6c070827103d207ec3298d01004a2ba476d82c91492056415c42c995d2084c0a682b990d234fa138c12b025205340aa8159004a09c452482131a0109c61388aab0326339a138c2230292082c1098a4b01e20df42584213828e030c15c41a381c603840d182130b2e37846f284e509b2156c6508ddf03f609c43228edb025205340aa815919f229040a380c3004a0ae601480190b4a02243ca42718a3234ca109c1a3012e37e20d1c0e301c2025c27584e3034639cc269855b03f600945848d6303df146413841a389c613ac26e80e10b2e38cc7158cb50ab607ec78383eb086e114c226845b079a38dc2018515059e19147638edb068a04a41728159063a2942071c2c9042607bc07186711d5619d4371863f1db6144404b82b905f2068c0128b0b0a22067c1a8803d0d661c7402e83710b4e0bdc18b8a248347038404b81a31c4d0be628880e10b2e3c1c21b833906a2068c0128af6857300a476d80e105f2165c15c8b9e85f300a428880e1012e0c52164c21303de038c76d851101c2025c16482f900520c560d18bb485f3) (ReplayFast.packedGroup 6 0x15f42bf85930b9a07d2005ce611cca2eac581857d0afe179c03980370015033e26b830f04ca1a24182804d14ba1c14530409f8aca156c731404d86060c1452b84d914b1012603d8011014a0134067809f05a610342ed822304220f441e984370052039c024822f0aca135c0a8826506ee0c0c18289f309b227d2117c011014a03841178305099e09945e7855b09ad08be0708a6f13ee156c08ec37702a101262cb802d0a3214540248629060a28aa024c51506ee0ccc3c089f7045e0122073c0e702d5027e2b080cf009a01ec00880a501c2009414981510a32145404f862905da0f4c36687a11d760b5c1a68ac6813f146417e8303060a047427284d9144e030c06f801f07a6053404f834d157d027e33b809e823b1464560834d1452146401680c3003e027c42b814d02390a4e0168377072a09943a184d70a2a0ccc16b86c30d9e0bbc1fb8211079a0f4c0148293179e13640788bc0872b0ddc0168303072e0d343fe8519072a13640148b64872b00a41ca4397872e13640148a7c872f00a453d42d3819e013400880a501c20e5c1a6839f04260b4c26b82650606009458a84d916210e7e0528397069a033c026801101c208443d083f707a6009458a84d9163a2c442ad83030ec20ccc3144397819e01340148011014a03841cf8213072e14543fe439f84221e841fb83d30dd20b6c36186cf022a13121cbcbd11d1e0ddc26c86251d0d0b4e28a8e94842715942ad8e96819f013400880a501c2199c1a583150aca15842ad8e9704220fdc2df80291799013603d80110b2e02940708347004a01340678213153a199c57984d915e205540948edb0c8a146455c42138b2e0d3410986670ffa14643fc42138b2e00b43fe8519190a21c40aa811d87e21e82067c59709ca199c067404d804a03840088597068e01ec0528397073e013427280cf95e60d3408e80ce809b165c02683a50446084c57b8af915e22a742d783b313c2037c55c83d30a320b4a1d9c30d02b204a4138c83f09f9084e2cb8cb7069a165c0c982131c5a09c451042138426037c0a683f0874b2ab463e819319d101362cb83a5155a341463e834d025609c4026867514320bf431f80c30a0a00f21d2c59715ea088c2cb802d069a0e942cb86750e8604ac65c8cbb196603c43fe83d30a2a1e8465e43a5869a3bd437182db07a60f3c3d0843710e20ce21cfc4d909be2bcc6838cb5069a06845288769025619d431f871d00522e6a1cbc0e10022165c1a3866701490d1e2b285610ab638fc1148e3c862b144420683470bb507be79a812880f700442cb80a501c207b403d81ef062a0e5c0128a9d03f62bda1cbc59709ca00943338af2862b07bc03d81ed0022029418a84e509be0e5c18180250cce2c3a1cbc4e5004a199c13284d70a322b021a3c34b066b0f4c1e884371d7d0c5603d80e1062a07ec399431583de01ec0f68011014a0c541818025154613643338aa4862b009413284d70a322a5a0f7c07b03da004401680a501c207bc18a833503f6009454f4335805a00945804315805a137c18a83198606009457e4315805a139413284d70497009457f8513157507be03d80110b2e00b40f5c02515d901ee0088597005a01ec0f58d4503d601ec0f68011005a029407081ef03f639720f7c02d03de1394125830302d2099426684d685871de42878e6284cb1b4c77a829105dd092e26f802d1aa907be0168cc483d701ec0f681eb0022165c01680a501c207bc1258265005a047c3ae830302d2332c28b84d70ec23bd4148c3f705220b62132c0e1002200b42cb807b03de092c0f681eb014a07ec0c9811f1e7e1d6428b81691cc5092e70d81fb195d07be272807b03da07ac016811f1ca905a610883190f41047e28983b680f707b400880a5069a01ec04f811d8a321ff204fc597013e04746428553191213643338c8a823b139426f80cf0aa6199c6b640cf89ca165c3338d4a813f144428a809f09ca137c6bc8d4b1ada08441fb86e8813f32146478c8b042213641fb86e9191101ee052834d03d207ac0088597005a0b4407081fb019e0fdc03d811d0326027a08ecd4f0dd21dba04fc34d0a321fb40c3843704ca1a4a03dc1210062146c0cf81ab06d213b441284ef00f602bc41c809f0f31033e1a6821107a20f3421b83d30fda3afc28a8d7c809321e406784e5179238dc0248e82819f32f466b8b4d00930ddc312401181c2025c0168011009207ac0f681fb1c9200945868d670a3202360c98f3e8093012400880a5012e0d1c046811d023e0d543ed8675019e04aa08fc097014a00440248347011a047407084d9062a05640948edb004a2c3455e855b02d104761a680f904e2047433a860b0a221daa08ec12b033e1daa046c347009200440528097004a023406189e501f22892046c049002202940708097011a299a07cc34d0a32064c3e4408d804a0484168802901be0f4c21783f5098603e405080f70b4a023408f410f823a006a07bc2bd0586082206fc0c30146029c07b80df041208d40594049802200b405280e1012e01247248e150ab607ec0f78e4309b239140128afb033e043c6a941ef82420b44277830309da146c05e8a55004a030c57d8d53032604ac2de866f07a61b3c05182ef01be04261fb816a8093038404b81090092389c2ad80110242092c0128aef03de351a024c0a501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x65c5f981530041065e06280a701461eec044407b80f2002c0708093185e30a42ad84d909be30ac5ec81a103f608b4095819517f901e600580e1012e024c27780790bee174c28d855b00f6165c0cb84ed1846068426b825f0da61d240d183f7081a0bbc61882fd061612c44ff821501860e345f641a38126025c00580790ba6156c2fb807b032e068418786891d4e3c0c2cb8c2307a20f3421b83d3034630cc3308c251dd63b5c1a88b270046171a0d1c55b0d3506862898bfc832f165c2ad809301c2002c27583eb17b60f3408283f713f20c2c17786cf04be144428981798ff62f7203dcc2709d62f7a03cc093012e038400580790f0e156c0fd807b184e138c629407b8f0e165c03d8c2302f202f44ff41798b2e048427780c3020a0f4c1f18151029a04a433786731d3a1a24078857d186216b4111859f107a2fb20a8c01f00320ebc191410581860f3c1e680a70146101c13f8481041208f425f407b8b2e138c03d8943187604a41f5866f0ce63b6c1e685db0d9e1d24344864507ee31ac17782f106c203c408285af06120c1c24984710b861aea03cc1210126025c070800b09de146c276807918ae3c1c1f58597086e0f342ed8c3f07ee31d42b0813109ae1b4c37182ef05fa0b941a28339067e312a098c5110a1e1804625407989de0384090851b09da024c04b800b0ab607ec62a807b025201e476d86450a22143c44c8c4d18f2039e22b8f0680f70484277814d02b2055403d814904320fac1e680c5014b065c053408984fe082203dc9fb1e0e0fac06180a70146006413f80410cbd01e6094866f0ce63b6c34286890c8a13e428e81048093165c5f78223188100de0aa8021842a07ba008c3d1079a10dc1e987f08017012403d80110b2e00b4052800b018600a401b808907ee101c20680e7079e1ad425f814d07a601e43ae8779045e156c07885af0e7e1a243428749061e13f425883610606082c2ff88710042178203cc0a50a3601e41a9800b004a0b44008802d06d20224061840701ce1ad425f83f7006e012403d859701c20b6c36186c50d8e3aec367863d0d0e1a24098888705de1cdc17e855b0afe006c32285210a8904c670d83471a8a32bc2bf8513033204c409983650a61039e1e5842a8113039c1e84079806e009402480110b2e00b405280e115da092c54f8b0109be156c18c804d84ca135a01bc00b0052030c012804900f600b405282d101c2048406f83d3006e146c27681a100f20bf400f814d009901e615c85bd032a2aea026c51b05a204a433b866f06a6221474e8abb027e29da01bc0e10016048406f83d30052030c012804900f600b4052803709de13640d0875f15fe2e946858193037204ac2de866f05fa3a7475a801e806f0044070800b0242037c1f183d30052030c012804900f6165c01680a505a200dc0a68129097a19dc33786750ce60bf4367863f0d12006c0388399009a170410883f701120c04181831905e22e8c3af875913560dec0c9855b0afe01e401d40899c360d1c3fb872d0e2d013603d80a505a200442cb800b004a030c01480e10242037c1f18037029a04a43388eab1db60f4c25e8049005a027c0268aed1a8a21c470f8193044d013601683030346191201bc01f0032169404483228017012403d8011005a0294070800b07ee103401b815114ba156c1498a11055e013452c82ef04ca136436686750d3e1d3c52b858702520f4c0a681550f4205e450d42af81c20124008802d14ba156c03d80a506f20f4c3d08a610456288a149c4e509be296452b82fb004a278a0a8c0370022002c20683f7009201ec01680a501c20c140a882ef04ca1b343a1874f1d760b641e987a1013e135c16182930a361332149c75d045e04141b085c31cb6139466541798292082c25881f51cca094c6ae4151814a00dc182800b07ee012403d8011005a054417782650d9a19d475d812905b20f4c3d081590eb2156c26b81790347394c28b875e82f3136442b4151814a00dc1828011001610341fb804900f600b415c81a3002202942b080cf860a1c5413286cd0cea135c75d82de806f0044005840d0806012403d8597005a02940708e1b068e293438b80cf1c3e1e8401283d315da00dc26583531c2e0b6c26f81510d95033e2cb802d149a386c16885c102f20f4c1e780cf195e139426f8e19071e385c07985b90bca0c342d788a2819f033c3fb81eb8b5e0eca067c50f045a033a0bcc0370996179470b857f09be1d140a8ccaf1dd2033e095819f03d5002e024807b0022165c01680a501c208441e683d3013e002c70d8a4d1c3e00dc2f2857f0d121b1c16d835303d500de70c87f709ca0c340bc8cae80170384008802d0092084404f83cd07a601ec05280cf14b60384008802d0092084404f83cd07a601ec052830505b2099431486c30d021a7c3a186cf05de002c01b829302a2398c688857d035216b4665859f09be082c24a8e5282a30384008802d0092084404f83cd07a601ec28781510afa15fc2d685cd055e167a149ce651a1e143c0d4822f9cb21394664403781c2004401680490422027c1e683d300f6029401b8e631a2203c40d48e5309be332a005c48d00220f341e980a5060a0b64361863501c200b40248211013e0f44229844d07c60b3c1c8802900f6088c012800b1cbe00de287803702a31de405e8758806f) (q (ReplayFast.packedGroup 6 0x60c603409b803601e42cb80370016024c36286cb1d563ba404d8bdb18761b645ff409b8d861b3c02382ee8093030c082816f0032007c1f183e7075e026c20382ce808f038401082d1003613b401b82fd070e01e404e83cd07a6006c2cb8021001603840498047009202ac01080790022165c005809317b630d406286611885027600d80790b2e008400580e1012602741e78105086e011c02480bd187e2f6c2ad80c51886115c1ef8c34818b002c049822b17fd02f604980e10016008403c8597013a0414024801b008e0f3c1fb830513f228342ad86670526033a04ec0e1006e0084168801b09da05b403c82230eb6100c20382fd0b2e002c04983d307ce0f2c167809d0292143405783ab074e007c1a18047017a30fc61a855b0ccd02f6010800b01260c14505409d829a05bc0238049013a02ae18281a113f102765ed867706a60d2c044ca89004e30d2024c049060a30fc0fd8bda809327e40fd8a0c808f30ec1828a088037002c0498be50036002c070809303f631ba00dc4d90a3601e42cb802100160384049801b17ce1ed42fe8303011202f4506401b89b200dc03c82230b2e008400580930ab6006c5f08bdb17d20c0c2d782650e461d0c3a784fd0afa05341e98149079a082c42a401b8ab6136403c85970042002c070809300920bf403580c3020a007c00d83d307c60f9c0a6867702520d1433986890afe178c04d8407059e0ec42a0827d008d026e06183d102d6019424f852880d701ac181882080d71cbc61c404989b201e42cb803702720084168800b01c2024c04480f300d6012461c81eb1401022616880c3020a0f4c1f184bd029a0542035c55b09b200dc03c82230042002c070809300d6031412283cd07a6026c04e84bd05b216f442c87b1029a1b2c36381d30c2608c4089827302921a84344820b015615fc0fa87d908f20a24080406b80d60f4c03dc197079901ae25e82d9029a1b0c0a386cf05de0fdc1e880b5093e01ac29440798016010604b809318a900de010800b01c2025c049803718ae2f7c5f881fb00f20f4c0208c3700f604a433786351d3a0224502810d05fa003c05d80f8821b002c04b80930792050410a8c5881f32f7c05380a304fe08241598235016602dc25286030f52311454680f91805022606180a7014609fc10482b3047a08d400c88750166103c032810c80f705540a981750f223142020c021012e002c0708093006e315c5ef8bf100f20f641eb83d303f624fc49e807b011205340aa815318a2281426c80c318a6028c00c82b900822a32044c021012e04a433786750d9e3a7477a8141042a02220bac14d02a61cec502407b85fa01ea044c2ef05da0b5c246839307f901ee181830518a22814061801f014e028c0ba808880f3025c00580e10126315c0fd855b004201ec09484bd0cde0bf474e8141042a31641e48c37060601e203dc15500f3314426c837918a500de01082d10016024c2cb807909de00dc5e98bdb06060994340874303460f4c1f1807b028212540a681a913f101ee049800b01c22f9c2ad820b03d208542be807b17d1068e01080930b2e002c5ed80e1060609943a78be7079a176c1fb84f317d100de070802105a201e427784ed0a36024c00580370606099433a872303460f3408283f705de1b3475d82d903de055400a820783d204a20f7cbf9073a27ea0d1c021006e024c070800b06060994340867509de165c16883d307c6068c5fc81fb017a04a44fd814d0353030c0a841a3840e07a43294037812603840058597187e2fbc2ad81fb02aa00dc0948c410cde19cc2ed8e9d0d120f4c0a0857d041601ee2d6859e80f3165c0058093187a089c03d840d0806101c1fb807909b2008400580e10126068c061810507a60f9c1e582cf097e0c840a6801b075a0ea41a181a90042002c070809303de04a40f681fb18d20a7438141ef8016024c3378edb1d3a05040f882150c8a31ac2888c4c8347008400580e1012607bc0d1822f049628342ad86670527009c501424b80420c140a9877304ca07a429b422780f6103403c84d90042002c070809317c62f4c3f4886b042a199c5ee802717c600ac3fd8b210a3e144c44641a38b2e002c04981ef034630ec5008a891882054c0cf82150c91068e010800b01c2024c0d18a0d044e31d20d1c0930016008411780e10ab607ec0d180cf100d08be5048c6b044f08543b940cf886e0f7c06789db14060d4c0cf8457025e283a0f7c5970042002c070809317f22fd44fd8bef0ab607ec067410f86a60d7203dc3cd07c60f4423d807909b2165c010800b012601ec08789f90eea2f8c5ed83050ab600441328bdd057e19845f5410f879a0f4c010800b01c2024c08781a997f22fd42ad838a821f0f442cb802100160384049810f03ee07b40fd8c69187e04c450684d7060a054c31b410f879a0f4c2cb80210016038404981a3187e043c61d41a3835228240d0ca0d021f156c1bc407b818605ac24f8529059e0214190801a80f3165c01082d1001603840498c6117c22fcc61c81fb00f20f441e6847b07a60f8c0d48a07018605ac0a8849f0a5205341678085021d01e62cb8093001630e40708c6103f6008416883f70806103463182150ee6281c0618151029a07ba010c00b01c2025c049807900f613742758c6117c231440fd83eb079a176c0828c63140e) (ReplayFast.packedGroup 6 0x2b2456b83d50122277c0788ef5047a16da078cad715920f5404889df0e8603c40fb83b5040d0ace06180a703ee12f411ec2fd00d1081e06180a680d31cec17b883300d2012a048c1590f4d01960aa81b91dbd0056183801500c900d63268712802b002c18a8ad7040e024401a801500162b3c18185ed0d861b3c3428ad908fe087c0a684fd0b5a1f2c2d4420780162b2a048c00b1596019401a800b062a0c0c56b8acf07aa123a01ac00b062a2b5c01a809100162b62048c1e309b20194168800b060e16bc565830304ca1c8c27e814d02b201e44ef40358446005600a800b155100560058acb060e0acc32986810da63bd400a8141002a0c1c15986530cfe124434086e30da604840058091047a15a427784ed1e0e0fac21b83cd07ee0bbc25882fd162a0b942008345040e0d6457f86571581005618382b300ca194c33c867b1db61a0477a8eef02aa0c54181801502520b6427d84fd0c2a15d44878b0d006a0ee416642b3860e002c554800b00ca0c54105815515ae2b2c18182b30cde1b0c09485ed05b22b3c2ba861b02810c8e2ab85170c890ace34286cf06061d2c27e83f70b5a185c2d48b1a847b138c564406580ca002c56440658016138c56940358d961b5418182ed05de076c40f82d9091a0e4c01a846f082612d200fc0c31066007c0f2806502ee0acc11e839b0141044e06181a702c6019a053c0a7014210bc089407d86da01f43f2431987a63d2a18ac4e103c7002c56940918c322c4c2718ae880cf007c00c806703c6024210ac5170879017e28b821504a6017a189c1950a26192a183c00b060d0c2618285b6860f2b4c26c8ad085bf19d4349886905bb1b2404d42d38366026a065c34d0f8e21a2030c19300e619a40dc866f0cea190c31f80cb00c1083e365820e810710b41034013898210b404180128473090411c42cb8ab2158c6eb42c38ab639ca15fcca909d2382215cc1fb054d015618581570d0a015203bc47d00ee119205cc21f01710abe181854b06fa0bba153c15902510a8628987e2853b155435e41a18606068214dc515059508ae13b822a8533144c3ee40bd8a2602f2109c561042501ae2b3806a852710c42c042918a2614aa045c3af01150a260cf866884ff025c6b2427d810a20ca13cc07306a61632139c5190fa909c660e824b812a36d2122c09313d508d6056854284630f54443422f8c9a049a115c0cd08f215ca022c3050089089e21c8d8a843b3b84329420989460a6a103c47d09320b3a0fac4710d2107c61e4821f08fe142c3f241ef88ae0d0a0f5ca8901262b2a0f4c11906a201cc36e863b05e506a60dc86210a5d02ee3198edb1d76003c05d84428347025454241a185da18a4367888881d718ec75d803f05b603ac4184197833e1c7a0c1c195112105e60a98155144d05d60ac82710e3505c61c0831305e905b62b1864482a30dfc3b3414987aa3d2a07ac0f50141050618182910e9504c606180b2824b14443154113890a0fd2086c557057d0406288832481f3127c2d940f385ca0cf417b40e188120b72067c40f07060bd2062c55501c902f61a981990a6502d61bb82ec8157143c2ab8328814b0d4c34a409d8aaa16bc31c409b83262242044c5150b9101ae2b0855b1cf5011e2b2850f006f055412f86451d3a3b6c1038140804306e40ab86211df5006e1a8858c80231654196400b8126002c04b8c55008e004426f800b01c2024c630855b0b2e30e4010803700d6006c13284d70a263012023c00b0126011c624801b0042002c0708093062a02f433340478126002c01085970022137c01b806b00360cbc0238ef504ca0b5c1a98088808f026c049800b0b2e006c26b8513008e2ffa04dc00b01c2024c2b2855b017a31dc024c40d0cc1011e01080930016006c2878513181e19841fb802705f62a0a01bc0370ac2163c00885970036137c01082d10016024c061804707ee101c20181a902c604cc0b88173014e028433383cb013602cc02487a90c062a2c62382fb18690126008801b09be0084005809305620a6415380488137004400d84df0042002c049822104f20ac4150804981fe178401880270112311c3c28c4e808f0f3443a816b00920a7c0b18173044100de008801b09be00840058093006e318c206831507a221d40b58047188d00de01080110b2e137c1688037029a01e60d4849700930f8c0d440378042024c005801b00920c0c1328723006e13f410581f10b5a135c2cf8513181901262cb8c410186103418a80b7016a0f4461a8047843a127c30140378126002c010830304ca1a040a08037044631c201bc00b01262fda00dc093001600442728c6680230384005803700f20084168801b09da0124023816d0b2e024c00883f701360b641e980a5017602bc0a4814d013a30ec50482ef0ba2003a04ec03701c2002c03c802105a2006c2768049002205b402383f701360b641e980a5015e05240a680bb079e0b5c0498223017a165c1a5835301120bbc36686d309ae18cc76d81310a46003c09289f8802300dc04980e1001601e411180bd008e00841e883cd07a60b6477a809d002202aa05ec5610ab631d2055c0210016038404984d70262144c1c58178813b011c0108079079a0f4c16c86c70d121b2c350809b1dea006c01b8223001603840498be318d231ac2ad81fb0b7a15f426b859303ea))) (q (q (ReplayFast.packedGroup 6 0x371c1e8819500ea1a3c0a18273069e190c0278062824b34ac0928dc680db2dec04384d9003e00bc0fc822f1b360a6426e829507a2065434686271db619a40368a33041e28b2036c3d10d2606bc01283710fb601b45644295852a36ca14cc2951a4908be69584db1b8e00cc104c5591b9d07fe42d82090be901f603e855f0f3d06c67738182824b06e40198299078a1072017c02f0a9d02ee1be874a805f00bc1eb8093024a0d1c0d880bb06ee035c0a980931a4e0c2c0ff80b51a3e1b341f584e70cf6176c69684fd0b5e34ba05dc37709ba362c0a9830508ea02ec36641b1803e0f8a092c3d70b2e06c2017c093005d021e00f8da8805f007c1eb8087057a0ddc06b802f1a4e07fc68f83eb1e0e138c1e684371a520fdc09241ff82aa0ddc18181ff045e02d215ec3d7003e021c691802f07ca369434087c30da63bd40ca8da709c605046c1417782ee169207bc2bd01ee03fa043c08707ae03243de840b01860fc4228852887e3102c0b54087803e364c690874101ad00be06482a7095e00bc19f8321010e20ca1f3c55f0ab237521f0c5591b3903662af80e481af06e41f0864300c6035c06c8ef287c3146434786df07c23bea1d2c51107490f966d287c11a450f8e0498da887c3037429243db8ab22b5a1b2c13902a60d9200fc3db005a007c5f243db8126326c00fc02d0016007c60e43258cc207bc201840706490eee28982cc85ab00b460e42b38a2606643a642458ab62ed200fc027003d01862ac8d8c803f00ac00f8061048a0b5404a82b2848b018400f8095048a0ace04980e703d5091612282b30772024c6c34061803e018426e82d581262dba030c4dd003e0acc00f82d5012a01840498d850cc228b420384570d6a030c26c84bf1b1205341dd42d5803e1374122c0931a3d00ce0ca82d4803f007c019809507b60914019801f012a0f6c04982f716e90f6e1a3809305ee2b3c0308d24868f024c51c431d94f20d4c5d842f78cc215c41fb83d308ed0b661f68570803f0bdc04a803302720b64330857107ee0f4c00f8f4a85ef025418e84d905ee012440e81b907b618fc0498db3159e030c289835305e60a741a380710c450f6e34981b90532024c6d942f780920bda18ec3d70ae20fb422b86b50cc2101c26c831c87af02544204033812a00ca1e8c1b905310f2e0aa83bb8a260d1a1a2c15506250b6604981eb9b622b3c5ba83b91a4906c60498d9a8067210401984db08ae136426e86610ae207ac16c81b1063a120c2ef83450bb107ae27783bb004e03240f5857107a619841e58093081a367a1e5c0930fae36046cc85550783144c087403380660ef62cb8840806700cc0158027173a2bd41dc8d4c8777024c69043b983261f0a019ce2d0b2e39a2006c51909ae1b4c322867b1db618cc0ac830b0e36003435780b500650a3e1a8865684730f8419f404f851e013a0bfc23902fd0ede2d7815909f901ee27384dd07d601ea01ac0350e150ece1e786e10ee10a9e22586b483f3002c60e415786ee11d2007c15506160a9c007815709fa10940e881f8857308b415c423b893a08ea1d8c6270b050d9e605855b17f50a2e1ea828a85d3135c77a86ef0b6e3b541748366875b303c2b28bfa875707943b643a98ab2159c60f41e58a220f542d0401f85fa07940988875094a007a1d3c1530d5d0e961a587b8873f0d340ed439d869a1ff21ccc097183104d65928023150902de0a98134816702cc38480b6846f0c5c11b4289845a0a220f2c83303ca1cea118c3f9046108de419873b073207960f2823702ed0e6643a8131081e007a1cbc41106da0cb421a85a886d70fac082405380a60dac1634395843e21ea1c7c303020103ce18b80f2863f144418742cf863e0b3a16ac5130e99093e26a838f05de0ee41e0824f05a90e3e36686d11d761b8416a83bb0cad0e364f38a45069a296210ac253042907e630981fb03f216d210ac56504290e2e5fb80951a250e0e0ca819315a50dfe4438d2686f710fc2228c1686f30de41bd880b180d0dee129825118d90de66948dcd04ae306a1b7c193035108ee2d1823b0b550da614c8ee30e350d9650e8a6302aa284a02cc35f07d60164172436188920f921afc3eb0799095612a8d210f3a2ffa12ac35f04aa095c6d0435f9826094c621425584aa09446a8435b86b62c240c98cce86b7066419e8aa085b312dc25d84b90942009c16c40138852109c0094347832a06a218ec7c504121e3a167c31d059d0d16204820886871994077433f859e117444143358bb6103419a420f8dca083a165c56705950a761a9829c85830d4c160433d833e065455e42c185820b5a199c36b0de90ca628981990a0d0c961af835b059d0c562938307860e095c1298c10860f3c745fe42f78126349216cc2cf06de12641a142c98cb20b5a159c09315910a7677b8098847b347c5b781b919d9055e0ab84fa840f287c4f581b9142d078e6c28095182104ee0dc82c681e3057c0b0826281c3064c77486da8123027409d829c80fb0fe408a401580162b4c005801509ca2a6200ac00b03c6138456b809103c60c1c00a800b09c613842778ac901e201f44ef80e105922aa40aa82b280fb138c56480f102b2138c56480530d863a7427084ef059201f441e8aa881e30f4c1ea83bd159d02460f184e309c20c1c00a800b15b202442cb8ace8123) (ReplayFast.packedGroup 6 0xf4c55383f70782221c116ccd909b23352114c093045207e2026c303009902e6670822d01be323417c8c9b05462d1c11b8cc506ee0b4c18c8cdf054202e463f42a184a606e41508ef286332d1c670856501be32a4116810b19aa323402f801918fd0b4e11b8ca9142a0c14662860d01260d343c581f8854700ec64d4167860a013205cc40d001211fc05c82a302cd09b6061840d03b205ac227852881f3103400481d901f202e20e4c3f706310066061887b02de191c10d826d0031059e0e4816683d31e7c23a40df85f207a464d801f09ce0fac06f41e9993607a400f42a1886e07620f4cc8d0542285466282d1004a2a9c0148b4706ee07a425542af89ce0daa150cc9b046f00b40498be4834b10dc0d2422d99c2145c64641a989ae1b4c77a82ae80230f24208821f002103de10f847f03c205fc1b640d5869205c2058c22d102d01a61a980b0805f002c6d4802f09d601a411b802f805e01a4005817707ca362c06a80250052137c56a81a901ee13a428441a996f60d3428c80b109ca371a07bc51907c5035600580f7183902c60dc8199053a0a8427a81a8805f03dc00581f900d20094058802f0a3205dc01280d505a60ea41f1841909c232641e383bf0fe10f8e1a686b88753001c1a6829b1ba50b4e28c802515322b440038adb0ac601940148a7081ab361c6488ac90bf2001c76d816d1b2102c6005806901ee07e405881771a3e0d3414d8c81000e34c2058c025156901a607b81f90162009403440b181aa0f8c00580f705a614646c580b1004a044c67a40b1824213a43798c1f07520d2c05842d381aa0f8c00580f71a3e13a42728333183a009455a8d2d0ab207aa15cc34d0a320b4a06ac3e501ee07e401283e3001633d400b800b07ce2b541c0855f01aa0ae21f3c5190b2e3244564831b05b90f960058d2a87c7165c1ebc00b1b6901a618b806887a30eec1898627029a1afc04c43c38b2e391a11bc4dd027208da01bc565006d0ef62cb8d64873b15942b38dfe87230d4414d437d812e0df2017c029005d0e061a6851909ae1c1c77a83710e1e1cf21bec5971a250d9604b8cfc869f064c0c342dd859a1abc31382dc802f0f2423f821f002e0db21a4c6e30231035627080d485730ae464f42d3816e182c0a6869305a6051a1a3c1b904e90cce2888dc68643144473841778b2e36d207bc0950779037607b817701ba1692035c0d500d50c6e2638dfd0ac2361217cc25d19350bd64238860858b111412b8842857b0ccc24a42bb8a32145c6d742b98fa6372a139c2731cbd0a562b082948533156c15c42958aaa36aa149c51700dd09ce28b8d5884e3144428c8d3a8487146428a8d7a8483373c2ab8dd2847f37142ab8dc0847334b42ab8d30846b15942ad8bce8427084c0cd41f784a602320f5c34d05f106ee0a581470416053404841af873a29c20cdc19b0aae15546ec419b9baa15746eb41839b9a155c6e440bb869a02ea0b8c1950cea1a4c09386c9030504f6090836481bb090415d40818b820202009c4c9002503562b383e68177145440d40078242001a04ec51501a9021e0fc809319e902062b2880880e314641a4406f81c20b32028cecd0101006e6688007800e006c01dc093035d007e04981f8800f001c0f581f7003e071c00d401f803e055400d80310bf2064c3378675027a1b3c31f86e3036600a40fc82a700a2021c28c81ad01ba0344292803b06e201c40378d8b07d608d41af405580aa28c2028c155060602ec028401f8036007c047c0231569007e00f8d23011e139c1f58f071a5a138c2ed84371a5234bc1a88894811f362c0aa801b00ae0c0c15384af067e0e4404e834d073e1f7c361819f03363a743428653047e13ec14681bb011d027600f8d22800f021c0f58d9b0036001c20587bd079a36fc21b83d302e205546c588670d4e02720f5c1eb1b69027615384af00460cfc565838108161be417a869715b20bf404e8ad682e31ef4225840b02e208e2117c02315a1089e0118abe83ef001c6df404b812a012a0f5c01b039b02540d7c02903f1050e0aa86ae8197064c1a68f3a800f006c0148006816f1464065408584be3b5436783c305e1001e26e822701da001c0fc8143012606bc04284d9147202dc6e341c780462b52042c085003506c6068803e810b12bc04282a7067d06be0498d2a8287007c1f181f8810b0214190883281eb08043698474816f0c1405b406b80d61ffa076c8151089001e0fc80931b36001c13840eb81d61a3203ac0ed03e901b60be86af13b1013e2ad8d66809700940fc401b8016006a017c1af063620cc025873a80372dec036802f03f2006c69587c3004a0e0a00dc04f00da007c6d2802f03f2349c6de81b907a206540d8868d03ee3b6c0938669029a28d406180f500322b44038801a80db2dec036804f003e00bc0fc80751b7e055409c81c710ce203c11f8edf0cf219f476d8eab0252050c6958189048e13846e7856f0ad608bc2ef81cd058a00940f541cd8f360734402884f10a2090c149422f88b636d20a1c80f10ce055476f8143077213846e7855503ff009456c41439a4a34bc22d82110aaa07fc696407580da01d40aa8867101e3b7c2ac812589c2373a03ac04f1b7d01b6027801f005e07e45b98da51a460ee40128acc809f1364043801f005e01b4173879b16f6170440781251a56)) (q (ReplayFast.packedGroup 6 0x36cc2898d24810b0ddc19980851b6906c63bd8da2834b14fc289851718d9022e04983b080f715947264051867a0d6c6b1400380162dec00b805106ee022c0058003147201ec6c5840110da0c1423a86290da20f4c1d9407b802e002c045807b00a228e46c584e1060a0ddc314882f1b69066e1518db48233368c2b18dae81eb36442b18d84818b36ac2ab8dae81670b2c114400d801a34c42878d28815328cc2b18a3e811b1fac6d1408b89c601ee028800b002e000c51c8377004a371c08c8ad480e70ddc042407183262b32028c00b000600b46d4401f8ace15847254003803e307400f8b7b0006097400f801700a2139c51c833f0a26362c0398da880a3092c07c8017003e000c125825d09ce0b6451c8d8b08121c040b340459b9a00340e58dca801b145c2898dcc8007097400f801705ce000c02289eb16fa2dcc2cd809516ea088c5bf8555040200343698b7709ba16c43cd82ec808b000c12e801f002e01ec0228a3900a214641bb808b011a0ae40cd80f504460ddc0388dd8811b375c11180d905263752045c3771b9e022c04682231ba1023628c855501ea104400684d91b0d022e28c80c500e6088c6c7407386ee0c1437540519b06088c6d682950662059a022c01f00f6000c12e8017012a28cc6db8da31b0a14641bb830500a20d2c12280f51b721364059400384ba007c00b824b008a27ac5be80730b622dbc07c802716fe29c42aa81c90326000c5c0407396fa03e426e80e716fe2ddc5c083230cf60a42022c027002e007c12e824b015228e402281a500e6022c26c8ad50326066c0468dc50007145c001408d8dda0ffc385408b862a3644564819b0a2e0232039c2611b120e0c56981ab06f20c14039882901161dfa0d2c2e70cc215c41fb83d3034a136432881b105d60dc419241b19b0e0f0456441a585ee3622022c027003e097412580a9002e28e4022819b034a151c1d441a580e6362c052877703490116289851b0cc2115c2b883f707a6075c105827b036201146c782a70aaa1f142ff85988363363456b82830a71056631f81b08153005c125825d003e0b74054801f082502a605484dd1b7d02a60ac871b06d202a433742dd94760c4c16e80e71d5628fc28b83268627064c01389de85bb00e40738a3e8573364406c851504461b8c1008d8e80f701ec12542938dc6072a148c30b076d097600f8d2a839315c40e48660833703e40cd424b803e092a122c0951b6507fe2b3855b14d107de2b38244832f159c2ad8e7681b30ddc1a04017802e0ff400b80d9193505c6013802e81b3165c12e801781b2366c06c81f7002e21c404981f91c763534012817115e9046608c84ad032d07de013809301b207dc0168a8883ef036400b886f1c7615940fb8d4c834b067c1a9803c82e315940fb40f788660caa06cc00b0b2e36d4025800b0b2e36d400583e501b22b542b1829281cb00b45fd40d9802e002c6e940178016326c00b80918016366a00bc09109b6002c2cb8db50122002c06c81a501ca004600b801081cb13846e380e5005e009c42583d115a9039651c8dbf02b2212c18940d989ce02462cb800b034a0e7c0488b7501b22dbc15c804b14e1036626e832f005e03dc2cb8b7516fe03642718b788123165c0058db5073e0cbc017809100221374048839f065e00bc07b4091873e002c0d28091012a07e40728d8f057207fa072c02501b20f9c15c801481230e7c00581a509c613742cb806b065e00bc28c809503f2009416e82910416039451b8dcb012236f2072c32f005e03940b88a3d15b218fc0cb42dd8b2e01ac28c82dc873f002c1cf817681230564048439f801636a40058339812a0b5213fc661015e019a0f8c02d008106960d28d2a809f159c02741a5834a09fa008c1f1002106962cb8d4c824b00ac69140e18692088c01dc0e10692165c01d8d9a81c300ec695834900460e7c26a803b081602e40d280e11ba2371c2aa812481c32b546c580e1041d069601184e7081a0694273833909c6372a19cc55509c637220d2c4d506720692206cad90aaa2b5a19cc5551ba106961a881a50dc605c20d2c339034a373a1cfc03b1a56102c011803b081a374420a851901ca371c26c839e882b3744072841389c6371a208cd8902ce28da19fc4e11b8d09f6153827d067d1036380840c873f135c77a8dbf15aa0e7c6c5440d80760d24206840f8b2e366a206c40b065e00ec13980b9081a00a40fc82cd0c4e34ac12b834f038d103601d8dd2881700ac01d8da88813145c6e94401860a08440e487a0810302042b08d7e87fb02e465b43f58d821bd216ec2dd15ad0c861908e46873302541cc433190ce36a208dc0e1069a046a174c20105d23bd404283310e310a461c186fa81a7034c371829087e3064c58743c980462b3a1e0c19300690ec6633851318110ea60ca83b107750db61dd86270f2d0dae0058dba869300a40e688448633025463942d384ae06b215dc095181d09ce43682bb1a45090e1218272808b011414842a38ace158c6e942a18ace158c69842379ba6145c695422d90ba35d442e850f1af508a62a68dbb0aae36da0f0cdb11b0a36cc2ce8ace82ff36c42a98d8481bf0f5408740b3843e002423f81e102fe02ca05ccc9b0172037c64682f9045232a466f856100762d1c11b8cc50a320ddc072810b045908de2b880270cc2) (ReplayFast.packedGroup 6 0x97c00680930349012e016836107d6162401bc3eb0b2e03dc1af803705c9003e26e8139004e003a023c07d00be012a01bc0831e0d00ce04f80c4803b04642b3807a8003138c275801d00021402007c4e7008d000626e801d020a02140328001006600dc08d896b001e139c09c8047805600b406180dc801f0b3477786450cf63b6c319817903ae3b7c1718817051a2ad44ee8217041a003a01bc02700c900ce6a88d471a92143c0b681551db6205c0138ab8803b139c04284dd006600dc00e8064806713740328085011e00cc29d8db5008e39e2019c033019e00ac5d740cf87763ba40198513032a087409683a903ce00ac5ba408f810a019426e82a309ce023a02fc3bb0c4e3ba40198513032a017c0a1821d025a0ea40f38a70811f00ac1dd86271dd200cc2898195004e017c0a1812d14fe07ec538405f80be0d3c53d401d80560714047851702f63a0c1dc80270039023e01381c914fa050c5dc406580ca140426e8065099a041426b86e30c8a3b6c0008085011e35ac6a38d611aa6055440b8abd00462d8c01280d91805023e26e8065020a000404284cd0c8a3b6c0678155102e04440478d231576024c079408f8c8a3b6c0aa8817087e049c7758047011e2d6a093c0471a4104465638025057503ce0128c48819f35246aa8d73087e3b74775822716c901962738085099a137406780b3006e133403240cf819e139c0ca80b30c8a00cc76d80f30286087409683a903ce0f245ba40f39cde36c44268e6a819f139c059834500660ea402f80290731017e5e0825316ed00de7338db3006e39d2028c0231579012e6cc8b9b1c6e017c71a4001810a137402580cf020a0544013800102f20142067c4e70166021426e804b045a009c0a8802b00da000618b80f3019e0002028c22d0c8a3b6c56188171ae9012e26e8085099a00bc0288105009603060bc864503ae3b6c27380c1102e161409440c193ba2ad414c8ac48097014402583bc80a300bc26684dd010a07b4060811100a204f40f88127035a19d433882530dc63aac3438da3159e027414740c183da137404280c1039a07ce2b185671b99073601781cc818307b40d5813909ba00bc0608085032a0734059856701520fcc27f83bf1005073626681cc83db133426e808503da07c40ca802f027a044401282d303f107c60058db283db139c26684dd010a02cc0f6806580ca00a40fc80931b8d01960f8806507d107c66de8bb9042a3a0a0f6c4cd0c8a3b6c0178195006619a401189f313ee00dc4f541d7944e35b41448abe839b0734036c06d039205f43578a7c83931d3403283f080db191476d8195006619a403641c58ab2158c74641a1812e025460d418384a61ada0b7cda302de118c18f417f86a202220b7cd251b6e368c60b825706f6096a02acd931b5a01546d2411b823600320a0c4eb0109046e04b82aa822b156406f41118b2e0daa01bc517006d042e16882f481eb0e7407a410585422042040c081101103e611a860881c30384001403b8076000a076c3490005036e1ea87f0810b021417c40d381323c0405e40b186ee3b5200bceef002d02162cb83fc80fb354455c8d4b10ee02c200bc6cb0daa0502001c017000602e200ec01d1582143c563401d8a2e144c58b40198ace156c5864003822201f400b8085003a002c00c8003005a034c173879b09b209cc01280db09c209cc06a8239023636a206dc10b1b7d034e01284d904221e841fb83d301a62b2468f8d83022a1b4c16f40038032002c00e800300fa036c00b82e70f3613646df83030c520f4c270810481b701f400c800b003a005c01380db046e30746e98d2b15aa095c07c81930e023cfa06dc4d90ae219841e983f701a7221c6df407d801602146c540198016005c042800301a601f46c58db509aa0b9c3cd83c7078a0684315801880fb002c00b80d3010a000c6c58db505ce1e6c198810b00fa006600c8da481a700b4076406f8ace156c6fd401d8016371c005801d010a000c00b8d8b1b520e3c00c8dbe803b0214005801d002e000c01385031b1601bc695819501a6171438040d3804e2b5433080d307ee0bec6df40d38c8e21ec0b7802704fd01be695806f15a901ce1a9812e803b021400b80db003a01cc0bf8d851b6634946d1837701a505fe06d8017010a007403984d5078e0f143158da7011a101469140739b6a01cc013855f09aa02541e283bf01ca3d2c1c183030b8a01ac26d8dc280e7135468f831b080a362200ec0db010a000c00b801d00e636146d983631b4501ce00e807304520b9c3cd818280e708a40398d82803b0ce46c28db3039234940138acf06a605fc0b7864703660a742c682fd0039060e0858da900fb01f46e883951b7d036e00b80850006060c2b3856103e2024c0f681f303f209140eb81c501b60d520ebcd531ac60e3c0eb42459bee071469b41d79ac20e546b440e384e2038a0c1c1f1010a000c00b80971bf20c8412f86cf1c8e0ddc05a811702160bf41c38e6680cf030c0334085810a04460058b7a810b138c04240d595ae155c56d408583ae0214005801705ce00b43cd8245004a139c6d48111030608e406a8ad4848b139c104c2091b69075e00182af001602146da84e70ab21db2042c4e30016005c0eb8085045204746d44085810a36a20ebc02d03ad08a61998da883af000c15780ec8393)))) (q (q (ReplayFast.packedGroup 6 0xb34012862700b6002c0b78db280b736ec62d82511df6008c5db4051802a014402d84e5001e009418c843f07be068202dc04b00a2003c27284cd002a00c40908001061e0b3475384630c4e1b840128441062a061c2928ec703120e4c0da83570bae0c62028c015009f0254079404b801e139426684df002a00040258d531a6e358c6b08ea709ae1b8477a80510c9e00bc512404b80b6139426f83ef001e133426b8ef5009e35f421f804a809f0f54027843f1af235cc1a5864f0a9628ac0b88d5080b70004029c00b1a3d013e06d8095004a301a025c0971a52036c6964015801e000427284cd0096013c029808300b60054585829b03ca2c7a02dc4df09ca003c1f1805b1d4e135c7638eab0d0e3bd404e873d1cce0c0c1c08e2280b739d47378337070238a2029c00f00a62bec5828095189200a453b82151b51014e272800f00a639347248e45033201ca029c00f09ca014c0908ea709ae3aac77a805b0ef2060c6d5405b89ca048408a85b70eba0c0c186807d005e2962029ce63022a396a027c001001e012c2728121009e014c6ff866d15c2223c6fb4053801e00040298ae9002a2bac21f80ab1dae094c4244053801e000470684e502420a6c1a880970be1013e007812100022b7c6fa86a3023e094c6c1404b89ca133426f804b009e2af46a98d631ac20cdc0f58d46809f139426680dd0106013c00a8ac505162b1a027c4e5053635f408a8d78809734ec69a8d37156e0e446a1400f8242000402784d509ca13a426f800f0096165c013802b00a6016c02f855b1c5e353c5cf8af700d238ca02fcd211b2e2b2c5b880691b31016e09084e900a619841fb857107a6137c02d800b110e370202dc5550ab619841fb857107a6221c22b81d91b85014e15f855b1b15012e2748065009d003e007804b0016103a007c0610096002c26f84e909ca013c062800f00ee016c02f802f0046016402381b90276014c34083bf1dea193c6d940c580c2012c00584df09d2013c000807700b601ac02f802f0106016415e820b072d0186025800b000201842cb8d80802f005c163404b819e013c272800b018a037c025830305ce1354011879b0bba0d2c6e3404b8016137c02784e91b8215546e180cf018a13946de834b0212012a06fc0cf018a012c005804f09aa037c0938ad481bf002c26f8dbe809704a4030800b009e139426f80df09d2012c0274129809e13a402f406189d2013c0008060824f0d3418186e90f263b3a08dcef50dc6039a08cc3d30f420d9a084c4d5066903f61a6833480bf017c2b3855b1c91037e6da8dc71b7e0d2c181824e80df0f6c567406180de01846c2404f8242013c2cb80fd01be139426f82a90cc20fdc2b883d30212002c443837f0a2636f2084c02b004e042206fc04f01fa19841fb857107a6115c021802d0056009c153859709ca0b3431381190236037c09381b90e9a3bec76f818b048e05342ef8281026d049e53a810f1735046e26b8ef504be1b3c17883710c5a07ba08cc4e501fa00ac013812102130004005809e81bf037c69040fd81fa139402785970002002c6c08d930cce366207ec0c509be13940278109001608a408e8111006203f40d4834b00462de2088c0830352199c6de4109818a137c272804f001608a4026c04d1b4904160058d8a81fb08bc5bb40e7869a1f9c0b240df81262ffa03dc34b035101466b18d611aa6351c2ce805100f5013e02783d681bb355c6ad80df1575013e02780c50016037427280e681ef00bc51840e78a0602540738023005600a462483e31509039e04a85030b82097c1668e9d0c4e137c0738b7b03721d343b28efb1dbe074c112828504ce096435480f712fe25f40c040f785aa0b343138099005e27f401289de81cf03dc0738b7a81ef36f409d8b7881cf189c0dc813b01321c841cc40dd818a002c06e809517f600b419840dd812a2fec012802d156a0f8c69140d9805a00ba027c4e5009e0314197800b04520ab46e3404f89ca102c02740cf801636a2027c0c5001613a426f8d2b019e144c1148dbd1b322de46e4830303720f540a4805307ee0fe451b8dcb02d621d4027829f0f6d033e3228ebb1b52033c5bb8b710bda2df2067c2cd0c4e3bbc0dc874d1df63b7c0c58247029a04dc0c7802d095236fc09d8d9b0ec2042451c40c5801603060008d8a815b027c051c0271b05027e68f85f116de0acc2fd408f827208f451687511b0d020e1a5834d002901f670d8e19022a2bb203dcd3716c60e946b140139e0e114415383eb079a039c167801304f901de03b83e11b2901de2b3855b1c4d01b66e485591b65011e0fb804680cb065c104405f9b5615646d140018002001c0a0405b8a1236c202cc5bb1465013e25b84550c0e1f12025c04f001d011e1fd8db4801f34942ac8d2c800313ac007802309c6011c000800f00561374014835f07d6165c20384031e0e01dc232888b05c900de11c85650ab635f2007c4e3010a000426e800f008e00dc26184bb009600942328f06806f011c007800109ba02141f580370146012c01280fd079a3c1c2038464809700041f584cd09ce176c109806d0181011e1578000801f000427384dd010a0fac2cb8361005a098400788990426012c1ac82e506be016417e83af07ee009c0d58543015a017c12a8769008e1f3c3bf882d00b605f202fc2ef0d9e) (q (ReplayFast.packedGroup 6 0x13ac0388b8b09d200940138b5d0a921eac0074063805e000c2748bcb09be13ac26b8ef500c62e0c5c8806513d9018e1ea85b702b6018a03bc02f000613a402384df09d601c45d889f1170e2ebc1fa831d0696009c5d04065805e13ac26f806480e313940014069805e097a032c753060a0c2c5c44063805e27bc5c1824d1731017e3588d14807703b4268803a805700ac26f8002805f00bc02f8061800e015a02fc24300c2017c0168c0880c3090c016851718e6017e0498236805f00bc02f8503005a022a02fc2b7005f00bc026c4e501c100be67585191a1a00b40434021800e019200ec057003a0b34774802f0042041c02f8b7a80430184010802700990186017801d0112015a026c02f00ae00741668627000e00e402680d913bd00be015802180ae018400e82cd1dd2018c00380390272008404a802f02a6041c357805f084629c2017c02f059a189c2cb809b004a01da010c05700c200740318007007200840a986af038d00860178a3f14620a6c1a6802313bd00760318057000e00e42cb80b30ac60074270802100d202741e584db1b8901a60038597070a0ad200ec0630ac6015c03080070072165c01780a902a6007404e836f0632009456d401d800e165c01780a902a600742b180b700462b6a031c1770071018601c85970002018401281e280c3000402b80390b2e2b240308b6f06de054c0f180d91459018600080390b2e015c00380f51592050c6c38061145a2034017406180ae000456480390b2e001c07a83a680af0034042404b801a000465540399b360304032808f009600e402b80271d4e3aac0038063012a00b402680611649018e5678b7500c3064c2974057805600e601c80610362018402b803100fa01a40fc4061804a015e02b874d00c601c202bcb7300c229c201cc02300ae00a401c8193087500e601c81f880ef28cc4ef83e31461012e032808f009601dc03f802709c20e0c041407f805601de0608065011e3a9c755800700ee027c5bd811d00fe36ba04fc09f0e9a0474038409f835e2dca03bc0c100ca023c03b40399d4e3aac0038f3f0072151c0308dae811f0194003808f0335027620f8420811f0194025800707da176c380407386860f72025c065009601cc013808e8137081c51f827513f9023e0158ad50113064c041c74d16f501ee56b8acf0612277a025c0c100ca001c039804b00f636bc041802316e5020e7538eab00ff0d1c079407d88c204d203dc07d03f201a403d8b7a80fb03040328073004a012a03dc0c100ca01cc03bc02300973a9c755800700ee36bc56681930e9a00e40258b7280ef018c0308ad480c7097c74e8ea71d56135c37184b30da606e43a68377016202d43dc8efb0eca04fc04d8191031a018c235848b06020bfc1428225120624040db407380ca001c120406986ee035a032c00d017101863228edb1d4e3aac26b86e30c7e064c3578297069a00f401f887f069e19a4095814f06e601fc068846d04de0b84077405f83721d340918ede80b319043138055807e014606886b6806714542228ece801f038c5c98b8517162c9c007803304ae11140a280888067003c753402183e636ca00bc1ff00b1005639e8daa801f2e4c2ab8b8e801b003c2748001001a00541528d910aae363200ac00d002a165c00080171b02000400a85971a66003c00080150b2e37a40498215184600a45c14017801a0054007800109ca002c030801700462dbc08e80a2802f0004006800b001e13940908d91159217c468f809f023e00a4183400d801e002c274824109ca002c00a8597001e00346d08d990a1e3a9c755801700462dc42cb8da10a1e348477d802504a9005e007800b002a165c0068da109ca3664287830f0d1213a46ce84df1b2e3a9c7818687021a3bd42f2897512e60484565810f06a60b5c1e9812f0a5a0f3c0ce84f109ea10dc2bd825b03fa0b8a006c4df09ca002c00a800f001a0b3431380170046009c010811d004a348c6d78347189100865b98b7900f62dda00bc00b001e139400684df002a044400b8acd0066348a00bc017002a000409c8020809b2b6c5388347150900ce26b86e31dea039c0264021805a137c0158597018601e4136813302e6028407f82b1044221d409884070735005e028800b0002362c00b80150056008c014800b0b2e003c27484e509be00cc010825f09ae017c02a8ef50dc604440738aca8067084c06a80fd0065017e6988bfb156a04940bf8d2880a3005c007802b048500860ec85db00a21a2a00bc4df09ca13a400a8597001e0004005800d00ca01a402f80171a42365c12a8021145d005e00b82cd02ce189c50f89fd068e28fa034c59713d62dc407c816680cb36446c68557011d017e00a802d001e139426f84e900020094006859700be019400bc0370372005a032c4d71dea01941bb8a311b4e0294566406580ca209c0f48117071901966c18d9303d228c200bc23f002e28ec2ab8a3e80c336442878d8880a312e424c823a802b005400784e9016500561eb84e900a2025c00a832f0056048400084e5015901460078051012e13940064051802a014404b802b001e009c01682cd0c4e01840e182cd0c4e3bec2728547022a0de2030cdd716fa0d1c60f405b96ee09344f54051802a025c04a80e4802b13a400a404b8052312200ac04b001e005427284cd00a2) (ReplayFast.packedGroup 6 0xe2a009c001002600760068d12802700341c4802505360d340068754800b0f5405640038002044c07640018002002c06f8cf48003038426f85970122001427380130006000468d4003800a000c27580b880070084015800500260074001807d1db60004021836d0936020c5fb401d8002345a009c005000f13ac0704005800a0412001c005020a000c015800509ce004c00382231a35001e00e804b000e15947494013800600ac2ad82230085000e01884e700063a442ad8dd0800700c42738005005600cc05c80210aaa15842ae8e851d120074749802f1a3629b4009800280630014018403389d600c670585611b1500ae01580b909d60014029402b800a04840708d3d000233aa002c00b1b7e00ac002800b15a900ae01c8023004a009c067830302021542002c00b006600dc0cc803d06a600ac0978045027200c42ad804905b6023c362863d1d561a1c179803f01321adc05e81cf04ee0a1c12c86ad0d3a1d5c0de83a300ba189400240498ab606641a9856d07b2034c05e87290e5618fc313803f0d6e09a4143862f01dd00c601b819906a600f4097802b0776027405880870c82189c1ec85eb007e026407782870062196a022c0370016010e00e8cf4806f00f42b4802b009210dc01b80450086024c026845903f1013602b8d0c806f0d4c03f87f1023200da021c0e100920d4c01580450112137c0214049809200ac0058bfa80930f3c1a983d305b6012401e8ef5013e02ac0058d2e809300f41a983d305b63bd404f81d9005a357201ec03d009a0fb4024404580a2011422c85651a4501466248457075901261a9804905ae1b0c36781d4809300f402486e3009a0c0c01583cf086e028c26d8042809300f4024804d801634b2024c30300560f3c604845b09b635cc05085db1ae1011622d80d88087355422c8c04807b0d4c0cc803d00860b2401f82ff060618f431f86930e52026435b80bd00e209ac23881d1017e1cc47a085ef0b9601da021c03d06a600ac1da8043017a1ca43958ef50c4e0b5c35b830104d20112021c22b04ee06641a9804d05e6010c02480a8809b09dc1a9863d0d8a0132021c27706a6010c026c2d700930c04022c47300e5010e13b847306a61b1475580430d6d00f60cc835300560b6c04786c50c7a3aac34382f3007e026435b80bd04ee11e4143803d0087172c04487b301d21ce201ec277019a1d8c018c6a900160962015c3e5007206641a9802b05b61b1431e8eab00a900ae1f2802b00720d4c01883b507a60f341fb803d0c620b5a01ec03d06a6066418080430e5602f4022863f0d261adc12481f4808b01d401f40438332016201ec3530332155404f8159013900e600580338042371a015c02b0066088c010800b1b9500ae01982d10056038426f8163007100ae1f2803d06a600cc111802100861a4c77a811b03b6035c0158a5e80870ca451e403d86a6066405283050d8a0b24755805080670f9403c80311a3a00cc6868049001633da019c3e5069a02ac0108d1919ee083c31383288063032401083b50b8200c419780bb069a111436e8725007a002c00e896b011600cc08183d308360bfc1e783cd07ee1264032846506ea119c1ee870d0cd61854308806312cd00f6018834d01761b7475d81db0dca189c010803d04ae0b1413a80b30366002c6de8cf30e6a326201ec5c1001600846728d29009a0382018c3b50062095c021819906a61adc349868d0c7e3bd4392803d007e167416b82db017a01c41d08473060217940ee83dd0dee1d5c05f40438062095c2e080210016007467980e10446372c2ae8045013606cc39a8dbd06060992018c0210062002c694403180160d4c2e080c90062348c02680e1190233940cf8813025e287c69683ed0086030c2248542809b0d4c0068ce50446020404484df1a4d008600580db0b2e00840268cf481c727f40ab8c4881b7036c06fc00b01bb007469540db8242038406840d988b2357a06bce81014a29aa06ac1bf0382098a05ac01d19d9024e03e8edb033e0d4c058812b0aee021a046c2190436098a041c0251565019603282f080df00940854019803201ba00fc01f011901e6049801c80c30034686403b8ab202d201cc59700f1006e1c584d90035008600680391901006e030804d00360b9c01d8cf480370134271801b00c2020c0058ced02d233c200dc04d0042020c00680070e22006a041c08319dd0086010804d01a3002c67a401b801a006a062c0690d9e055c723403b807603141be40cb87aa02da062c59709ca03b201dc08309ca00ea041c08309ca31f2041c4e319f2025c681802d0f4234341e98ce90106032c0128aac810707ec2708d1a80cb3b0c032403587aa1564041402f832a00d4185859102e90076017801c807300bc01c40c1805e07aa05bc02f049902d601782e8816700bc1a740b1805e043a056c02f10bd02ae0178334815300bc16040a3805e21fa050c02f0395027e0178200813b00bc79f409b805e3ab2047c02f0f5d022e0178ebe811300bc2a94087805e0c42041c02f06b901fe0178ec680fb00bc3224077805e3a9a038c02f0a610196017833a80c700bc296405b805e0612007c00309d2011c5e584df00ee018c00783d5005e025c02d400f805e000c2748bcb09be13ac0388b6f17222e245c5815d03763aac0d9800f14e602645ae400f8006))) (q (q (ReplayFast.packedGroup 4 0x7c3278c18803f27f460f8c2102e200ec048401d800236946d6801f09d236ac1ea8231016e03dc048400f801e137c00b8021005613a400d8a311b4a032c6d5401b80fa3aec00a80c115a62b4432789de802b000404886ab0e7a01ea007c4df002e003c01081a7006601f43558ebb000a13a400a8ad6801f137c00b8001004a13a40118147034e052c3d1806b01e2003c03480fb0d9e00c4048809501c5005e0008017004a211200bc001005206cc01580170122004401080771d56006c020802d07860304585401b8002006c1f24017805206cc26f801d03be13a400b816104050076102800b000236cc00e8ace802f00040d980d5002e01f475d81e1005e0104182802d006a0b5a014c00109be00240d3802100fa3aec019809103c200bc0208305005a0b5c0148035818a0c72019c001034e051c0a5803102be023410284e9014d00c606380af065900be0008a650466298a015c16300cd008600084e900d500761f28353033203ac04c401b80b636cc0cc8ace802f00041f2801b002e011c13c8018803700041618db280270f9400980b5000202140068365002702140158001010a0034009805f003a0004006801a803b021400e800d004201bc01a84e91a350086000802101090076000801c80270214009802b80c200b40008021801a) (ReplayFast.packedGroup 2 0x261f2802100ee3aac0d080990345000e1f280090022000c0d986ab03460a740d0400f87ca137c00b800f0012004410f81b308be1aac00a8da7053a013c566401580020f9426f801709d20074012801500361b1400c86d700d900761d581a0801f137c00b800f004a0074274800100d601f475d80951836)) (q (ReplayFast.packedGroup 1 0xc042800d000e344c1f28003000e025c0214003820a021400984e5002e025c26f8017001e009c0168003004200240d981a700661aac00284e90ed9) (ReplayFast.packedGroup 0 0xb01ba034407081210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26045 : (runProg 6 (evenMask 217) (s26045,get4 s26045 0) p26045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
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
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h74 h75 h85 h89 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s26045 := ⟨⟨⟨⟨⟨⟨Z141,Z5312,Z141,Z141⟩,⟨(R Z1333 u10 10),Z6784,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2218,(R Z7426 u85 85),Z2218,Z2218⟩,⟨Z3234,Z7754,Z3234,Z3234⟩⟩,⟨⟨Z379,Z5733,Z379,Z379⟩,⟨(R u96 Z1558 96),Z6932,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩,⟨⟨Z738,(R Z6057 u89 89),Z738,Z738⟩,⟨Z1820,Z7013,Z1820,Z1820⟩,⟨(R u114 Z2669 114),Z7594,(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3741⟩,⟨⟨Z1044,(R Z6516 u89 89),Z1044,Z1044⟩,⟨Z2010,(R Z7127 u89 89),Z2010,Z2010⟩,⟨Z2984,(R Z7688 u89 89),Z2984,Z2984⟩,Z4816⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5417,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1408 u89 89),(R Z6820 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7442 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3320,Z7776,Z3320,Z3320⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5785,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1605 96),Z6952,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z7522,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3561⟩,⟨⟨Z883,Z6144,Z883,Z883⟩,⟨Z1863,Z7068,Z1863,Z1863⟩,⟨Z2743,(R (R Z7634 u85 85) u89 89),Z2743,Z2743⟩,Z3794⟩,⟨⟨Z1119,Z6578,Z1119,Z1119⟩,⟨(R u48 Z2048 48),Z7145,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z7704 u89 89),Z3044,Z3044⟩,Z5053⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5505,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u96 Z1456 96),Z6839,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,Z7459,Z2313,Z2313⟩,⟨Z3380,Z7796,Z3380,Z3380⟩⟩,⟨⟨(R Z591 u10 10),Z5837,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1651 96),(R Z6977 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z7540,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6328,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1912 69),Z7088,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R Z2784 u117 117),(R Z7650 u85 85),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3847⟩,⟨⟨Z1191,Z6643,Z1191,Z1191⟩,⟨Z2095,Z7162,Z2095,Z2095⟩,⟨Z3105,(R Z7720 u89 89),Z3105,Z3105⟩,Z5184⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5649,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6862,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2343,Z7476,Z2343,Z2343⟩,⟨Z3455,Z7815,Z3455,Z3455⟩⟩,⟨⟨(R u69 Z652 69),Z5930,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u114 Z1752 114),Z6994,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 (R u113 Z2553 113) 114),(R (R Z7563 u55 55) u119 119),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3665⟩,⟨⟨Z1017,Z6440,Z1017,Z1017⟩,⟨Z1960,(R Z7110 u85 85),Z1960,Z1960⟩,⟨(R u49 Z2908 49),(R Z7667 u85 85),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3870⟩,⟨⟨(R u96 Z1232 96),Z6722,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,Z7405,Z2164,Z2164⟩,⟨(R (R Z3157 u117 117) u121 121),Z7736,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨Z161,Z5368,Z161,Z161⟩,⟨(R Z1355 u89 89),Z6788,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2229,(R (R (R Z7430 u55 55) u85 85) u119 119),Z2229,Z2229⟩,⟨(R Z3261 u119 119),(R (R Z7763 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z398,Z5746,Z398,Z398⟩,⟨(R u32 Z1575 32),Z6937,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R Z7506 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3514,(R (R Z7843 u55 55) u119 119),Z3514,Z3514⟩⟩,⟨⟨(R Z747 u11 11),Z6080,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1826,Z7017,Z1826,Z1826⟩,⟨Z2673,(R (R Z7601 u55 55) u119 119),Z2673,Z2673⟩,Z3760⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6534,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z2026 u119 119),Z7131,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u114 Z2990 114),(R Z7692 u89 89),(R u114 Z2990 114),(R u114 Z2990 114)⟩,Z4863⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5454,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1420 32),(R Z6824 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z7447,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,Z7781,Z3331,Z3331⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5798,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1628 32),(R Z6960 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R (R Z7527 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6151,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1868,Z7073,Z1868,Z1868⟩,⟨Z2750,(R (R Z7638 u85 85) u89 89),Z2750,Z2750⟩,Z3816⟩,⟨⟨(R Z1143 u85 85),Z6592,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2065 112),Z7149,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7708 u55 55) u89 89) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5062⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5531,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1474,Z6845,Z1474,Z1474⟩,⟨Z2326,(R (R Z7464 u55 55) u119 119),Z2326,Z2326⟩,⟨Z3394,Z7800,Z3394,Z3394⟩⟩,⟨⟨Z618,Z5862,Z618,Z618⟩,⟨(R u96 Z1655 96),(R Z6982 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z7544,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3639⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6340,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1929,Z7092,Z1929,Z1929⟩,⟨(R Z2864 u55 55),(R Z7654 u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3852⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6664,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2104 u33 33),Z7166,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3111,(R Z7724 u89 89),Z3111,Z3111⟩,Z5191⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5661,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1522 32),Z6866,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z7480,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3465,(R (R Z7819 u55 55) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R Z667 u73 73),Z5972,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1770,Z6998,Z1770,Z1770⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z7569 u85 85),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3677⟩,⟨⟨Z1022,(R Z6476 u85 85),Z1022,Z1022⟩,⟨Z1973,(R (R (R Z7114 u55 55) u85 85) u119 119),Z1973,Z1973⟩,⟨Z2946,(R Z7671 u85 85),Z2946,Z2946⟩,Z3876⟩,⟨⟨(R u9 Z1257 9),Z6734,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2170,Z7409,Z2170,Z2170⟩,⟨Z3175,Z7740,Z3175,Z3175⟩,Z5272⟩⟩⟩,⟨⟨⟨⟨Z184,Z5387,Z184,Z184⟩,⟨Z1369,Z6798,Z1369,Z1369⟩,⟨(R u75 Z2235 75),(R Z7434 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7767,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z405,Z5751,Z405,Z405⟩,⟨(R u32 Z1579 32),(R (R Z6942 u55 55) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R Z7512 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3521,(R (R Z7849 u55 55) u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6092,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1844,Z7025,Z1844,Z1844⟩,⟨(R u49 Z2687 49),Z7611,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3764⟩,⟨⟨Z1100,Z6548,Z1100,Z1100⟩,⟨Z2030,Z7135,Z2030,Z2030⟩,⟨Z3002,(R Z7696 u89 89),Z3002,Z3002⟩,Z4902⟩⟩,⟨⟨⟨Z247,Z5464,Z247,Z247⟩,⟨(R u32 Z1431 32),(R Z6831 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z7451,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R (R Z7787 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u75 Z557 75),Z5811,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1643 96),Z6966,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z7532,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩,⟨⟨(R u114 Z922 114),Z6162,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1873,Z7077,Z1873,Z1873⟩,⟨(R Z2757 u50 50),(R (R Z7642 u85 85) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3827⟩,⟨⟨Z1147,Z6620,Z1147,Z1147⟩,⟨(R u112 Z2076 112),Z7153,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3060,(R Z7712 u89 89),Z3060,Z3060⟩,Z5117⟩⟩,⟨⟨⟨Z289,Z5563,Z289,Z289⟩,⟨Z1483,Z6851,Z1483,Z1483⟩,⟨Z2333,Z7468,Z2333,Z2333⟩,⟨Z3433,Z7805,Z3433,Z3433⟩⟩,⟨⟨(R u9 Z624 9),Z5867,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1712,(R Z6986 u89 89),Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3645⟩,⟨⟨Z991,(R Z6359 u89 89),Z991,Z991⟩,⟨Z1934,Z7098,Z1934,Z1934⟩,⟨(R Z2891 u119 119),(R Z7659 u85 85),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3859⟩,⟨⟨(R u32 Z1210 32),(R (R Z6692 u55 55) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7172,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3117,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3117,Z3117⟩,Z5213⟩⟩,⟨⟨⟨Z353,Z5700,Z353,Z353⟩,⟨(R u32 Z1532 32),(R Z6890 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R (R Z7484 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,(R (R Z7823 u55 55) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z695,Z6004,Z695,Z695⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7003,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z7582 u89 89),Z2645,Z2645⟩,Z3707⟩,⟨⟨Z1027,(R Z6492 u85 85),Z1027,Z1027⟩,⟨Z1977,(R Z7119 u89 89),Z1977,Z1977⟩,⟨Z2958,(R Z7676 u85 85),Z2958,Z2958⟩,Z3880⟩,⟨⟨(R u9 Z1270 9),Z6741,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u74 Z2180 74),Z7416,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3182,Z7745,Z3182,Z3182⟩,Z5293⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5411,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u75 Z1394 75),Z6809,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),(R Z7438 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7771,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z497 74),Z5760,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1601 96),(R Z6948 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R Z7517 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6116,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,(R (R Z7031 u55 55) u119 119),Z1852,Z1852⟩,⟨(R u49 Z2700 49),Z7625,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3771⟩,⟨⟨Z1105,(R (R Z6556 u55 55) u119 119),Z1105,Z1105⟩,⟨(R u48 Z2041 48),Z7139,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3025 u51 51),(R Z7700 u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4957⟩⟩,⟨⟨⟨Z267,Z5478,Z267,Z267⟩,⟨(R u96 Z1445 96),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2300,Z7455,Z2300,Z2300⟩,⟨Z3359,(R (R Z7791 u55 55) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5815,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),(R Z6973 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z7536,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩,⟨⟨Z936,Z6312,Z936,Z936⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7084 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2775,(R Z7646 u85 85),Z2775,Z2775⟩,Z3831⟩,⟨⟨Z1160,Z6636,Z1160,Z1160⟩,⟨Z2086,Z7158,Z2086,Z2086⟩,⟨Z3099,(R Z7716 u89 89),Z3099,Z3099⟩,Z5147⟩⟩,⟨⟨⟨Z308,Z5614,Z308,Z308⟩,⟨Z1489,Z6858,Z1489,Z1489⟩,⟨Z2339,Z7472,Z2339,Z2339⟩,⟨Z3439,Z7810,Z3439,Z3439⟩⟩,⟨⟨(R u9 Z631 9),Z5871,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6990 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R (R Z7557 u55 55) u119 119),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3658⟩,⟨⟨Z1005,Z6384,Z1005,Z1005⟩,⟨Z1951,Z7106,Z1951,Z1951⟩,⟨(R u49 Z2901 49),(R (R (R Z7663 u55 55) u85 85) u119 119),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3863⟩,⟨⟨(R u32 Z1218 32),Z6713,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,Z7401,Z2153,Z2153⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7732 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5237⟩⟩,⟨⟨⟨Z359,Z5712,Z359,Z359⟩,⟨(R u96 Z1548 96),Z6894,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z7488,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3498,(R (R Z7829 u55 55) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u74 Z704 74),Z6020,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7007,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7588,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3715⟩,⟨⟨Z1038,(R Z6511 u89 89),Z1038,Z1038⟩,⟨Z1992,(R Z7123 u89 89),Z1992,Z1992⟩,⟨(R Z2967 u50 50),(R Z7681 u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3886⟩,⟨⟨Z1312,Z6779,Z1312,Z1312⟩,⟨Z2203,Z7420,Z2203,Z2203⟩,⟨Z3207,(R (R Z7750 u55 55) u119 119),Z3207,Z3207⟩,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5320,Z158,Z158⟩,⟨(R u74 Z1347 74),Z6785,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u75 Z2219 75),(R Z7427 u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3235 u55 55),(R (R Z7755 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z380,Z5743,Z380,Z380⟩,⟨(R u96 Z1559 96),(R Z6934 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7502 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3506,Z7836,Z3506,Z3506⟩⟩,⟨⟨Z739,(R Z6059 u89 89),Z739,Z739⟩,⟨Z1821,Z7014,Z1821,Z1821⟩,⟨(R u114 Z2670 114),Z7598,(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3756⟩,⟨⟨Z1051,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1051,Z1051⟩,⟨Z2014,Z7128,Z2014,Z2014⟩,⟨Z2985,(R Z7689 u89 89),Z2985,Z2985⟩,Z4848⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5434,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1414 32),(R Z6821 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z7444,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3322,Z7777,Z3322,Z3322⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5786,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1606 96),Z6953,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z7523,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3564⟩,⟨⟨Z894,Z6146,Z894,Z894⟩,⟨Z1865,(R Z7070 u85 85),Z1865,Z1865⟩,⟨Z2744,(R (R Z7635 u85 85) u89 89),Z2744,Z2744⟩,Z3799⟩,⟨⟨Z1121,Z6584,Z1121,Z1121⟩,⟨(R u48 Z2050 48),Z7146,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7705 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5055⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5506,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z1457 96),Z6841,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,Z7460,Z2314,Z2314⟩,⟨Z3384,Z7797,Z3384,Z3384⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5849,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1652 96),(R (R (R Z6978 u55 55) u85 85) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7541,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3633⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6329,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7089,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2840,(R Z7651 u85 85),Z2840,Z2840⟩,Z3848⟩,⟨⟨(R Z1195 u85 85),Z6644,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u9 Z2096 9),(R (R Z7163 u55 55) u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3107,(R Z7721 u89 89),Z3107,Z3107⟩,Z5185⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5651,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6863,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2344,Z7477,Z2344,Z2344⟩,⟨Z3456,Z7816,Z3456,Z3456⟩⟩,⟨⟨(R u69 Z653 69),Z5934,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u114 Z1755 114),Z6995,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7564,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3668⟩,⟨⟨Z1018,(R (R Z6452 u85 85) u89 89),Z1018,Z1018⟩,⟨Z1963,(R Z7111 u85 85),Z1963,Z1963⟩,⟨(R u49 Z2910 49),(R Z7668 u85 85),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3873⟩,⟨⟨(R u96 Z1235 96),Z6723,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2166 74),Z7406,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3158,(R (R Z7737 u55 55) u119 119),Z3158,Z3158⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5371,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1360,(R (R Z6789 u55 55) u119 119),Z1360,Z1360⟩,⟨(R u75 Z2230 75),(R Z7431 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3262 u119 119),(R (R Z7764 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z401,Z5748,Z401,Z401⟩,⟨(R u32 Z1576 32),Z6938,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z7507 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3515,(R (R Z7845 u55 55) u119 119),Z3515,Z3515⟩⟩,⟨⟨(R Z749 u11 11),Z6084,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1828,(R (R Z7018 u55 55) u119 119),Z1828,Z1828⟩,⟨Z2674,Z7607,Z2674,Z2674⟩,Z3761⟩,⟨⟨Z1095,Z6540,Z1095,Z1095⟩,⟨(R Z2027 u119 119),Z7132,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u114 Z2992 114),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u114 Z2992 114),(R u114 Z2992 114)⟩,Z4867⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5455,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1425 32),(R Z6828 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z7448,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,Z7782,Z3333,Z3333⟩⟩,⟨⟨(R u75 Z544 75),Z5801,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1629 32),Z6961,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),Z7528,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3591⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6152,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1869,Z7074,Z1869,Z1869⟩,⟨Z2754,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z2754,Z2754⟩,Z3817⟩,⟨⟨(R Z1144 u85 85),Z6607,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2070 112),Z7150,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7709 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5068⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5537,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1479,Z6846,Z1479,Z1479⟩,⟨Z2327,Z7465,Z2327,Z2327⟩,⟨Z3395,Z7801,Z3395,Z3395⟩⟩,⟨⟨(R u9 Z619 9),Z5864,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1656 96),(R Z6983 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),Z7545,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3641⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6348,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1930,Z7093,Z1930,Z1930⟩,⟨(R Z2865 u55 55),(R Z7655 u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3854⟩,⟨⟨(R Z1199 u119 119),(R (R Z6676 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2110,(R (R Z7167 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3112,(R Z7725 u89 89),Z3112,Z3112⟩,Z5192⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5671,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1523 32),Z6872,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z7481,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3467,Z7820,Z3467,Z3467⟩⟩,⟨⟨Z671,Z5990,Z671,Z671⟩,⟨(R (R Z1787 u3 3) u33 33),Z7000,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u114 (R u113 Z2558 113) 114),(R (R (R Z7574 u55 55) u85 85) u119 119),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3686⟩,⟨⟨Z1023,(R (R (R Z6477 u55 55) u85 85) u119 119),Z1023,Z1023⟩,⟨Z1974,(R Z7115 u85 85),Z1974,Z1974⟩,⟨Z2950,(R Z7672 u85 85),Z2950,Z2950⟩,Z3877⟩,⟨⟨(R u9 Z1260 9),(R Z6737 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u74 Z2171 74),Z7410,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3176,Z7741,Z3176,Z3176⟩,Z5280⟩⟩⟩,⟨⟨⟨⟨Z185,Z5388,Z185,Z185⟩,⟨Z1373,Z6799,Z1373,Z1373⟩,⟨(R u48 Z2243 48),(R Z7435 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7768,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5752,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1580 32),Z6943,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7513 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,(R (R Z7850 u55 55) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6096,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1845,Z7028,Z1845,Z1845⟩,⟨(R u49 Z2688 49),(R (R Z7614 u55 55) u119 119),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3765⟩,⟨⟨Z1101,Z6552,Z1101,Z1101⟩,⟨(R u48 Z2032 48),Z7136,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R Z7697 u89 89),Z3009,Z3009⟩,Z4903⟩⟩,⟨⟨⟨Z261,Z5472,Z261,Z261⟩,⟨(R u32 Z1432 32),(R Z6832 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),Z7452,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,Z7788,Z3351,Z3351⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5812,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),(R (R Z6967 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z7533,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨(R u114 Z924 114),Z6164,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1874,(R (R Z7078 u55 55) u119 119),Z1874,Z1874⟩,⟨(R Z2759 u50 50),(R Z7643 u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3828⟩,⟨⟨Z1148,Z6632,Z1148,Z1148⟩,⟨Z2079,(R (R Z7154 u55 55) u119 119),Z2079,Z2079⟩,⟨Z3061,(R Z7713 u89 89),Z3061,Z3061⟩,Z5137⟩⟩,⟨⟨⟨Z293,Z5586,Z293,Z293⟩,⟨Z1484,(R (R Z6852 u55 55) u119 119),Z1484,Z1484⟩,⟨Z2334,Z7469,Z2334,Z2334⟩,⟨Z3434,Z7807,Z3434,Z3434⟩⟩,⟨⟨(R u9 Z625 9),Z5868,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1723,(R Z6987 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2487 112),Z7549,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3649⟩,⟨⟨Z992,Z6362,Z992,Z992⟩,⟨Z1943,Z7100,Z1943,Z1943⟩,⟨Z2892,(R Z7660 u85 85),Z2892,Z2892⟩,Z3860⟩,⟨⟨(R u32 Z1212 32),(R (R Z6696 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,Z7398,Z2136,Z2136⟩,⟨Z3121,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3121,Z3121⟩,Z5217⟩⟩,⟨⟨⟨Z354,Z5704,Z354,Z354⟩,⟨(R u32 Z1533 32),Z6891,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R (R Z7485 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,Z7824,Z3493,Z3493⟩⟩,⟨⟨(R Z697 u10 10),Z6006,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1796,Z7004,Z1796,Z1796⟩,⟨Z2646,(R Z7583 u89 89),Z2646,Z2646⟩,Z3708⟩,⟨⟨Z1029,(R Z6497 u89 89),Z1029,Z1029⟩,⟨Z1978,(R Z7120 u89 89),Z1978,Z1978⟩,⟨Z2959,(R Z7677 u85 85),Z2959,Z2959⟩,Z3881⟩,⟨⟨(R u9 Z1273 9),Z6742,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u74 Z2182 74),Z7417,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3184,Z7746,Z3184,Z3184⟩,Z5298⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5413,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u75 Z1403 75),Z6810,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2253 48),(R Z7439 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7773,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z498 74),Z5767,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1602 96),Z6949,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7518 u55 55) u89 89) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3536⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6124 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1854,(R (R Z7032 u55 55) u119 119),Z1854,Z1854⟩,⟨Z2734,(R (R Z7627 u55 55) u119 119),Z2734,Z2734⟩,Z3773⟩,⟨⟨Z1107,Z6560,Z1107,Z1107⟩,⟨(R u48 Z2044 48),Z7140,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3031,Z3031⟩,Z5001⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5479,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),(R Z6836 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,Z7456,Z2306,Z2306⟩,⟨Z3372,(R (R Z7793 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z565,Z5816,Z565,Z565⟩,⟨(R u96 Z1648 96),(R Z6974 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z7537,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩,⟨⟨Z941,Z6316,Z941,Z941⟩,⟨(R (R Z1897 u5 5) u33 33),Z7085,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2776,(R Z7647 u85 85),Z2776,Z2776⟩,Z3832⟩,⟨⟨(R Z1172 u55 55),(R (R Z6638 u55 55) u119 119),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2089,(R (R Z7159 u55 55) u119 119),Z2089,Z2089⟩,⟨Z3101,(R Z7717 u89 89),Z3101,Z3101⟩,Z5160⟩⟩,⟨⟨⟨Z309,Z5621,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6859 u55 55) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2340,Z7473,Z2340,Z2340⟩,⟨Z3451,Z7811,Z3451,Z3451⟩⟩,⟨⟨Z634,Z5872,Z634,Z634⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6991 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z7558,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3660⟩,⟨⟨Z1014,(R (R Z6388 u55 55) u119 119),Z1014,Z1014⟩,⟨Z1953,(R (R Z7107 u85 85) u89 89),Z1953,Z1953⟩,⟨(R u49 Z2902 49),(R Z7664 u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3866⟩,⟨⟨(R u32 Z1219 32),Z6716,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2158 u10 10),Z7402,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7733,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5242⟩⟩,⟨⟨⟨Z360,Z5720,Z360,Z360⟩,⟨(R u96 Z1549 96),Z6895,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),(R Z7490 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3500,Z7830,Z3500,Z3500⟩⟩,⟨⟨(R u74 Z714 74),Z6024,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7009,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7589,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3716⟩,⟨⟨Z1039,(R Z6512 u89 89),Z1039,Z1039⟩,⟨Z1995,(R (R (R Z7124 u55 55) u89 89) u119 119),Z1995,Z1995⟩,⟨(R Z2968 u50 50),(R (R (R Z7684 u55 55) u85 85) u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z4774⟩,⟨⟨Z1316,Z6780,Z1316,Z1316⟩,⟨(R Z2211 u11 11),(R (R Z7423 u85 85) u89 89),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3208,Z7751,Z3208,Z3208⟩,Z5306⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5332,Z159,Z159⟩,⟨(R u74 Z1350 74),Z6786,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u75 Z2224 75),(R Z7428 u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3236 u55 55),Z7757,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z386,Z5744,Z386,Z386⟩,⟨(R u32 Z1573 32),(R Z6935 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z7503 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R (R Z7837 u55 55) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z740,Z6064,Z740,Z740⟩,⟨Z1822,Z7015,Z1822,Z1822⟩,⟨Z2671,Z7599,Z2671,Z2671⟩,Z3758⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z6520 u55 55) u89 89) u119 119),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2016,Z7129,Z2016,Z2016⟩,⟨(R u114 Z2986 114),(R Z7690 u89 89),(R u114 Z2986 114),(R u114 Z2986 114)⟩,Z4854⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5445,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1418 32),(R Z6822 u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),Z7445,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R (R Z7778 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5787,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1607 96),Z6954,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),Z7524,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3566⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6148,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1866,(R Z7071 u89 89),Z1866,Z1866⟩,⟨Z2748,(R (R Z7636 u85 85) u89 89),Z2748,Z2748⟩,Z3810⟩,⟨⟨Z1140,(R (R Z6586 u55 55) u119 119),Z1140,Z1140⟩,⟨(R u112 Z2061 112),Z7147,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7706 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5056⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5507,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1458 96),Z6843,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,Z7461,Z2315,Z2315⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5852,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1653 96),(R Z6979 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R (R Z7542 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3635⟩,⟨⟨Z967,(R (R Z6334 u55 55) u119 119),Z967,Z967⟩,⟨Z1924,Z7090,Z1924,Z1924⟩,⟨Z2852,(R Z7652 u85 85),Z2852,Z2852⟩,Z3849⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6656,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u9 Z2099 9),Z7164,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3108,(R Z7722 u89 89),Z3108,Z3108⟩,Z5186⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5652,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1520 32),Z6864,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,Z7478,Z2345,Z2345⟩,⟨Z3458,Z7817,Z3458,Z3458⟩⟩,⟨⟨(R u69 Z658 69),Z5942,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6996,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u114 (R u113 Z2555 113) 114),(R (R Z7567 u85 85) u89 89),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3670⟩,⟨⟨Z1019,(R Z6456 u85 85),Z1019,Z1019⟩,⟨Z1971,(R Z7112 u85 85),Z1971,Z1971⟩,⟨(R u49 Z2911 49),(R (R (R Z7669 u55 55) u85 85) u119 119),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3874⟩,⟨⟨(R u96 Z1244 96),Z6724,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,(R (R Z7407 u55 55) u119 119),Z2167,Z2167⟩,⟨Z3163,Z7738,Z3163,Z3163⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5372,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1362,Z6790,Z1362,Z1362⟩,⟨(R u75 Z2231 75),(R Z7432 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3264,(R (R Z7765 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z403,Z5749,Z403,Z403⟩,⟨(R u32 Z1577 32),Z6939,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z7508 u55 55) u85 85) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3517,Z7847,Z3517,Z3517⟩⟩,⟨⟨Z774,(R (R Z6088 u55 55) u119 119),Z774,Z774⟩,⟨Z1834,Z7019,Z1834,Z1834⟩,⟨(R Z2679 u115 115),(R (R Z7608 u55 55) u119 119),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3762⟩,⟨⟨Z1096,Z6545,Z1096,Z1096⟩,⟨(R Z2028 u119 119),(R (R Z7133 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2995 u121 121),(R Z7694 u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4875⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5456,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1426 32),(R Z6829 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z7449 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R (R Z7783 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u75 Z545 75),Z5807,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1636 32),Z6962,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),Z7530,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3594⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R (R Z6156 u55 55) u119 119),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1870,Z7075,Z1870,Z1870⟩,⟨(R Z2755 u50 50),(R (R Z7640 u85 85) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3823⟩,⟨⟨(R Z1145 u85 85),Z6608,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2071 112),Z7151,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z7710 u89 89),Z3052,Z3052⟩,Z5072⟩⟩,⟨⟨⟨Z287,Z5543,Z287,Z287⟩,⟨Z1480,Z6848,Z1480,Z1480⟩,⟨Z2328,Z7466,Z2328,Z2328⟩,⟨Z3397,Z7802,Z3397,Z3397⟩⟩,⟨⟨Z621,Z5865,Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z6984 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),Z7546,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3642⟩,⟨⟨Z989,(R Z6356 u85 85),Z989,Z989⟩,⟨Z1931,Z7094,Z1931,Z1931⟩,⟨Z2866,(R (R (R Z7656 u55 55) u85 85) u119 119),Z2866,Z2866⟩,Z3855⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6680,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7170,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3114,(R Z7726 u89 89),Z3114,Z3114⟩,Z5203⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5679,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1530 32),(R (R Z6878 u55 55) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),Z7482,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,Z7821,Z3488,Z3488⟩⟩,⟨⟨Z679,Z5992,Z679,Z679⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7001,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u114 Z2574 114),(R Z7578 u89 89),(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3703⟩,⟨⟨Z1024,(R (R (R Z6480 u55 55) u85 85) u119 119),Z1024,Z1024⟩,⟨Z1975,(R Z7117 u85 85),Z1975,Z1975⟩,⟨Z2952,(R Z7673 u85 85),Z2952,Z2952⟩,Z3878⟩,⟨⟨(R u9 Z1264 9),Z6738,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u74 Z2172 74),Z7413,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3180,Z7742,Z3180,Z3180⟩,Z5284⟩⟩⟩,⟨⟨⟨⟨Z186,Z5389,Z186,Z186⟩,⟨Z1375,(R (R Z6802 u55 55) u119 119),Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z7436 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7769,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5757,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1582 32),Z6945,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R Z7515 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3525,(R (R Z7851 u55 55) u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6112,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1847,Z7029,Z1847,Z1847⟩,⟨(R u49 Z2698 49),Z7617,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3767⟩,⟨⟨Z1102,(R (R Z6553 u55 55) u119 119),Z1102,Z1102⟩,⟨(R u48 Z2038 48),Z7137,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3020 u51 51),(R Z7698 u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4916⟩⟩,⟨⟨⟨Z262,Z5474,Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z6833 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z7453,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,Z7789,Z3352,Z3352⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5813,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),(R (R Z6971 u85 85) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7534,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨(R u114 Z927 114),(R Z6304 u85 85),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1885,Z7079,Z1885,Z1885⟩,⟨(R u114 Z2771 114),(R Z7644 u85 85),(R u114 Z2771 114),(R u114 Z2771 114)⟩,Z3829⟩,⟨⟨Z1149,Z6633,Z1149,Z1149⟩,⟨Z2083,Z7155,Z2083,Z2083⟩,⟨Z3075,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3075,Z3075⟩,Z5143⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5597,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1485,Z6856,Z1485,Z1485⟩,⟨Z2335,(R (R Z7470 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3436,(R (R Z7808 u55 55) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z628,Z5869,Z628,Z628⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u49 Z2499 49),(R (R Z7553 u55 55) u119 119),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3651⟩,⟨⟨Z993,Z6364,Z993,Z993⟩,⟨Z1948,(R (R Z7103 u55 55) u119 119),Z1948,Z1948⟩,⟨(R u49 Z2895 49),(R Z7661 u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩,⟨⟨(R u32 Z1215 32),(R (R Z6700 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R Z7399 u85 85),Z2144,Z2144⟩,⟨Z3126,(R Z7730 u89 89),Z3126,Z3126⟩,Z5225⟩⟩,⟨⟨⟨Z356,Z5706,Z356,Z356⟩,⟨(R u32 Z1534 32),Z6892,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),Z7486,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,Z7826,Z3495,Z3495⟩⟩,⟨⟨(R u74 Z702 74),Z6008,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7005 u55 55) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2647,(R (R (R Z7584 u55 55) u89 89) u119 119),Z2647,Z2647⟩,Z3710⟩,⟨⟨Z1035,(R Z6499 u89 89),Z1035,Z1035⟩,⟨Z1988,(R Z7121 u89 89),Z1988,Z1988⟩,⟨Z2962,(R (R (R Z7678 u55 55) u85 85) u119 119),Z2962,Z2962⟩,Z3882⟩,⟨⟨(R Z1276 u17 17),Z6743,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2183,Z7418,Z2183,Z2183⟩,⟨Z3189,Z7747,Z3189,Z3189⟩,Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5414,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u75 Z1405 75),Z6811,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2254 48),(R (R (R Z7440 u55 55) u89 89) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7774,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z501 74),Z5773,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1603 96),Z6950,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),(R Z7519 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6130,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,Z7034,Z1857,Z1857⟩,⟨Z2736,(R (R Z7629 u55 55) u119 119),Z2736,Z2736⟩,Z3774⟩,⟨⟨Z1111,Z6573,Z1111,Z1111⟩,⟨(R u48 Z2045 48),(R (R Z7141 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z7702 u89 89),Z3032,Z3032⟩,Z5007⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5480,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R Z6837 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,(R (R Z7457 u55 55) u119 119),Z2311,Z2311⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5834,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1649 96),(R Z6975 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7538,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6321,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u69 Z1901 69),Z7086,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u114 Z2777 114),(R (R (R Z7648 u55 55) u85 85) u119 119),(R u114 Z2777 114),(R u114 Z2777 114)⟩,Z3842⟩,⟨⟨(R Z1173 u55 55),(R (R Z6640 u55 55) u119 119),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u9 Z2090 9),Z7160,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3103,(R Z7718 u89 89),Z3103,Z3103⟩,Z5164⟩⟩,⟨⟨⟨Z310,Z5622,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),Z6860,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2341,Z7474,Z2341,Z2341⟩,⟨Z3452,(R (R Z7812 u55 55) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u9 Z637 9),Z5879,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1749,Z6992,Z1749,Z1749⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7560,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3661⟩,⟨⟨Z1015,Z6392,Z1015,Z1015⟩,⟨Z1957,(R Z7108 u85 85),Z1957,Z1957⟩,⟨(R u49 Z2904 49),(R Z7665 u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3868⟩,⟨⟨(R u32 Z1221 32),(R Z6719 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),Z7403,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3155 u117 117),Z7734,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5253⟩⟩,⟨⟨⟨Z377,Z5724,Z377,Z377⟩,⟨(R u96 Z1556 96),Z6896,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z7492,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3501,Z7831,Z3501,Z3501⟩⟩,⟨⟨(R u74 Z715 74),Z6032,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1818,Z7010,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),Z7590,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3719⟩,⟨⟨Z1040,(R Z6513 u89 89),Z1040,Z1040⟩,⟨(R Z2002 u55 55),(R Z7125 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2970 u50 50),(R Z7686 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z4779⟩,⟨⟨(R Z1328 u10 10),(R Z6782 u89 89),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2212 u11 11),(R Z7424 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3210,Z7752,Z3210,Z3210⟩,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5362,Z160,Z160⟩,⟨(R u74 Z1353 74),Z6787,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u75 Z2228 75),(R Z7429 u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3249,(R (R Z7759 u55 55) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z392,Z5745,Z392,Z392⟩,⟨(R u32 Z1574 32),Z6936,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z7505 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,Z7842,Z3512,Z3512⟩⟩,⟨⟨(R Z746 u11 11),Z6076,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1824,Z7016,Z1824,Z1824⟩,⟨Z2672,Z7600,Z2672,Z2672⟩,Z3759⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6532 u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2025,Z7130,Z2025,Z2025⟩,⟨Z2988,(R Z7691 u89 89),Z2988,Z2988⟩,Z4860⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5453,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1419 32),(R Z6823 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7446,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,Z7779,Z3328,Z3328⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5788,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),(R (R Z6955 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z7526,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3568⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6149,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1867,Z7072,Z1867,Z1867⟩,⟨Z2749,(R (R Z7637 u85 85) u89 89),Z2749,Z2749⟩,Z3813⟩,⟨⟨(R Z1142 u85 85),(R (R Z6588 u55 55) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3048 u121 121),(R Z7707 u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5058⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5508,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1466,(R (R Z6844 u55 55) u119 119),Z1466,Z1466⟩,⟨Z2318,Z7462,Z2318,Z2318⟩,⟨Z3393,(R (R Z7799 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5859,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1654 96),(R Z6981 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),Z7543,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3637⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6336 u55 55) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1927,(R (R Z7091 u55 55) u119 119),Z1927,Z1927⟩,⟨Z2853,(R Z7653 u85 85),Z2853,Z2853⟩,Z3850⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6660 u55 55) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u9 Z2102 9),Z7165,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3109,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3109,Z3109⟩,Z5189⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5658,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1521 32),(R (R Z6865 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,(R (R Z7479 u55 55) u119 119),Z2348,Z2348⟩,⟨Z3462,Z7818,Z3462,Z3462⟩⟩,⟨⟨(R u69 Z659 69),Z5956,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1765,(R (R Z6997 u55 55) u119 119),Z1765,Z1765⟩,⟨(R u114 (R u113 Z2556 113) 114),(R Z7568 u85 85),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3675⟩,⟨⟨Z1021,(R Z6475 u85 85),Z1021,Z1021⟩,⟨Z1972,(R Z7113 u85 85),Z1972,Z1972⟩,⟨(R u49 Z2913 49),(R Z7670 u85 85),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3875⟩,⟨⟨Z1255,Z6726,Z1255,Z1255⟩,⟨(R u74 Z2169 74),Z7408,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3164,Z7739,Z3164,Z3164⟩,Z5269⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5381,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1364,Z6792,Z1364,Z1364⟩,⟨(R u75 Z2233 75),(R Z7433 u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7766,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z404,Z5750,Z404,Z404⟩,⟨(R u32 Z1578 32),Z6941,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z7511 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3519,Z7848,Z3519,Z3519⟩⟩,⟨⟨Z777,Z6089,Z777,Z777⟩,⟨Z1843,Z7022,Z1843,Z1843⟩,⟨(R u49 Z2686 49),Z7610,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3763⟩,⟨⟨Z1099,Z6546,Z1099,Z1099⟩,⟨(R Z2029 u119 119),Z7134,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2999,(R Z7695 u89 89),Z2999,Z2999⟩,Z4900⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5459,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u32 Z1430 32),(R Z6830 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z7450,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩,⟨⟨(R u75 Z548 75),Z5810,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1642 32),Z6963,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z7531,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3595⟩,⟨⟨Z920,Z6160,Z920,Z920⟩,⟨Z1871,Z7076,Z1871,Z1871⟩,⟨(R Z2756 u50 50),(R (R Z7641 u85 85) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3826⟩,⟨⟨(R Z1146 u85 85),(R (R Z6616 u55 55) u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2074 112),Z7152,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3054,(R Z7711 u89 89),Z3054,Z3054⟩,Z5083⟩⟩,⟨⟨⟨Z288,Z5559,Z288,Z288⟩,⟨Z1482,Z6849,Z1482,Z1482⟩,⟨Z2332,Z7467,Z2332,Z2332⟩,⟨Z3432,Z7803,Z3432,Z3432⟩⟩,⟨⟨Z622,Z5866,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z6985 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),Z7547,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3644⟩,⟨⟨Z990,(R Z6357 u89 89),Z990,Z990⟩,⟨Z1932,(R Z7096 u89 89),Z1932,Z1932⟩,⟨(R Z2890 u119 119),(R Z7657 u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3856⟩,⟨⟨(R u32 Z1209 32),(R (R Z6689 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7171,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3115,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3115,Z3115⟩,Z5211⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5692,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1531 32),Z6882,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R (R Z7483 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3489,Z7822,Z3489,Z3489⟩⟩,⟨⟨(R Z694 u10 10),Z5994,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7002,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R Z7579 u89 89),Z2628,Z2628⟩,Z3704⟩,⟨⟨Z1025,(R Z6484 u85 85),Z1025,Z1025⟩,⟨Z1976,(R Z7118 u89 89),Z1976,Z1976⟩,⟨Z2956,(R Z7675 u85 85),Z2956,Z2956⟩,Z3879⟩,⟨⟨(R u9 Z1266 9),Z6739,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u74 Z2177 74),Z7414,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3181,Z7743,Z3181,Z3181⟩,Z5287⟩⟩⟩,⟨⟨⟨⟨Z187,Z5410,Z187,Z187⟩,⟨Z1378,(R Z6807 u89 89),Z1378,Z1378⟩,⟨(R u48 Z2248 48),(R Z7437 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7770,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5759,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1599 96),(R Z6947 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R Z7516 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,Z7852,Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6114,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,Z7030,Z1848,Z1848⟩,⟨(R u49 Z2699 49),(R (R Z7623 u55 55) u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3769⟩,⟨⟨Z1104,(R (R Z6555 u55 55) u119 119),Z1104,Z1104⟩,⟨(R u48 Z2039 48),Z7138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3023 u51 51),(R Z7699 u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4932⟩⟩,⟨⟨⟨Z263,Z5476,Z263,Z263⟩,⟨(R u96 Z1444 96),(R Z6834 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z7454,Z2295,Z2295⟩,⟨Z3357,Z7790,Z3357,Z3357⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5814,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),(R Z6972 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),(R (R Z7535 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6308 u89 89),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7083 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2774,(R Z7645 u85 85),Z2774,Z2774⟩,Z3830⟩,⟨⟨Z1159,Z6635,Z1159,Z1159⟩,⟨Z2084,Z7157,Z2084,Z2084⟩,⟨Z3078,(R Z7715 u89 89),Z3078,Z3078⟩,Z5146⟩⟩,⟨⟨⟨Z300,Z5603,Z300,Z300⟩,⟨Z1486,Z6857,Z1486,Z1486⟩,⟨Z2338,Z7471,Z2338,Z2338⟩,⟨Z3437,Z7809,Z3437,Z3437⟩⟩,⟨⟨(R u9 Z630 9),Z5870,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6989 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7556,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3656⟩,⟨⟨Z999,Z6380,Z999,Z999⟩,⟨Z1950,Z7104,Z1950,Z1950⟩,⟨(R u49 Z2898 49),(R Z7662 u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3862⟩,⟨⟨(R u32 Z1216 32),Z6708,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2150,(R Z7400 u89 89),Z2150,Z2150⟩,⟨Z3130,(R Z7731 u89 89),Z3130,Z3130⟩,Z5230⟩⟩,⟨⟨⟨Z357,Z5707,Z357,Z357⟩,⟨(R u32 Z1535 32),Z6893,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),Z7487,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R (R Z7827 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z6014 u55 55) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7006,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R Z7586 u89 89),Z2648,Z2648⟩,Z3712⟩,⟨⟨Z1037,(R Z6509 u89 89),Z1037,Z1037⟩,⟨Z1990,(R Z7122 u89 89),Z1990,Z1990⟩,⟨Z2965,(R Z7679 u85 85),Z2965,Z2965⟩,Z3885⟩,⟨⟨Z1307,Z6747,Z1307,Z1307⟩,⟨Z2189,(R (R Z7419 u55 55) u119 119),Z2189,Z2189⟩,⟨Z3205,Z7749,Z3205,Z3205⟩,Z5304⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5415,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u75 Z1406 75),(R (R Z6818 u85 85) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2255 48),(R Z7441 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3318,Z7775,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z504 74),Z5784,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1604 96),Z6951,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R Z7520 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6132,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,Z7035,Z1859,Z1859⟩,⟨Z2742,(R (R Z7633 u85 85) u89 89),Z2742,Z2742⟩,Z3793⟩,⟨⟨Z1114,Z6575,Z1114,Z1114⟩,⟨(R u48 Z2047 48),Z7142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R Z7703 u89 89),Z3035,Z3035⟩,Z5028⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5503,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6838 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,Z7458,Z2312,Z2312⟩,⟨Z3378,Z7795,Z3378,Z3378⟩⟩,⟨⟨(R Z590 u11 11),Z5836,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6976 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z7539,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6323,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1906 69),Z7087,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2780,(R Z7649 u85 85),Z2780,Z2780⟩,Z3843⟩,⟨⟨Z1180,Z6641,Z1180,Z1180⟩,⟨(R u9 Z2093 9),Z7161,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3104,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3104,Z3104⟩,Z5183⟩⟩,⟨⟨⟨Z320,Z5624,Z320,Z320⟩,⟨(R Z1516 u85 85),Z6861,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2342,(R (R Z7475 u55 55) u119 119),Z2342,Z2342⟩,⟨Z3454,(R (R Z7814 u55 55) u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u69 Z646 69),Z5882,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u114 Z1750 114),Z6993,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R u113 Z2552 113) 114),(R (R Z7562 u55 55) u119 119),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3663⟩,⟨⟨Z1016,(R (R Z6436 u55 55) u119 119),Z1016,Z1016⟩,⟨Z1958,(R Z7109 u85 85),Z1958,Z1958⟩,⟨(R u49 Z2907 49),(R Z7666 u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3869⟩,⟨⟨(R u96 Z1229 96),(R Z6720 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2162 u10 10),Z7404,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7735,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5257⟩⟩,⟨⟨⟨Z378,Z5727,Z378,Z378⟩,⟨(R u96 Z1557 96),Z6898,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3503,Z7832,Z3503,Z3503⟩⟩,⟨⟨Z721,(R Z6054 u85 85),Z721,Z721⟩,⟨Z1819,Z7011,Z1819,Z1819⟩,⟨(R u114 Z2667 114),(R (R Z7593 u55 55) u119 119),(R u114 Z2667 114),(R u114 Z2667 114)⟩,Z3733⟩,⟨⟨Z1041,(R Z6515 u89 89),Z1041,Z1041⟩,⟨Z2004,(R Z7126 u89 89),Z2004,Z2004⟩,⟨(R Z2971 u50 50),(R Z7687 u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z4802⟩,⟨⟨(R Z1330 u10 10),Z6783,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2217,(R Z7425 u85 85),Z2217,Z2217⟩,⟨Z3211,Z7753,Z3211,Z3211⟩,Z5311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26045 ok26045)

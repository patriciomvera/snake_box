import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379472332187444281368) (lf 57349) (lf 57349)) (node (lf 11142328850567662002190) (lf 8043618185729653817398) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 64327135158293) (lf 14093884494345342271550)) (node (node (lf 24740957921293) (lf 6715425576528734748700) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655847) (lf 78074720927756) (lf 3825655847) (lf 3825655847)) (lf 122610245066955) (lf 3391797)) (node (node (lf 99516339658901) (lf 7527091329569755938856) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341871) (lf 9224317874148572020756) (lf 8523341871) (lf 8523341871)) (lf 958501) (lf 3244411)) (node (node (lf 99517413531813) (lf 8855355984270085161004) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132620) (lf 135255903092846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028083) (lf 7379382255796850196496))) (node (node (node (lf 2483200005) (lf 6862999526919656341528) (lf 2483200005) (lf 2483200005)) (node (lf 3288719405) (lf 954865384040333370) (lf 3288719405) (lf 3288719405)) (lf 1761367) (lf 3211529)) (node (node (lf 1171471) (lf 837755301054070812) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 137448349712396) (lf 8120639543) (lf 8120639543)) (lf 6241755165) (lf 3424585)) (node (node (lf 963870386419859602) (lf 7896134297435675148328) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 1515697) (lf 134151425392676) (lf 1515697) (lf 1515697)) (lf 2056427) (lf 3506559)) (node (node (lf 26940786663461) (lf 810743598894448686) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 134153975529546) (lf 131405666967751) (lf 131405666967751)) (lf 1117028513516142774) (lf 6641602564839673528336))) (node (node (node (lf 1630343) (lf 7527172385566955733016) (lf 1630343) (lf 1630343)) (node (lf 11879653521) (lf 7896161339924160348238) (lf 11879653521) (lf 11879653521)) (lf 16577650887) (lf 3490073)) (node (node (lf 7600770206283894702214) (lf 7600833264370896437278) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8254890043) (lf 134149948997646) (lf 8254890043) (lf 8254890043)) (lf 6376054863) (lf 3293523)) (node (node (lf 972878684850651272) (lf 6715425585324827770924) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8486466154191170060422) (lf 134151559610406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438094895) (lf 878300894658461736)) (node (node (lf 12550791341) (lf 7527091336166825705524) (lf 12550791341) (lf 12550791341)) (lf 5436465225) (lf 1702429936633724986) (lf 7896017190651223769104))) (node (node (node (lf 900812294652502150) (lf 7527028272577902870556) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 64325524299813) (lf 111059801817096) (lf 64325524299813) (lf 64325524299813)) (lf 14564368585) (lf 3211559)) (node (node (lf 792713258540826760) (lf 7379481348182792060968) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685107373) (lf 115458653700116) (lf 12685107373) (lf 12685107373)) (lf 1827037) (lf 3211631)) (node (node (lf 1302559) (lf 819749698637578284) (lf 1302559) (lf 1302559)) (node (lf 120410282221707) (lf 1720402) (lf 120410282221707) (lf 120410282221707)) (lf 132507192107185) (lf 981891933230809140)) (node (node (lf 15906250925) (lf 7822338320538517733428) (lf 15906250925) (lf 15906250925)) (lf 16174948497) (lf 139105067180221) (lf 7600770210677578252312)))) (node (node (node (node (lf 1138823) (lf 7895981166252251250712) (lf 1138823) (lf 1138823)) (node (lf 131403519221927) (lf 900819989488533558) (lf 131403519221927) (lf 131403519221927)) (lf 134704738771155) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 7822230220953321111580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416639143) (lf 81373255860236) (lf 12416639143) (lf 12416639143)) (lf 999920078253867210) (lf 3506487)) (node (node (lf 954862087250813074) (lf 7379535391378320605224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325087) (lf 135249863294996) (lf 12819325087) (lf 12819325087)) (lf 16577781959) (lf 3375485)) (node (node (lf 12081004709) (lf 927836089694666796) (lf 12081004709) (lf 12081004709)) (node (lf 44535523139655) (lf 137455463252086) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982863540) (lf 684626316653428752))) (node (node (node (lf 4764803079) (lf 7822230218754297856024) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 7822338331533634011208) (lf 3288703017) (lf 3288703017)) (lf 12618104422856315822162) (lf 3375377)) (node (node (lf 43433863667727) (lf 7896125283639350624284) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 130851279847436) (lf 8120639513) (lf 8120639513)) (lf 16980353243) (lf 3260747)) (node (node (lf 1253401) (lf 954855488435683368) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 9224281854147646013476) (lf 1728707) (lf 1728707)) (lf 8389500973) (lf 900827137522073616)) (node (node (lf 97318121824421) (lf 7822257252446690033710) (lf 97318121824421) (lf 97318121824421)) (node (lf 131406606491851) (lf 130855977467986) (lf 131406606491851) (lf 131406606491851)) (lf 1693419988264583256) (lf 7822194185559232315408))) (node (node (node (lf 40133852274697) (lf 900803496814116888) (lf 40133852274697) (lf 40133852274697)) (node (lf 20535754804) (lf 1135024762298269782) (lf 20535754804) (lf 20535754804)) (lf 5973401673) (lf 3293467)) (node (node (lf 7600842271574514024582) (lf 9298122870339612098590) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16845889723) (lf 7748542316153569624078) (lf 16845889723) (lf 16845889723)) (lf 8523603999) (lf 3424597)) (node (node (lf 1270064574955225098) (lf 7600869300864496861228) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1477229061658451976) (lf 129755660517446) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 132507192058031) (lf 954870334661230632)) (node (node (lf 128655344124076) (lf 7379535397975390371892) (lf 128655344124076) (lf 128655344124076)) (lf 7583965257) (lf 139105067032763) (lf 819734305474789392))) (node (node (node (lf 106507) (lf 6420241642551826022428) (lf 106507) (lf 106507)) (node (lf 134702591025301) (lf 130851011411976) (lf 134702591025301) (lf 134702591025301)) (lf 14564270233) (lf 3326247)) (node (node (lf 936845489248239752) (lf 7895990182247599030312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685058205) (lf 134150351650836) (lf 12685058205) (lf 12685058205)) (lf 1810641) (lf 3309935)) (node (node (lf 14966579343) (lf 7822257251347178405932) (lf 14966579343) (lf 14966579343)) (node (lf 8634058124478159274122) (lf 135254024044626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507124760752) (lf 954873085252239432)) (node (node (lf 12684992653) (lf 7822347327737772490804) (lf 12684992653) (lf 12684992653)) (lf 185823237144659) (lf 1139548161054703836) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597579) (lf 6715398552731947221016) (lf 1597579) (lf 1597579)) (node (lf 12819226767) (lf 7896161326730020814902) (lf 12819226767) (lf 12819226767)) (lf 134704470319253) (lf 3318163)) (node (node (lf 95118293049483) (lf 6863008536317934354460) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322663) (lf 108861046964236) (lf 135802505322663) (lf 135802505322663)) (lf 1126021967331868874) (lf 3440961)) (node (node (lf 12282224793) (lf 7896107275837910876200) (lf 12282224793) (lf 12282224793)) (node (lf 860289795624386718) (lf 91270471270436) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040960235) (lf 3473789)) (node (node (lf 1324087979945549830) (lf 8043744281021662281772) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 61029271330891) (lf 9002956972751445442630) (lf 61029271330891) (lf 61029271330891)) (lf 69827109511255) (lf 6346436645261274316816))) (node (node (node (lf 9597689991) (lf 6863008534118911098904) (lf 9597689991) (lf 9597689991)) (node (lf 7583703057) (lf 954873080621727816) (lf 7583703057) (lf 7583703057)) (lf 135804250415303) (lf 3490065)) (node (node (lf 81605370723245044522893318) (lf 7896161312436369653788) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622839) (lf 90169483231246) (lf 16711622839) (lf 16711622839)) (lf 14832803997) (lf 3457357)) (node (node (lf 10330573028832560971784) (lf 981877086199955496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 47834057990151) (lf 129753378816036) (lf 47834057990151) (lf 47834057990151)) (lf 132507057627309) (lf 900827138058944536)) (node (node (lf 101716168335497) (lf 900815591442022446) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 130857722298476) (lf 131405532684431) (lf 131405532684431)) (lf 136905775325369) (lf 7379481334988652527632))) (node (node (node (lf 79791760533807327459983364) (lf 927825094578389016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825639461) (lf 6051198663690790535176) (lf 3825639461) (lf 3825639461)) (lf 5973385241) (lf 3440925)) (node (node (lf 10035389073414974177288) (lf 7379472340983537303592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094124077) (lf 130851414065166) (lf 4094124077) (lf 4094124077)) (lf 14967038159) (lf 3318163)) (node (node (lf 1946329101) (lf 8855247897879028072492) (lf 1946329101) (lf 1946329101)) (node (lf 118760746303624) (lf 137452242026566) (lf 118760746303624) (lf 118760746303624)) (lf 1080995317913600174) (lf 954870334929666092)) (node (node (lf 1417261) (lf 7896044232040197341236) (lf 1417261) (lf 1417261)) (lf 14027448521) (lf 2072701) (lf 9298122862643030704144))) (node (node (node (lf 614411) (lf 7527046286976412385308) (lf 614411) (lf 614411)) (node (lf 134702322458773) (lf 108860778528776) (lf 134702322458773) (lf 134702322458773)) (lf 6376087627) (lf 3457325)) (node (node (lf 1220629) (lf 7527082322370501181480) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 8781541973183208931348) (lf 16980091037) (lf 16980091037)) (lf 1990887) (lf 3506545)) (node (node (lf 29140078370853) (lf 7600959372857044434988) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114947084) (lf 1998964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662547) (lf 981896882039767116)) (node (node (lf 130304007577765) (lf 954862085505450036) (lf 130304007577765) (lf 130304007577765)) (lf 8929206034056162730178) (lf 1139544861982818492) (lf 7600815246673852039192)))) (node (node (node (node (lf 1409359877) (lf 7600842268271616311320) (lf 1409359877) (lf 1409359877)) (node (lf 131404458746023) (lf 981884782781349942) (lf 131404458746023) (lf 131404458746023)) (lf 990910679573217428) (lf 3482023)) (node (node (lf 774704907479523466) (lf 7896026204447548293148) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1515577) (lf 129751768203276) (lf 1515577) (lf 1515577)) (lf 6241869853) (lf 3547567)) (node (node (lf 14429708435) (lf 7896125290236420390952) (lf 14429708435) (lf 14429708435)) (node (lf 1564857) (lf 115459727441956) (lf 1564857) (lf 1564857)) (lf 16846282987) (lf 3383707)) (node (node (lf 1035923583082487942) (lf 7379508373079091216430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100948774286038799349235726) (lf 135253218738246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905775538359) (lf 7822176171160722800656))) (node (node (node (lf 1171591) (lf 7822239225953552613400) (lf 1171591) (lf 1171591)) (node (lf 16174686383) (lf 954875279644983372) (lf 16174686383) (lf 16174686383)) (lf 14967038163) (lf 3375385)) (node (node (lf 113811198713999) (lf 963856090620674076) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 115458251046926) (lf 12416524441) (lf 12416524441)) (lf 1826911) (lf 3539279)) (node (node (lf 12416393353) (lf 7527055302971760164908) (lf 12416393353) (lf 12416393353)) (node (lf 118211393167559) (lf 134151559610406) (lf 118211393167559) (lf 118211393167559)) (lf 1135037413930401964) (lf 954870333855924252)) (node (node (lf 792726454291169416) (lf 7896161322331974303790) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8781650092566125265038) (lf 135255903092846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905573990584) (lf 6715425569931664982032))) (node (node (node (lf 110512261243017) (lf 963853891597418520) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852171285) (lf 7305649318299359805448) (lf 7852171285) (lf 7852171285)) (lf 14564384981) (lf 3359007)) (node (node (lf 79724190736521) (lf 7895981175048344272936) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 7748371182666264117268) (lf 4094009373) (lf 4094009373)) (lf 761945) (lf 3473761)) (node (node (lf 120956816359564) (lf 7527091331768779194412) (lf 120956816359564) (lf 120956816359564)) (node (lf 1486230763086635018) (lf 130855440597066) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 62129856946257) (lf 878301994975412276)) (node (node (lf 11068532865974057410572) (lf 7822320306140008218676) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 16174948557) (lf 139105067245805) (lf 7379400274593406222360))) (node (node (node (lf 1171595) (lf 774704906270769180) (lf 1171595) (lf 1171595)) (node (lf 1098979476296204436) (lf 8781559980984648679432) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8255135819) (lf 3227955)) (node (node (lf 46732801187861) (lf 8043591156435308150824) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 9002920916466635718676) (lf 8523341883) (lf 8523341883)) (lf 1990851) (lf 3473785)) (node (node (lf 2751766533) (lf 7600977387255553949740) (lf 2751766533) (lf 2751766533)) (node (lf 130305886871693) (lf 134156257230956) (lf 130305886871693) (lf 130305886871693)) (lf 2007157) (lf 6198790635077291409424)) (node (node (lf 130304812884109) (lf 7379535399074901999670) (lf 130304812884109) (lf 130304812884109)) (lf 8929206034056095482002) (lf 69827243663423) (lf 6420241640352802766872))))) (node (node (node (node (node (lf 90117) (lf 7527046284777389129752) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (lf 12544200349672429731860) (lf 3162371)) (node (node (lf 42333143965709) (lf 7379508363183486566428) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309031) (lf 7453124193896525578252) (lf 4228309031) (lf 4228309031)) (lf 138003676356819) (lf 3424565)) (node (node (lf 117110136316053) (lf 7822239234749645635624) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341855) (lf 129752305074196) (lf 8523341855) (lf 8523341855)) (lf 16577847527) (lf 3277179)) (node (node (lf 98967590600869) (lf 918828890439909420) (lf 98967590600869) (lf 98967590600869)) (node (lf 1062970472097464460) (lf 137454926381166) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104933028053) (lf 7526956208386795044880))) (node (node (node (lf 1105927) (lf 7379508360984463310872) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 8043744288718243676218) (lf 3288719401) (lf 3288719401)) (lf 48934106587207) (lf 3244301)) (node (node (lf 25840603766799) (lf 7822320292945868685340) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 8781541968785162420236) (lf 3825639465) (lf 3825639465)) (lf 8389369885) (lf 3457353)) (node (node (lf 963870386017157254) (lf 927833890671411240) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 104466222612656) (lf 135250937036836) (lf 104466222612656) (lf 104466222612656)) (lf 1925323) (lf 3539327)) (node (node (lf 22542605918217) (lf 7379517380278345973806) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 135253487173706) (lf 122609439695047) (lf 122609439695047)) (lf 1117028513516011702) (lf 6715389541134645952528))) (node (node (node (lf 13356032135) (lf 7600959361861928157208) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 9298140911126400680014) (lf 16174686377) (lf 16174686377)) (lf 9076798002144061571270) (lf 3522841)) (node (node (lf 7600842263877932630150) (lf 7527082316872943042590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 135249460641806) (lf 516155) (lf 516155)) (lf 8523604055) (lf 3342675)) (node (node (lf 3959676957) (lf 6862999537914772619308) (lf 3959676957) (lf 3959676957)) (node (lf 8486466157489704943750) (lf 111063962566726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1648379043718479918) (lf 878301994170105896)) (node (node (lf 11745468555) (lf 7822239241346715402292) (lf 11745468555) (lf 11745468555)) (lf 5436448841) (lf 139105067229403) (lf 810727106220032016))) (node (node (node (lf 900812294652559497) (lf 7822176177757792567324) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 115457848393736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16711885013) (lf 3227943)) (node (node (lf 936828446616682632) (lf 7527055300772736909352) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685107357) (lf 1212436) (lf 12685107357) (lf 12685107357)) (lf 1827033) (lf 3244399)) (node (node (lf 4228112399) (lf 7379535393577343860780) (lf 4228112399) (lf 4228112399)) (node (lf 8634058124478226456770) (lf 129756465823826) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 132507124990160) (lf 107214464335924)) (node (node (lf 12684992677) (lf 7896125296833490157620) (lf 12684992677) (lf 12684992677)) (lf 8855378520966094717072) (lf 139104664527069) (lf 7895918115857467949080)))) (node (node (node (node (lf 1204359) (lf 8043555118842196099096) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 7822338321638029361206) (lf 12819226791) (lf 12819226791)) (lf 119311307530389) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 7896017197248293535772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 90169349013516) (lf 135802102669479) (lf 135802102669479)) (lf 1126021967399051474) (lf 3350935)) (node (node (lf 954862087519248530) (lf 7527172394363048755240) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819292335) (lf 137448886583316) (lf 12819292335) (lf 12819292335)) (lf 16577781927) (lf 3391869)) (node (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 52232104534087) (lf 111063962566726) (lf 52232104534087) (lf 52232104534087)) (lf 1117027414004367540) (lf 6641530507245635469328))) (node (node (node (lf 2617368583) (lf 7896017195049270280216) (lf 2617368583) (lf 2617368583)) (node (lf 3288702993) (lf 918844283602698312) (lf 3288702993) (lf 3288702993)) (lf 12618104422856315822150) (lf 3408145)) (node (node (lf 81604190059559036492267526) (lf 8043699236229295472668) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416639157) (lf 135249326424076) (lf 12416639157) (lf 12416639157)) (lf 14832853149) (lf 3293515)) (node (node (lf 1261056275853246472) (lf 8043744278822639026216) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1630279) (lf 115459727441956) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 918841536031588368)) (node (node (lf 101716168335525) (lf 7527172397661583638574) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439694991) (lf 134154512400466) (lf 122609439694991) (lf 122609439694991)) (lf 1693419988264353848) (lf 7895981161854204739600))) (node (node (node (lf 40134926016521) (lf 7822338305145354944536) (lf 40134926016521) (lf 40134926016521)) (node (lf 20535787572) (lf 5460866824533992112136) (lf 20535787572) (lf 20535787572)) (lf 8120901719) (lf 3326235)) (node (node (lf 1187857) (lf 6420241649148895789096) (lf 1187857) (lf 1187857)) (node (lf 137451705696443) (lf 111060204470286) (lf 137451705696443) (lf 137451705696443)) (lf 14967070935) (lf 3490133)) (node (node (lf 1270064576834273290) (lf 7822230229749414133804) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 119310502125705) (lf 130855172161606) (lf 119310502125705) (lf 119310502125705)) (lf 132507191861423) (lf 107213659029544)) (node (node (lf 128654538801290) (lf 7527109350565335220276) (lf 128654538801290) (lf 128654538801290)) (lf 5436416017) (lf 1135045111048913114) (lf 7822320286348798918672))) (node (node (node (lf 5033271307) (lf 6641602571436743295004) (lf 5033271307) (lf 5033271307)) (node (lf 103915996881045) (lf 134149546344456) (lf 103915996881045) (lf 103915996881045)) (lf 16711884953) (lf 3424553)) (node (node (lf 1220755) (lf 783718702595293224) (lf 1220755) (lf 1220755)) (node (lf 16980091061) (lf 135249863294996) (lf 16980091061) (lf 16980091061)) (lf 1777873) (lf 3342703)) (node (node (lf 14966841503) (lf 7896044227642150830124) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 137453047332946) (lf 1679437) (lf 1679437)) (lf 132506990543024) (lf 963880284506996808)) (node (node (lf 15906349229) (lf 927840487741177908) (lf 15906349229) (lf 15906349229)) (lf 185823505580115) (lf 1139548161054703804) (lf 6715371531134182948888)))) (node (node (node (node (lf 1597587) (lf 6862972505321892069400) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 954863185017077814) (lf 16040583343) (lf 16040583343)) (lf 134704738771093) (lf 3326211)) (node (node (lf 112710479126669) (lf 7379517370382741323804) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577454263) (lf 111060070252556) (lf 16577454263) (lf 16577454263)) (lf 1810525) (lf 3473729)) (node (node (lf 14429708441) (lf 900812292907139112) (lf 14429708441) (lf 14429708441)) (node (lf 466993) (lf 91270471270436) (lf 466993) (lf 466993)) (lf 16846266603) (lf 3506557)) (node (node (lf 1324087980348203014) (lf 9298122878036193493036) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 61028197556239) (lf 129755660517446) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 6641584550441164013584))) (node (node (node (lf 1122439) (lf 7379517368183718068248) (lf 1122439) (lf 1122439)) (node (lf 11879702701) (lf 9298122893429356281928) (lf 11879702701) (lf 11879702701)) (lf 14564384967) (lf 3522833)) (node (node (lf 87420906365067) (lf 8043735265026314502172) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416622761) (lf 7305658328797149446158) (lf 12416622761) (lf 12416622761)) (lf 16980353229) (lf 3490125)) (node (node (lf 10268876937) (lf 6641611587432091074604) (lf 10268876937) (lf 10268876937)) (node (lf 1468216364308684806) (lf 108862791794726) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 139104127393965) (lf 954870333587488792)) (node (node (lf 97318121808009) (lf 7822338317239982850094) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 134156257230956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905708437720) (lf 7527055287578597376016))) (node (node (node (lf 79791760605864921497911300) (lf 7896161310237346398232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094074917) (lf 81372987424776) (lf 4094074917) (lf 4094074917)) (lf 8120901705) (lf 3473693)) (node (node (lf 10035389090457605750796) (lf 7527046293573482151976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4094074925) (lf 134149948997646) (lf 4094074925) (lf 4094074925)) (lf 14967038111) (lf 3375457)) (node (node (lf 33537050976269) (lf 9150395803058917769260) (lf 33537050976269) (lf 33537050976269)) (node (lf 972891882211819656) (lf 115462277578826) (lf 972891882211819656) (lf 972891882211819656)) (lf 1080995317645164718) (lf 981891932693938220)) (node (node (lf 33538124849165) (lf 837768495193604148) (lf 33538124849165) (lf 33538124849165)) (lf 16174948559) (lf 14020088513050675347548) (lf 6198808653873847435288))) (node (node (node (lf 9597722763) (lf 7822194192156302082076) (lf 9597722763) (lf 9597722763)) (node (lf 846777897163456660) (lf 8707754990291166740488) (lf 846777897163456660) (lf 846777897163456660)) (lf 67626072694859) (lf 3506477)) (node (node (lf 29139004497941) (lf 7600869298665473605672) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 7748542319452104507412) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3252619)) (node (node (lf 3020234789) (lf 7822320301741961707564) (lf 3020234789) (lf 3020234789)) (node (lf 12249124504285802504204) (lf 2015350) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16846348531) (lf 981897981551394894)) (node (node (lf 130304007577741) (lf 8043744285419708792884) (lf 130304007577741) (lf 130304007577741)) (lf 8043744303020015894674) (lf 69827243729007) (lf 7822176175558769311768)))) (node (node (node (node (lf 2483101701) (lf 7822203197156533583896) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 7896107285733515526202) (lf 131403384938639) (lf 131403384938639)) (lf 1098997070630109332) (lf 3514795)) (node (node (lf 918828891648401546) (lf 819740902544556060) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655861) (lf 130851279847436) (lf 3825655861) (lf 3825655861)) (lf 6241820749) (lf 3211591)) (node (node (lf 14429905055) (lf 8043699242826365239336) (lf 14429905055) (lf 14429905055)) (node (lf 1564849) (lf 1343524) (lf 1564849) (lf 1564849)) (lf 16040943819) (lf 3408255)) (node (node (lf 1035927981128999046) (lf 7527082325669036064814) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 115462277578826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775440087) (lf 7895963147455695224848))) (node (node (node (lf 11208351879) (lf 7896026202248525037592) (lf 11208351879) (lf 11208351879)) (node (lf 11879686313) (lf 8043744298613848326220) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 3408153)) (node (node (lf 113810124955787) (lf 981870489130188828) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622825) (lf 1163278) (lf 16711622825) (lf 16711622825)) (lf 6376087639) (lf 3195219)) (node (node (lf 14563877001) (lf 7600842279266732589100) (lf 14563877001) (lf 14563877001)) (node (lf 127008023109831) (lf 135251071254566) (lf 127008023109831) (lf 127008023109831)) (lf 1135039063399170220) (lf 981891931620196380)) (node (node (lf 828755251310133384) (lf 954858786970566702) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 135256305746036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 7379508356586416799760))) (node (node (node (lf 756688309946753158) (lf 7895918118056491204636) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 31339638464533) (lf 91268592222216) (lf 31339638464533) (lf 31339638464533)) (lf 14564384969) (lf 3490079)) (node (node (lf 97316511015053) (lf 774711503340535848) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 91269397528596) (lf 8389107757) (lf 8389107757)) (lf 761937) (lf 3490145)) (node (node (lf 120958896808084) (lf 7822239236948668891180) (lf 120958896808084) (lf 120958896808084)) (node (lf 1486237360156401674) (lf 134153975529546) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1657386792662171728) (lf 900827139937992756)) (node (node (lf 90673421238059478307602444) (lf 7896107282434980642868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14027432081) (lf 139105067245789) (lf 7526974227183351070744))) (node (node (node (lf 13624270987) (lf 6641611578635998052380) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319459988) (lf 130851011411976) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 121510733439179) (lf 3277107)) (node (node (lf 46732801122309) (lf 810740300359565352) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228309039) (lf 9076707892761608142868) (lf 4228309039) (lf 4228309039)) (lf 133056612319426) (lf 3506553)) (node (node (lf 3557138469) (lf 7822338316140471222316) (lf 3557138469) (lf 3557138469)) (node (lf 1062970472298815690) (lf 135255768875116) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8389566549) (lf 6346364587667236257808)) (node (node (lf 8707709976289488437388) (lf 7527109351664846848054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 14093884496544902529118) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 90119) (lf 7600833261072361553944) (lf 90119) (lf 90119)) (node (lf 11879702671) (lf 7896107283534492270646) (lf 11879702671) (lf 11879702671)) (lf 102762974726248130400632852) (lf 3195139)) (node (node (lf 42334217707533) (lf 7527082315773431414812) (lf 42334217707533) (lf 42334217707533)) (node (lf 7986405415) (lf 78074720927756) (lf 7986405415) (lf 7986405415)) (lf 138003676356811) (lf 3359031)) (node (node (lf 810733705035423890) (lf 7896026211044618059816) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819325111) (lf 130851816718356) (lf 12819325111) (lf 12819325111)) (lf 16040911047) (lf 3309947)) (node (node (lf 11544101029) (lf 7822347323339725979692) (lf 11544101029) (lf 11544101029)) (node (lf 1062970472298815628) (lf 135256305746036) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139104933028021) (lf 7822104113566684741648))) (node (node (node (lf 1006706695) (lf 7527082313574408159256) (lf 1006706695) (lf 1006706695)) (node (lf 3288719377) (lf 963872583295090746) (lf 3288719377) (lf 3288719377)) (lf 52232641470535) (lf 3211535)) (node (node (lf 43432789811215) (lf 7896107269240841109532) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 111060070252556) (lf 3825639449) (lf 3825639449)) (lf 14832853205) (lf 3195211)) (node (node (lf 963870386419859590) (lf 7896161319033439420456) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 1630403) (lf 137449960325156) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 878285499884830736)) (node (node (lf 89462576903014139050622984) (lf 7527091332868290822190) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131405532717255) (lf 9224444004624952574026) (lf 131405532717255) (lf 131405532717255)) (lf 1117028512710705334) (lf 7379472327789397770256))) (node (node (node (lf 1122313) (lf 7822320290746845429784) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 9298122900026426048596) (lf 16174686353) (lf 16174686353)) (lf 1777753) (lf 3244315)) (node (node (lf 7600842271574581174410) (lf 7600977379558972555294) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1007675) (lf 137448483930126) (lf 1007675) (lf 1007675)) (lf 8523604047) (lf 3375445)) (node (node (lf 6107160605) (lf 7379508371979579588652) (lf 6107160605) (lf 6107160605)) (node (lf 1646665) (lf 115462009143366) (lf 1646665) (lf 1646665)) (lf 1648386740299874350) (lf 900827139132686376)) (node (node (lf 12550774923) (lf 7896026217641687826484) (lf 12550774923) (lf 12550774923)) (lf 7583965261) (lf 139105067229371) (lf 7379517363785671557136))) (node (node (node (lf 1138699) (lf 7895963154052764991516) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 1114120) (lf 101716973625493) (lf 101716973625493)) (lf 14564368537) (lf 3260711)) (node (node (lf 936845489248256140) (lf 7600842277067709333544) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16980091067) (lf 129752305074196) (lf 16980091067) (lf 16980091067)) (lf 1827025) (lf 3260783)) (node (node (lf 1288081174635470862) (lf 7527109346167288709164) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8634004080183119200394) (lf 130855977467986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507124990128) (lf 981891933365026870)) (node (node (lf 11611185293) (lf 8043699249423435006004) (lf 11611185293) (lf 11611185293)) (lf 1728595) (lf 139104664527037) (lf 6346436649659320827928)))) (node (node (node (node (lf 1597575) (lf 774702707247513624) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 8043699250522946633782) (lf 11745419407) (lf 11745419407)) (lf 134705007206611) (lf 3260675)) (node (node (lf 81000834017453136196747268) (lf 8043591149838238384156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16577405111) (lf 90169349013516) (lf 16577405111) (lf 16577405111)) (lf 1126021967399051466) (lf 3375425)) (node (node (lf 954862087519273109) (lf 7600959370658021179432) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292319) (lf 9003083046053221351444) (lf 12819292319) (lf 12819292319)) (lf 15503777959) (lf 3416479)) (node (node (lf 30239724216359) (lf 8043735273822407524396) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 8781560015069509140550) (lf 61028197556295) (lf 61028197556295)) (lf 1135041812513849524) (lf 6715317483540607893520))) (node (node (node (lf 4764852231) (lf 8043591147639215128600) (lf 4764852231) (lf 4764852231)) (node (lf 3288670225) (lf 927851482857455688) (lf 3288670225) (lf 3288670225)) (lf 135804250415315) (lf 3440913)) (node (node (lf 81605370651179753903570950) (lf 918820094346887196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416639145) (lf 81373390077966) (lf 12416639145) (lf 12416639145)) (lf 14832804045) (lf 3342667)) (node (node (lf 1261056277933662228) (lf 9298122875837170237480) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 47834058006599) (lf 9076743930354720194596) (lf 47834058006599) (lf 47834058006599)) (lf 139104396091597) (lf 954870333050617872)) (node (node (lf 92919941079177) (lf 7600959373956556062766) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 135254024044626) (lf 131405532717199) (lf 131405532717199)) (lf 136905775554777) (lf 774698309201002512))) (node (node (node (lf 40134926082057) (lf 918817895323631640) (lf 40134926082057) (lf 40134926082057)) (node (lf 20535787574) (lf 76974940848136) (lf 20535787574) (lf 20535787574)) (lf 5973401625) (lf 3375389)) (node (node (lf 9346855575561) (lf 6641602578033813061672) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 115458251046926) (lf 1548349) (lf 1548349)) (lf 14967070927) (lf 3359063)) (node (node (lf 1270064576834289674) (lf 7896017206044386557996) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 118761216090310) (lf 134153707094086) (lf 118761216090310) (lf 118761216090310)) (lf 1080995317913796814) (lf 878300894926897196)) (node (node (lf 128655344107658) (lf 7600896326860307644468) (lf 128655344107658) (lf 128655344107658)) (lf 7583965201) (lf 1135045111048913082) (lf 900799098767605776))) (node (node (node (lf 122891) (lf 6715389547731715719196) (lf 122891) (lf 122891)) (node (lf 134702859460773) (lf 135249057988616) (lf 134702859460773) (lf 134702859460773)) (lf 1794139) (lf 3457321)) (node (node (lf 14161191059) (lf 6715425583125804515368) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 137448886583316) (lf 12684992669) (lf 12684992669)) (lf 122060556402896) (lf 3457393)) (node (node (lf 122058542669966) (lf 837764097147093036) (lf 122058542669966) (lf 122058542669966)) (node (lf 59928551710733) (lf 1933420) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691) (lf 109964250038344)) (node (node (lf 15906218125) (lf 7896161325630509187124) (lf 15906218125) (lf 15906218125)) (lf 185823505596499) (lf 1139548161054572732) (lf 7379454317788934766616)))) (node (node (node (node (lf 106662426919046) (lf 7379481339386699038744) (lf 106662426919046) (lf 106662426919046)) (node (lf 16040452239) (lf 8043744286519220420662) (lf 16040452239) (lf 16040452239)) (lf 134705007206549) (lf 3350935)) (node (node (lf 112711552868493) (lf 7527091322972686172188) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577388711) (lf 115458116829196) (lf 16577388711) (lf 16577388711)) (lf 6241869909) (lf 3506497)) (node (node (lf 14429905049) (lf 7600977385056530694184) (lf 14429905049) (lf 14429905049)) (node (lf 1441185969646010416) (lf 108862657576996) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 15906726091) (lf 3539325)) (node (node (lf 127005338443943) (lf 963864886713696300) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197523471) (lf 130855172161606) (lf 61028197523471) (lf 61028197523471)) (lf 69826975031351) (lf 7379454313390888255504))) (node (node (node (lf 11208302727) (lf 7527091320773662916632) (lf 11208302727) (lf 11208302727)) (node (lf 11879702697) (lf 963880279876485192) (lf 11879702697) (lf 11879702697)) (lf 16577667287) (lf 3178773)) (node (node (lf 96217938927759) (lf 954848891365916700) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 108861181181966) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3359055)) (node (node (lf 12416393365) (lf 6715398563727063498796) (lf 12416393365) (lf 12416393365)) (node (lf 1468220762355195910) (lf 115459861659686) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1135039063399415980) (lf 878294296783290396)) (node (node (lf 101716168319113) (lf 918829989951537198) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781587041621250719886) (lf 135255768875116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905708437688) (lf 7822203192758487072784))) (node (node (node (lf 110511187435657) (lf 954846692342661144) (lf 110511187435657) (lf 110511187435657)) (node (lf 3557072917) (lf 81372987424776) (lf 3557072917) (lf 3557072917)) (lf 5973286937) (lf 3490077)) (node (node (lf 10035389090457605750792) (lf 7600833269868454576168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094074909) (lf 135249460641806) (lf 4094074909) (lf 4094074909)) (lf 14966972575) (lf 3408225)) (node (node (lf 10478164998020038557708) (lf 810742499382820908) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 118761216090248) (lf 1654858) (lf 118761216090248) (lf 118761216090248)) (lf 1076488969238724782) (lf 107213927465004)) (node (node (lf 59926403915789) (lf 7527172400960118521908) (lf 59926403915789) (lf 59926403915789)) (lf 14027448465) (lf 14020088513050138345532) (lf 6346382606463792283672))) (node (node (node (lf 1155211) (lf 7895981168451274506268) (lf 1155211) (lf 1155211)) (node (lf 1098981675520925860) (lf 111059801817096) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6107586635) (lf 3522863)) (node (node (lf 46731190542357) (lf 7822230227550390878248) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 111060607123476) (lf 4228341815) (lf 4228341815)) (lf 1990891) (lf 3424633)) (node (node (lf 29139809902597) (lf 7896107278036934131756) (lf 29139809902597) (lf 29139809902597)) (node (lf 130306155323595) (lf 2048122) (lf 130306155323595) (lf 130306155323595)) (lf 16577880275) (lf 981902379597906006)) (node (node (lf 103915460010125) (lf 963869284760207412) (lf 103915460010125) (lf 103915460010125)) (lf 8929188018558074372242) (lf 69827243728991) (lf 7895963151853741735960)))) (node (node (node (node (lf 1409392645) (lf 783709906502271000) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 7896125300132025040954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098999269653364884) (lf 3547567)) (node (node (lf 918828892453707914) (lf 7379535384781250838556) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655849) (lf 134149814779916) (lf 3825655849) (lf 3825655849)) (lf 8389369941) (lf 3293511)) (node (node (lf 819742003801768070) (lf 918826691416653864) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 1548473) (lf 129753378816036) (lf 1548473) (lf 1548473)) (lf 1958123) (lf 3441023)) (node (node (lf 1035927981531652230) (lf 7600869301964008489006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858300615) (lf 129755928952906) (lf 114912858300615) (lf 114912858300615)) (lf 136905775440055) (lf 756683910691487760))) (node (node (node (lf 13355835527) (lf 819738703521300504) (lf 13355835527) (lf 13355835527)) (node (lf 11879686289) (lf 963882478899740748) (lf 11879686289) (lf 11879686289)) (lf 14430134471) (lf 3424537)) (node (node (lf 113811198828687) (lf 6420241643651337650206) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 129751902421006) (lf 16711622809) (lf 16711622809)) (lf 6376087631) (lf 3227987)) (node (node (lf 101715094446217) (lf 7822203208151649861676) (lf 101715094446217) (lf 101715094446217)) (node (lf 7896134315035445444742) (lf 137450094542886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 878300893987373086)) (node (node (lf 828759099802173576) (lf 6863008549512073887796) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1712209) (lf 137455329034356) (lf 1712209) (lf 1712209)) (lf 69827243499579) (lf 7527082309176361648144))) (node (node (node (lf 900803498022609030) (lf 6346436651858344083484) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64325255864357) (lf 91268592222216) (lf 64325255864357) (lf 64325255864357)) (lf 16711885015) (lf 3522847)) (node (node (lf 97316511015049) (lf 6641611585233067819048) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107741) (lf 108861583835156) (lf 8389107741) (lf 8389107741)) (lf 729169) (lf 3514795)) (node (node (lf 120958896808076) (lf 7896026213243641315372) (lf 120958896808076) (lf 120958896808076)) (node (lf 1486237360290619402) (lf 135253487173706) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1657386792661942320) (lf 918841538447507508)) (node (node (lf 11879686309) (lf 900818889976905780) (lf 11879686309) (lf 11879686309)) (lf 16174948553) (lf 139105067245757) (lf 7895909108658213191704))) (node (node (node (lf 1663115) (lf 7822203199355556839452) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424645268) (lf 135249057988616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 138003542139091) (lf 3309875)) (node (node (lf 10182981059645284720644) (lf 6863008542915004121128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228309023) (lf 115458653700116) (lf 4228309023) (lf 4228309023)) (lf 958573) (lf 3187075)) (node (node (lf 3557072901) (lf 7896125292435443646508) (lf 3557072901) (lf 3557072901)) (node (lf 990906280989769868) (lf 137454792163436) (lf 990906280989769868) (lf 990906280989769868)) (lf 8389566517) (lf 6420151563962208682000)) (node (node (lf 1433647) (lf 7822257256844736544822) (lf 1433647) (lf 1433647)) (lf 48933972369429) (lf 14093884496544902398014) (lf 6715389545532692463640))))) (node (node (node (node (node (lf 141837671120900) (lf 7822194189957278826520) (lf 141837671120900) (lf 141837671120900)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (lf 12544308438262711230484) (lf 3219847)) (node (node (lf 42334217805837) (lf 7600869292068403839004) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544570728486) (lf 81373255860236) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 138003407855819) (lf 3424567)) (node (node (lf 954848893111279762) (lf 819747499614322728) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325103) (lf 134150351650836) (lf 12819325103) (lf 12819325103)) (lf 16040911015) (lf 3342715)) (node (node (lf 12080971941) (lf 8043708252224643252268) (lf 12080971941) (lf 12080971941)) (node (lf 1695823) (lf 137455329034356) (lf 1695823) (lf 1695823)) (lf 1135043461982863572) (lf 7895891089861657165840))) (node (node (node (lf 2617319431) (lf 7600869289869380583448) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 981886981804605498) (lf 7583703087) (lf 7583703087)) (lf 65426781003847) (lf 3244303)) (node (node (lf 43433863553039) (lf 7822338307344378200092) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 8781559983183671934988) (lf 3825541145) (lf 3825541145)) (lf 14832853197) (lf 3244363)) (node (node (lf 963870386419810438) (lf 8043735271623384268840) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1663171) (lf 7748542328248197529636) (lf 1663171) (lf 1663171)) (lf 7584194637) (lf 878294295977984016)) (node (node (lf 10920724719606218129416) (lf 7822239238048180518958) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113813078204559) (lf 129756465823826) (lf 113813078204559) (lf 113813078204559)) (lf 1112522164304265398) (lf 7527046280379342618640))) (node (node (node (lf 22541666230281) (lf 7896107267041817853976) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873589) (lf 963886876946251860) (lf 3959873589) (lf 3959873589)) (lf 5973401685) (lf 3277083)) (node (node (lf 7600842271574581174406) (lf 7896161313535881281566) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16845873339) (lf 108861181181966) (lf 16845873339) (lf 16845873339)) (lf 6375989279) (lf 3391829)) (node (node (lf 6107389981) (lf 7527082324569524437036) (lf 6107389981) (lf 6107389981)) (node (lf 12101460473106039095304) (lf 1622086) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 132507192058063) (lf 918841537642201128)) (node (node (lf 102266259734666) (lf 819754096684089396) (lf 102266259734666) (lf 102266259734666)) (lf 5436448785) (lf 139105067163867) (lf 7822239221555506102288))) (node (node (node (lf 1006739467) (lf 8043537106642709839900) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 129751499767816) (lf 134702591025317) (lf 134702591025317)) (lf 16711885001) (lf 3309863)) (node (node (lf 936845489248256136) (lf 7822203205952626606120) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12685058221) (lf 130851816718356) (lf 12685058221) (lf 12685058221)) (lf 1810649) (lf 3285391)) (node (node (lf 12819095695) (lf 7600896322462261133356) (lf 12819095695) (lf 12819095695)) (node (lf 8634058123378647646346) (lf 134154512400466) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085498367919390896) (lf 918844288233209928)) (node (node (lf 15906218149) (lf 918833288486420532) (lf 15906218149) (lf 15906218149)) (lf 50033618231379) (lf 139104127525053) (lf 6420223625954293252120)))) (node (node (node (node (lf 1204363) (lf 6641611576436974796824) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 918834387998048310) (lf 16040452263) (lf 16040452263)) (lf 121510330785941) (lf 3293443)) (node (node (lf 86321394720907) (lf 810733703289798684) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819292327) (lf 91268860657676) (lf 12819292327) (lf 12819292327)) (lf 1126020867820241098) (lf 3408193)) (node (node (lf 10671562899) (lf 7822320299542938452008) (lf 10671562899) (lf 10671562899)) (node (lf 12819226783) (lf 9076897043945958047764) (lf 12819226783) (lf 12819226783)) (lf 1108016365720617126) (lf 3441021)) (node (node (lf 1324083581899038726) (lf 954857687458938924) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 43435743043599) (lf 115462009143366) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 7822122127965194256400))) (node (node (node (lf 4765048839) (lf 810731504266543128) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 7896161336625625464904) (lf 7583703081) (lf 7583703081)) (lf 14564384979) (lf 3457297)) (node (node (lf 81605370723237347941498886) (lf 7896134290838605381660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639129) (lf 81373390077966) (lf 12416639129) (lf 12416639129)) (lf 16980353237) (lf 3391821)) (node (node (lf 1261056277933662216) (lf 963862687690440744) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 47833655336967) (lf 9224317882944665042980) (lf 47833655336967) (lf 47833655336967)) (lf 139104396091565) (lf 878294296514854936)) (node (node (lf 97318121824393) (lf 7822320302841473335342) (lf 97318121824393) (lf 97318121824393)) (node (lf 131406606491847) (lf 9003083080138081812562) (lf 131406606491847) (lf 131406606491847)) (lf 136905775554745) (lf 6641611572038928285712))) (node (node (node (lf 79790579942186610048679940) (lf 7896134288639582126104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1482805) (lf 78074452492296) (lf 1482805) (lf 1482805)) (lf 5973385289) (lf 3391773)) (node (node (lf 44531361882121) (lf 6715389554328785485864) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 129751902421006) (lf 4094124085) (lf 4094124085)) (lf 14967070879) (lf 3424599)) (node (node (lf 1286173) (lf 8043591158634331406380) (lf 1286173) (lf 1286173)) (node (lf 114362699792520) (lf 135253218738246) (lf 114362699792520) (lf 114362699792520)) (lf 1080995317913796782) (lf 900827139401121836)) (node (node (lf 128655344124042) (lf 7822257255745224917044) (lf 128655344124042) (lf 128655344124042)) (lf 14027448525) (lf 1130536563082215610) (lf 7822338300747308433424))) (node (node (node (lf 5033287691) (lf 7379472334386467536924) (lf 5033287691) (lf 5033287691)) (node (lf 134702859460757) (lf 137448081276936) (lf 134702859460757) (lf 134702859460757)) (lf 6241869899) (lf 3391789)) (node (node (lf 1728659) (lf 7379508369780556333096) (lf 1728659) (lf 1728659)) (node (lf 16980091053) (lf 108861583835156) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3482023)) (node (node (lf 1351717) (lf 7527172396562072010796) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504266) (lf 1949806) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16846332147) (lf 954875284275494988)) (node (node (lf 97318390243469) (lf 8043735278220454035508) (lf 97318390243469) (lf 97318390243469)) (lf 120410953392339) (lf 1139548160517701820) (lf 7527028270378879615000)))) (node (node (node (node (lf 872488965) (lf 7527055291976643887128) (lf 872488965) (lf 872488965)) (node (lf 105015105872015) (lf 963870384271835190) (lf 105015105872015) (lf 105015105872015)) (lf 1098999269854716114) (lf 3449251)) (node (node (lf 112711552966797) (lf 7822239228152575868956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 1146892) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6241869901) (lf 3522881)) (node (node (lf 12282224787) (lf 7822338313941447966760) (lf 12282224787) (lf 12282224787)) (node (lf 1564861) (lf 111061680865316) (lf 1564861) (lf 1564861)) (lf 1941739) (lf 3359103)) (node (node (lf 819750800968704134) (lf 981879285223211052) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100949364644900102929465414) (lf 134153707094086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775538391) (lf 7527028265980833103888))) (node (node (node (lf 13355786375) (lf 7600878297068635340824) (lf 13355786375) (lf 13355786375)) (node (lf 11879702673) (lf 8043735291414593568844) (lf 11879702673) (lf 11879702673)) (lf 135804653068499) (lf 3277077)) (node (node (lf 113810124972175) (lf 9298122869240100470812) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 111060204470286) (lf 16711622837) (lf 16711622837)) (lf 16980353181) (lf 3457359)) (node (node (lf 14563877013) (lf 7379481350381815316524) (lf 14563877013) (lf 14563877013)) (node (lf 1468220762757849094) (lf 1359910) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1080994218401956012) (lf 878296495806578716)) (node (node (lf 828759099802173604) (lf 7822347324439237607470) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8781650092566125297806) (lf 134156391448686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905708208312) (lf 783705508455759888))) (node (node (node (lf 110512261177481) (lf 9298122867041077215256) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852171301) (lf 90169080578056) (lf 7852171301) (lf 7852171301)) (lf 8120901657) (lf 3522845)) (node (node (lf 10035389090457605734408) (lf 7822194198753371848744) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8389107765) (lf 90169885884436) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 3440993)) (node (node (lf 103364630315148) (lf 7379517379178834346028) (lf 103364630315148) (lf 103364630315148)) (node (lf 1663051) (lf 129755928952906) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 900827139535339566)) (node (node (lf 11068532865974057410596) (lf 7600959377255090946100) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 14027432137) (lf 14020088509751603462204) (lf 6420169582758764707864))) (node (node (node (lf 13624254603) (lf 8043555121041219354652) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925844) (lf 8707773004689676255240) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8255135827) (lf 3195187)) (node (node (lf 46732801155093) (lf 7896017203845363302440) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 8781559987581718446100) (lf 4228341807) (lf 4228341807)) (lf 1925315) (lf 3449251)) (node (node (lf 3557105701) (lf 900814491930394668) (lf 3557105701) (lf 3557105701)) (node (lf 130306960629963) (lf 130857722298476) (lf 130306960629963) (lf 130306960629963)) (lf 16846315731) (lf 119859854688346)) (node (node (lf 130304812884133) (lf 981883683269722164) (lf 130304812884133) (lf 130304812884133)) (lf 8929206032956583854226) (lf 69827243663455) (lf 756688308737998872)))) (node (node (node (node (lf 2483134469) (lf 6715425574329711493144) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 7896161328929044070458) (lf 1450033) (lf 1450033)) (lf 1098999269854716052) (lf 3178761)) (node (node (lf 918828892453732493) (lf 7822257242551085383708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655833) (lf 135249326424076) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 3342663)) (node (node (lf 963857191877623942) (lf 7822347321140702724136) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 1548465) (lf 130852890460196) (lf 1548465) (lf 1548465)) (lf 16846250187) (lf 3473791)) (node (node (lf 1384489) (lf 7822230230848925761582) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 130855440597066) (lf 114912858300559) (lf 114912858300559)) (lf 1117028513516142806) (lf 6420241635954756255760))) (node (node (node (lf 1368199) (lf 7822257240352062128152) (lf 1368199) (lf 1368199)) (node (lf 16174686381) (lf 981896877409255500) (lf 16174686381) (lf 16174686381)) (lf 16577650899) (lf 3473689)) (node (node (lf 6420178585566483398790) (lf 6641602572536254922782) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1531963) (lf 130851414065166) (lf 1531963) (lf 1531963)) (lf 8523604059) (lf 3277139)) (node (node (lf 119309428007049) (lf 783720901618548780) (lf 119309428007049) (lf 119309428007049)) (node (lf 8486430125394151096454) (lf 130853024677926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574799) (lf 878296496611885096)) (node (node (lf 828759099802157192) (lf 7379517383576880857140) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465229) (lf 9224471046013926146158) (lf 5436465229) (lf 5436465229)) (lf 1702428837122097210) (lf 7822230214356251344912))) (node (node (node (lf 900812294115631238) (lf 6641584557038233780252) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 33538661720085) (lf 108860778528776) (lf 33538661720085) (lf 33538661720085)) (lf 14564384921) (lf 3309861)) (node (node (lf 97316510998665) (lf 6715398561528040243240) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107381) (lf 111060607123476) (lf 12685107381) (lf 12685107381)) (lf 1585318752055656528) (lf 3539297)) (node (node (lf 990895282651824268) (lf 8043600165833586163756) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 120410416455883) (lf 137452510462026) (lf 120410416455883) (lf 120410416455883)) (lf 1657386792527724592) (lf 954870335466537012)) (node (node (lf 11879686285) (lf 7600977391653600460852) (lf 11879686285) (lf 11879686285)) (lf 14027399313) (lf 139105067180253) (lf 702645113209454616))) (node (node (node (lf 1155085) (lf 7895990175650529263644) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9076870015751124008968) (lf 1499191) (lf 1499191)) (lf 138003542139083) (lf 3326259)) (node (node (lf 10182981059645553156100) (lf 7379517376979811090472) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8523341879) (lf 9002956945263654748180) (lf 8523341879) (lf 8523341879)) (lf 892965) (lf 3219847)) (node (node (lf 10773132750418941878276) (lf 8043699245025388494892) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1062963875027697804) (lf 134156391448686) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7852433461) (lf 6641512492847125954576)) (node (node (lf 61026049777679) (lf 7896044233139708969014) (lf 61026049777679) (lf 61026049777679)) (lf 51132995624981) (lf 14093884496544365527102) (lf 6862963498122637312024))))))
set_option maxRecDepth 524288 in
private def p20301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324a36bc45119611b461e18ca08d33126c652468b856630fa33ac6990ce9195e34c86568cb71b7432d46138d16184a33fc68b0cfd192e345864a8c931b4432446b78dde1ada358c6ef0d6119c637786708d9f1bdc36746c98dee1b22350c6f70d411a1e37b86868d5f1c3435746478dce191a31bc6e70c6d188e37986228c431bfc31044df8dbe137a36ac6d909bd1b4e36b84de8d2b1b5426f46938da6137a18ac6950629180e3498314800f180c00346138c26001a302c605000d31be0208c6e99070ca46414365864e0d921fac32907e90fce19483f287e30ca41f84341864a0d0219ec32506790cfe192833e87ef0ca41fb43f986520fe21b1c32706c50da6193836886cf0c9c1b34c7b80ea335204bc2ed012d309e03e8c2698b300cc63d466b8dee19aa34bc31509be316434b4b9d89fe2e72346c68d0629338618a86990d2d337e28283b1007a0d0a1ddc42708e60eec0028cdd86ba1a9c1f643bb884e11cc60143b5877613941da4cdb8ae213ea334c02f0cd1325603c8c9499b301f40e74cd78a4230ce2bb84fa97a700b45e946ab8b8230cc3554cd58a2e07b40e6460d8c1a001a669c20d00760672668c0790191333e06680ae999b11dc1f54ccb88ee0fb2664c037002918263048006998f00d400a47038dce1c0a662c3ed00e21afa371c6f30dc52f865f0835c998717cc2e04bfb80d22fea660c071197f11e41ae460f800e183c3334cb5805e32d265ec1fd0c0d32ee2e08c1707d932e619b869b800e1a6c37f8604996f17cc2a246e18dfe1b8265acc11032532ce13f8192811700740454cb181ea0a9c0984caf809208ac040862c995b08f407243518a860d645ed86e8827b04f4084434f869e13ac1a84cab85e217ba654c3d7094e13b2653c3df01c9175616e85d4870313842728380994b0f0c1b94ca3807202fa32cc4df0cb20592650c44f068d327e226812c993b020c250815499370b640408154993315c419480ed08220fda64bc2a908ae18be26f862f025919a63348190992b08340e74c9381ea127c63f46318dba18c2648c231079a034a647c4a3190a175c38986558dba19525e3c56d09f5197619280ef0ae22f1a30ec61d0cb9306660c855e8c2f1c3c30b86c9080d32360188c72991701f400a466d8dde19b2644c1e503091c660758c688d230c5409786910c7b1bdc31e46cb8d220c52316c13101ae18f437b862c8c37186c36546858e321a12320c6dd0c81321e113855e98eb01ec63a4c8585ba0552641c0ed07e9196632c86d29903137c317c63d0dee1b5a30cc6190c5d196638c865898ff04c4327815498fb199433d824898f704cc07581228c6718743194c7980ea026a340c2630d0218ea327c64f0e1a18ea376c6190dd931de01880608d471bbc3514c7580760052385c231079a157a321c70d0e15154e30e86428aa3154c277855098e701e400a4c7180de0d62607c3ed0d7f001c35f86e70c191bf628283428c3f1bf430f46698cd2303c19a4c6f887a0d0a255c4ab02b931b6184816c98d70c542d586f50d210d0e1928342920f241c0aa4c6980ea005262ac4df18aa101a633c4950b7a318e26f8c630bf9319626f860118c71c5c3694c6185c6056a62fc2e318bb0c141914b2f965e122262dc56f09f51a3e3478314965f0fcc1fa85770919169659783148b47168c27885a498b3187436f46f58c2e1bd2483c4df0c9e1c3436a48df920e0c0446f4c57892a315a337c70d0cdd315e25d8c56812f12d404b815c98af111c1f384df0806315636a86c78e1a1b1a36dc61b0db6137a629c07503951ace36e86b298a30a6c2ca83150c022cbe34687178e321c5a594cb2f08ea2ca2340c70d0d01313e13183150d021c343474c4d88ce16da5ffc04317fd191637986449897139c1aa4c4987ba15aa623c5130a7131160aa82630ca21a0e37b8682988715cc27d4c418a1a13ea61fc2e704760c8a61ec51309f530ee26784889873099461bc1ab030d30be28c8c2e97ff14340ce46258c4a1bfc352466197fe1982353c6a70d7930d63248c338da21c12618cbc50d4930be28284fa985b148c27d4c2b8a3a13ea614c51d1845189e3798626984f0c9c2918368984b130c3004c238a0613ea610c5030b4d182e313860b0cc6063a60fc6b10dde194a60ec70d0c9d306e2ae8c19862a1bb43778692982f1af4380c6f30e01305603a81e501311b3638c86cc8d6b1c6435a4c1384e2062234ec6d10d392f7e00e8bfb000e2f7c3224611800e183e308860e8c2b18543344c118cd20cdc607c6150d3d303637f86248c0f181c0c94c0b887a01040934c0998020cda603c0ef002930162138c03866e0fb4600c69b17ff1bfc35d46a78de61a9a5fec285049918d637e863497f705440a54bef850a109c5f74bf9806600525fbc24b17da0faa360c6d10d812fd637386be97e700bc0c84bf18a4213ea5f7c3ed049a2fb636086d10cf92fae01581ff03252fa60a8801d01fd181e33086070cee09320e2c015038a06225f3cbc50ced2f9612b824a8cf71b9c33d4be386b62f8600386a717bf1bcc3044bdd81b200c403980c297af01cc5eb4bdb8da21aaa5ecc07106b92f5e01e801497ab0e345e9c35d066e2f243524bd1807200525e7c073179b00c400a4bcb80e600525e4c6ff0d352f1e21e83f8978b1bfc3304bc3871a0cda5e0c02f0325) (ReplayFast.packedGroup 6 0x7ee11981fa9caf2c8472ac40115ad38267238e089ca711940a04e51841a0662727c4490982137a1c1c523070508f611e80e89c9b01b43094e4b8a3a08540e74e49805e184a67ec07119f918961c981ff0c49391e1a083d10685391617382729c870d9c1e783689c83151c1e9856881ff183431b867b01fe051c1254e3f8d5a0d7271ec211040a0c8a71dc587056e16326f3c4e309ca0d5419e4d8b8a2e379a13dc3cf0aee09ec2bb8d011b160fda71cc473182f0fac60b85be9c6f15bc71ac5210bb21732719c2bf17ed33c613f8cf102fd38c615f824a9c5f00f41d380c09c5b140c2ba84fa9c5718f4365464f8c9e0552714c2af033537de1ea8df69ab70acc155819a818f12942658d5a818b031400480c69c4f00b41c78cb89c4b0aac0c34e2389f2161c2c582eb05660c8a710c32509ce13a41a64e1f86520c9422d84429c3b0f1c24d86d29c370c9427284e306993866019812683ef0c240b68439099e0fe20fac46108b20d020f8c1f703e20c8a0f7c1ef03ea0c8a6e9c07b074e0d9268acdd31a2a15a2624cc491a2a15aa70bc2391b2e374c6ca4e158a16310a709c51b075a0d92708c45d0b65383e01f828f0339383626683b89c1712dc0ad4d4b806a352c15a81869a97016c6538d4a9c130d541a04e07895217ba625c3d718960e12671c50719c538162f7858c9c0707340e781e303ba380610583229bf307946fc4dff87a6365c0e581dd03ce15aa6fec1e70a6d37ee15883229bf3072c0e68d6f1bb937de11b80b901c937d60f281e7070937ce27083849be3148c185830519b115362a685551bdf08e42b54ded8a460e0c613833f068636e62658db89bd7079c29c4de989a634ba6eec1e5191237546ee818899ff11cc67f4de7801237960e681cb030a377e0c48ddb05be377a6eec2df1bb9378e28e81ca9bc3148c6a881cb1bbf0c1c6eec2350645376e0c482b3030937660da81849baf06d40c34dd583ca322415981889b2b010c6ca4dd387ba15a26e6c1ad1b99374601d8507043606726e7c2ff0d2d37360c282e7030d372e22081229b93010c1a14c158a2e078c18f818905d636421c1c07d06c90dfe1c184e906fd0ba60f18c1505d206226e3c45d0b71371601a81b1032d33762398cdc9b5f01e4106803b0a3a141c6d78c949b87109c67e4dc1839e0b840e54dbf8406090c11f81990012072a6dec20f039536ee28e85070aa936e622d8ca89b6f0e4c1ae4dad8a1a010c6d64db583d636ce16381cc9b5b06646d681ce98f307b463c4db180fa148c286804319b236be0cc8dad839636ae18282ad1b4136a60e78da10395369e1da804309aa0ed41db850d07a2046c1a0462586ba18940584da589de06726d1c4d50aa935462918d509b4308ec17083229b3f11e42e04d9d8332065c2778305039d0ce619c83b29aef14246bb4d9b8a6a14dc1758d99896617b26cbc3d30a9608e42b44d958a1a0cfa6c9c4ef1b2314e46c7c5351b1b0f642b44d8b88b2362626884ec9b0f140c2cf4ce38a9e155467181989aa7121c1b340e381d2038c11b8d529b0b11742db4d8381de10fc2ba83f49b030aec2dc4d7f81e6327a6bec46b057a05026bdc24501d135e622d8469024535de02084410685193e327812c9aeb134c6364d7388d616e2092c7e911ea03d442f41218242002c0924c238ae6308a6b8c20f18a535be03a81cb060e073213dc4a7095a0fda13cc27b063a09e26b6c5690ac608e46b5c1e1039535a601683329acf11b41c383688cb7196c3444d65874e0da2631c4c90606318a6b1c3030bfd358626483030d2d357e2b98bf09abb1c5c2ff4d5b87de12226acc0d900b932466488d578c32194a37cc6ed0df1355621e83f89aa701e40e546f58dea1b4a65dc5f31975354603e81cc9a9f01243164d4d80860d02652c0711949352e01a81ad00c135261928bf09a8f06b40c24d1b833e346a6a2c51109f5350e1f784169a8307fc015818e98a7145c0f68c529a7f1bb438f4d3d835a34da69dc51318b534e628a807706f20d9269bc03503311ade35b871e8c571abc3154d35856216da189c6d50da6186431e80d5062604c20acc15902ba0ba40844d33894a1232698c0bd1a5f0c3c0b64d2d80b20ae40a04d2b8d360cca1acc38d06b134a622f81408c87190c347408d82a2023431186089a4f029c06a45f18ad60c7c2f84d2585ce08cc1914d2389fa2dc2690c2850491347e1ec856a9a3b13f454e4d1b849e061a68cc1330211345e12283e10ad534561e9833e9a270c042d2c5a50bfd344627e8baa9a1f0acc0de4d0d8cf61832685ca5700322b5a684c2eb0be1103e076840f07ed341e23684211a01341623e848309d9340e0108ada9a0315dc1fc4cff86ba1a9e35383ea99fb11d466e4cfb85521a5a67cc13300c133de12b824899eb00743084cf3992617fa678c19f033533be012861099db184433e824899d714642e74c3784ce30da674c46b0211339e135818899cb12dc178815e8413141c10481a90331338e1e982430ad5335627f8b1a99630d74657c421070e0d0a652c475067e0d041c3842119b9328628c83250a0a316a649c6db0e41319e12781888dff00b437f4c5186da0d62622c24d187f19fc356470d88ea0fb237fc38f066d1bde37686d48de7129c24546ef85fe3142373c2f918cd1b7e1e58cae8dbb0b5462246d988a2)) (q (ReplayFast.packedGroup 6 0x3d2a78ac56d18513a9633d870304963c542df4e638ada398a72dcea51cb53d5e18282ca9eab0b145fd4f53871a33f27a8c6671a813d1628b8f4497b311d45ec4cbd997a07326c9c4ef039608146c94f4f858a17cc23c8bfd1d8217027a6cd0d17f93d2e1bc85389e9307b463d8e5b06f2172429c4f47855a0a5a7a2c1ed06f214da795c0131e552fae015806d0c1f183c5f54f438bb216327a0cf2d18720c8a79fc28517d52fb65f68bfc9e7b14545e34dbd83ce0612288c51103ce36f2564c07100da2b2279dc5171e751b3628b8bc68d4f11d43538ea288571b342154f3b801e37960f38de49e7312c420c4f378a12004c6af43b18a12002c1d84e8d84b23a32745cd9b03110ec607583b0867f0cfc74583429e6b154c3914f339a363482798c0eb16113aa62368ea89e5f147c1b44f2d83c6339a52ac0eb14a92abe0758aae9e57146462d4c438a3e310a745c3a71d16374a794c24d03fa3c9e15f8cd89e4b07946094f2383ca0622790c521039d0d6e23c835a9e3f162c6d9cdb30b1134f66e68d3d035a351c0cd818704660c2c6ad83229e3b148462d4f1b8a3a37e278cc4b307093c5e13681889b5b08346d64f118b1a161c15b8d8487630ec473d8f111aee13546974f158ba23c52619c51f18653c56127858c9e2714246af4f119aee0ec405e8e7a9d530dac73f41198016046266fc2891d513346358863e87630a542208f111d2904661d8821519be04646684f11833634b40904f0f80563932786c1ff016110c6629843118f53c2e3078d409dcb3b941264edd88ea1b0c356870d08420d0c1c38bd89d57080c7554a8380d22a0a755c20b1d5532f60e58431857e32f21a0c43106960d02748c3a71bd90d7e1b4835f06c936e6333867d1dba064a6cace9103250d7e1af8d951b723722784cdd3074e36547458dc89d4701c47514f078912173a782c40107d538fe038838f1daa38fa781c2b10b712f4e1c78bd29e0303bc58c4eff8592073a77ec0eb15c53bee35886d49def03bc77b4ef981d62b7a77bc0eb15f90cc6198870c86b31ab41ac4ef59de22a2a779c45b00c13bc600f801d15ad3bbe0ab82e305da0732776ca99003a2b92653c05b194e018276fc3451dbd3bae5db8b411b5e2b4a774c0670c213b9e63e8190815b30340564ee5829a3b8e324867c9dc307f40c74edf8196017a76ece9104993b6e016806d0c213b660ce82ad03313b5e06c805a9dab00b47264ed381b202620dac1b504ca060a604cc0907d13b46145819c9d9f1a7c3618d669d9b0a1433440fd825203f2765c0eb16052c360758b0c9d93083473d4ec7856606da762c199033a0ab40df4ec381d62c12760c67f0e0d03fe07f86c307d53afe23a80711cf93af600d802114a53aee107819c866f109c19b4eb98132026c25a815a8de70da41b284cb0de53ade15b85b89d4b0de47528d38829f053c0a54eb586ca13342454eb389d20ee2758c2e705be3542757c0470f75382e1728e0a9b130da47218d889d5b0c1c0ce4eab86460a2c754441f89c2138c20f4ea98362066a753c23701cd32d603a8cb483e707e40f983229d4b13346b88c7907aa0ee2751c47506b53a8610781989d3f105c74ec4a5095a0d9a74dc4630b653a6612b8d20885f10bc1fa4d67866e359c1f6427b890e354c13d83689bf701d46108cb51bf6361a74bc47500e22f8a74ac441083b01041a0441b883a139c20d4e9381da31a2748c2bf03fa073a747c24d04fe169a65ac1e919693a36162847717ed3a2e6dc83689d13077c10381ca9cfb1afc1f5449189220722738c4511ce1389e0378e268dcf12fc3734e79895a39f2727c3c11c9d352e0d68d4a9b8701c46e14de180fa37826eec3071bb936b66d68bfe8dbf115436f4c8f85ba323a712c2ad1c49399e0758bf8984714646114d7f854a35fa6cec20b1b39038e11e80e29b6336c45ff4e518a2e399a2d5c5851cf1115e22b85aa837700ec72841b983760c840dc4d8b83ce362a717c07b1c5d35560778d549b5f36bc6e84db58a4236d26a9c51f1aa530862b98c209b0f15cc6c34dbb841e36ea743c02f031d175625185d4990b128c6424e7f8a4639fa73dc03f1cf5392e03c8e4a9b9314346e44d4d8a1a35326b9c2bd1ae535ee1f08d7a99b3148c66c4d2d88d234b2655c4b7195530b61938c2c9d0b11b421083f89d07079c0c44e81833606740d581a91c0139fe03e83669cfb106427583849b670bbc6bac4af0bdd31061928c40996b14846d946e3872a07fc65a4491839601e4371448f8922138424746e3801e00240998c591aea0472331c6e30cc539ee2858295033939e617582b71cef17b427385b89ceb12a42f645c585ca17142f64e73854a1a3a563cac715a20e3456545ab855216aa738c0f51cdf04c420386c70c751a4622b82a90d2130f62b98c3c9cdb180c0ecc67103b1306611883cd18311c2e2b68e5e8def0f3437b870a9cd714241a64e6980e211d46074e6783ce0722732c07706cd398e28584fa9cc3140c5e34e5f8a06351272ec57508760fe267dc45719f5396e28a807706f20d9a6abcd5701ad08b6153822c98d70aa422b8c6a9ac713246b14e2b80fe0e12116c047045a38ac0984e598da61b3c21446f58552115c37a85aa9b8f16846e38c20997f14842bb84870b9d1aae03882c508f232fc2f986aa86673924017869f0665) (q (ReplayFast.packedGroup 6 0x160c6b9405785d60bbc02b87a105e221ac1728943059a0c7c18b844508ce11a480489530ff60aa480180a1019e31fc09880830c7e251c30c83cd12a2039e296856a819f0bac17784690ff6119c4a9845b129a0bc44359009059a039c0678c9709862552073c4690ff6119c4a982a920121114327405785e20bbc175886b05ca250c3a682cd063e0c5c07387fb200a1114233845b2012254c4a682a900ae0114074807f02aa194417bc63d193d015e1548c7f028601fc80188bf01d202d402b8933119a0bdc1118690a02b21ac809c143028e22fc267894ea00b0bac172900f05e20bbc4358943062e4012073c31d063e11a402a80e90282039c808c03901d62f2a807c2f105de0bac43582e512864036254900b828e253a804c46108d222aa803c2ef05ca0bac4a182f1028621aa802c4ed200a050c45f500582d2400e0a18147117e253c800c4cf02d928de4a8852d1a3d22ce0a18942915708943fd80f51295089607c80f3100d028e051822501a9229e51b88b3114e125445548b3892e126c4594a37893e128424c8a368cb3131c32c4fff9c3a1a84368409587b602521cdc4c10735379e1f7848a879b0f346f348c1854a23026a7c0f707960a946a74ffd82e23fee347866f03b506e62dc81b9037a08ec6094ff985be0c1c1914ff7863e0c5c0e681c70a3a087205ec07902ce02f40e78dc10595182e1ca81ff0c153fd626984429fe7134c69f4fb3924a126c48c4ee784aa3b9a1d0c3a109d93dee7d9816c9caf395c58c4b0784aa095c58348c181ee04c245ec04b01ad02de07388c1016e02e445e48c1918202d449d4de784620352370c31f064209da176c4cd1bcd055e2868dc91c8e3dea048c00f0266041404882ed02ad0abe08f812708ca0aba1aec3930dc20d727f8cf3b191506c60758133023d06be0d781b10645056e25b82f102b533ae2b98cea9d0f0c74159815c88b311642214d698a3e0cfa66ec06f071e3372608cc111d0d1d9e3b384fa847b0bfc3654095812a08f234dc06f071e00b434d8d689f5b142425284190876391c7bd8342995b03946568fac855f0abc0a04fef833e013a7f6c57518513fae1698ce09fd3002402e4fe7871a3302709c07b1c25333e66786089fcb083c6f14fe3805a18427f0c5051e393f7e079884497e314245f84fdd864a357a366c5090d9931460358c5099eb01a467a4fcb9f96014a7edc03918e53f660208c8a9faf0e4c5ec4fd58bb21622330c66107d9231605180a711893f4e43587d501ee21ca7e8c25517d13f3e2bb83290a0e2fc2305c60b015d3f360d1818e9a1b34341254669833e0d143344fcb8c4218127c5c5731f153f26026878499631b045ed800b19620fb26e5c0411b953f1e25b815e9f8b0aec7e1c23b037933a62318ce89f8301ec0644fbf872a15127dec19b046a06727ddc5eb1c0e10342f74fb988be11941fa4fb78ad21c2c2b54fb588b212bc2764fb3861a048a7d8c2eb0bd934fe019811c87370cb41cd455d8a7e157469f85fe82af05740ab4faf87b20df27cbc5710b19024e0498f969f5b08dc0e54f9387c23e4a0d9c1dd036606127a3c30d1e8d3ba60158ee89f57143469e440d881a3e3a62ec2ab18b93a362008e8c8dcb32dc2f986e49f5308647074ecd852a00fc0cd44b183120614127819f1dcd057608281090962057208cc07902320052109c4271d99081e10982069b7f36fc23a847716bd36fe5b5847916a52ca628e85071b7e153a593cb2908f211dc5934da7876a369c26a8d2f17fd3e9e03e85231c053e9612181849b133a746c44deb8a2e37aa7d1c07d0a46072a372c5c10e061b927cfcf9f091d1b8635286e1196d2ce659a8b3908022b6a7d0cdf507053e7e24584a707053e762b585509f2306a47c84f95859e3e527cdc03b032d3e6625b815c995732ac25b8c5302b93e5e25a815c9f2b0a8c34641018202056a7c9c24501c93e460ee81849f1f15c41fb4f8d88ce16ca6c4c4591b113e2e28c85ca9f13129422c8f87899613b27c2cce90b153e0e252841109153e0618682969eff0aac15885889efb11ac15e85b69ef713342764f7980ce183a667c627199d3ca613881868327199c33e8f2903253aae2858eaa8ddf130c3774d9d806a36725e9c06f17a539c624f8e708c4b01bc3124f6380ea3d8a7a4c5151e9130ce1938c329a7b00d469e427b8a3e09ea6a5c3211a95085e03c821699bf00cc66f4cd78652335a768c50b1da10d0628483409d77141c75d4e8980ea3a226acc0311ab13a562848e949eef18c40694c8b864e322a5ebc32517ad3dd610785070331310e1938c429bff37fc2a74207840e0c8a624c24318913dce2b78513188136b603c8dac9ee30c946394f6f807a31ca7b6c5d90b95085e285803b041a3b4410b4f6b83ce304a6fcc0751bf13c6e03a8f1a99930c946644f6980f2073210bc1bb041a085c6d4433f80f60e9c01e833e98eb0c9c63a4e91807a3a42784c07b1e113d9e1758276988f17646234f658a2638527b1c5211bf13d860f38f5f8bb214d27aec2671bad3006094812087d30e346e14335805e0fa460083349b8b0a246e24f438ade3d0a6cecdcd035a351c0ee8d9c9eb71a040984f59849e091c0c3819f17e539860c38189035607ba10bc291042e06726cecd9d0645146e28d8e609977109c65d4c2d8ada30b27a5c52303da) (ReplayFast.packedGroup 6 0x156e1558cd91aa237c4692453f85560a5c18b827489b713dc26d45378a2e379226dc1cd1bbe072a263c6cf0e3912f628f856f18810d56020841d0362047c09b8354893334bc0934465806633e222bc03302660f7a13dc07d04f50f7e030805b07be0d320acc43306961072083c159020d114e03480170c19112e26e84db0c9d10d61728f9888070b7c7ab43ef993602046ab43e184863edc6c043dd8a32153a1e6c29d031a0a1a051c3cb01450f261e583c90f4e09144c043bd806a3aaa1ccc2cf0b7a16921a4c0eb17a10d1e024829f08aa04ba170c4cd076d0aa6165830703950a8601381a3050a3b9a118c28519d9089e1828da082870b94191412b8796115402482a501e618b2041c08301e6292a088c00d00261354268811e821f0b84073c2c906450346165830718a5033e2b88411190502d626283c10db5027e2278c5480af0bbc17582e505e20c744a1886b00ae0ef427580cf1296127c113809f0f420f7c1ea8945129202d407888ab0282039c02286d50d460d2205ac2ef05d6015c04f87a1019e252c1ed83d5062e0b944a182f110d6089c24f84e5077a13a405a86d30d92051c20181432006253c1f288bf0166122424585c706c902d617782eb00ae027c3d083d5021d027e18b82f105d60bbc172894310d6400c18b82cd063a0bc417582ef05ca250c02b80cf01a2027c43580a1016a043e1188948816b0f3c1e9894712a2020c6488c9c813f21ac113894b093e13941de84e90e9a027c08689070d26020c35a8947028e0f5c0a19003129e251445f80a1021e044c597894d06ae02d41968398813f21ac113894b093e13ac04f81410ff613ac1de89070106251c1eb9003128a02840888312813f21ac4a5849f077a011404f89510daa186409583cc813f032c43583d9128e027c0418a8681a321ac455831d09d603c40a08045062e250c113894b093e0ef40688083128e0f5c1e789451292039c36a86a3116622fc089894d065a0d1a073c4c1098e039c4a640d19296127c27283bd09d21d3406884df0286051c80188bf129e044c087894d165e13041cf8948844f252c22884470ff625340a180e7822622fa067c05705de0bac073895107ba2514113845308aa033c4a9422785e20bbc175886b00ae039c4a883d9128e12841e9894907c21e841de82cd044e03c464e865709be08c62628954844f0c5c17582ef05ca250c178886b00ae0ef4073895107c21e841ec89470106128418e84eb07ba251408880d107a62524274841909be393c25e894d07de253a068c63301a204ae05090028223011402481410ff5039e17782e505d6250c178886b2016015c27584e905e20bbc175886b05ca250c0738953022216ec2f085dd12aa0be409589470942089c6a1894c82570ef41ed83cf0f42252411884c50ab9044617782eb01ce254c02b812b07b61e8411883cf12920ef41728943059a255417c853f200e306c45f82a10552250408887fa82570bbc17580e700ae139427482f110d6251c250812b1bce179417782eb12a625344aa82278896015c1de84e905de0bac172894305f2159a095c2ef0aae015c27485e90a2e14da073c05709d60c7464b40b5879e252202bc2eb05de0bc4435831d00ae127c4a580b512a6118c64b40b585de0b94175895505e221ac02b8499129e127c4a58f890942251c24982cd063e0c5c80388bf099e13b423287fb146e25342c8894305f231ac11882270f4224cc05a816c80af0bbc175895505de0bac348900f09da015c231843512a5015e348900f09da111417782eb00ae2514073895107920bc443582e5059a0c7c09589530b2614942f085a90986253422f87fb1156043458585f50bee115c37c855a8b53149436d86f70de21e842ad8c870a7e24cc4a48c7b1bed04ae222845d08d625343fd88ab09861b4c483863d00fe04ac022804901d21e822c9c2ef05d61a44178886b05ca250c2c9900d09d9164e17782eb086a0b944a182f900ae251422980e712a20f24178886b059a0c7c18b84e70ace253422f87fb115616a426284c9129222fc08d89410b2631ac11882270f4224cc05c90028b530aa43698cfb120e18f4118807f02621e8402280e88acf130c2c886db0e421bec2fe85a90b7615e42f4443585de0bac02b894501ce25441e48691095e3ed4276894d08ca130c2c886f50ff502de02280b681cf0bbc175895505de0bac18f843501ce251a21ac6910ace13b421a82ef05d618bc4a982f110d6327c26484c3117e25347da845f1156043408d89410b262baa64fc2ef05d6015c4a283c305ca250c17c862f12a6114c178886b0d261c5c64f853d0c0216442c9894d128222cc08d88be993f0c7c2b4456785de0b94175894305f2015c4a2862f12a6114c18f84b30bce12a44a38567129e0f0c29e85bd0dcf12fc679443585de0bac02b89450c5e254c229869105ca250c2c7843509da12cc25784a90dcd10d62c782ef05ca0bac4a182f900ae2514317895308a60c7c2b4856b0a7a14b44a383c318ca130c21a894c8c5f0bbc1758057128a0bc4435874d063a0c7c2b4856b0bca14b44aa85b91ae616d44a3844508c611743fd88ab1cbe16641e1894d1282130c14f862e8dcf251c4a5894f07861b9a64bc5830b711a4617582ef05ca250c178901480af0bc417782eb10d60b944a1900f00ae404c27640cf8ff6)))) (q (q (ReplayFast.packedGroup 6 0x194431e8d7e86c728441238a1e828b223c4428883098624140a24225893e130c48286010e361c7460e863d044a03d40ec8155010e2702112c8251046021c43c41d981ea16f2096c9e11112270c4f889d909420bfc261812c828f2c1c72b4145893604b61e18c64816f16042b4853d0a5614bc2968d730b56163c2f68e750926139c25784b71b0216e4086818306320a641b1812d044a02dc3ea87fb1012201c40588ab085102de0a3899510ea25344c5899112ba0bfc16a88ab08a212fc3008c65045a1c7439183bf0f5618f467081450dae088c05b4147889a051c4aa886b1282112c45581d8828f04340a3887310ee3f4c214c3e70851051e22688ab0852051c2e1c95b098e263a0a3c14707ce257a0a3c44d0b7a18e438b82cb0896265c0a3896c844b233446d88cf11b221743f288d7044a111c263c44b03b33cd42de412d8a5614b42978e750bda124c25784b706c60a640c1810d0b1e076409688fb10be23dc47a81250fd20b6404384c3088e1712096c12d10ce219443187d307ce03dc214cad904ae2bfa096c2d30a7a021c21480f902aa193432887170c7a04b43f587f50fee112e17f8c24825b11440964429924e240c49289290fe612fc17f844d01e6112c63241d98a5614b42978e750bda124c25784b706c60a640c1810d0a7a149411485c303b20b4c0b88429010e076c339866f0caa1a3c0aa82ff01f203cc41c442982e20b4c114853d1cae225c37788b083b3163c0ec888d1116222444084bf088e0f9c17f8601098e10a20ecc2990632163c16c808703b2055416589050ca6338407a872313de12fc3004653905a051c41041d983b2194a2e1c10d0b8627dc4f889f5111e20bc22384bb05b2021c07a85c58896241a2e1c22902e2170c45d88b511721f7c1f380f715b1170e169808703b619cc32a815501f203cc42a4363830604341b18a3d123a22b44f38983147e28e40b886e686c70a640c1810d0a7a1c8436e8e6506ce0d8c70980091b2e3e4c76888310b8a170c3e7808110da266c4e089e1031a2ce2436c17115191f3e3e787bd02e2395a418c22904561e5a390c10d128e21c44bd897f044a25f41f38afc8dbb043436e85c30b8a0b6439089e313822784412823d088e03d431e85bc8e430b640b88721164e28ea390c6ef141a282c373c0f907ce2b622e1c91911e2170c48046dd821a08a448c88f11236245c43080f907ce2bcc23c8b008b8b221445488950b870b4c3774581863e0c8473b452b8ad60c7c2f5449785ea13ec2958c290ac50e6604086dc85eb0bd42db85b509ce160427d852b0ad6158c18f8519146d0bd6190831d05320af415b82bb056215ac2b485250a5614b4297853d09f6060c2c08f8d0b66139c222845d08c617b42e285bb0aee170c43683990dce274c47d89dd13ce27dc4e389f505a20bd411483c3092e12ec34b46e78e421b9c5048a0f1432284c41e88fd142d1c8648e89311252244c49788fd0fed1b9e0b882471442289c51283e716310e6645383990dce0b4c261872104521bbc47c8a0113f627f441888fd878603dc62b48f985f235747ca472191f217fc390872319c2088447e892b9256125c24d89269257246c24a891691fb1b6c05a83c3122a365c47148f985f20bfc47e46e7898624142ff87210dce23e4478849707861b6a373c229098624142ff872319c20b44410804d0dcd241617c82ff13791b9e26185ff0e3a18f409743998dce08a41cc89f313c6274425f849707860be416886968dcf241448c8fb312560bfc1e186e687330b4c114896313fe285417c84bf0731258e17f82471446287425f849712130f0c34b48a7914e28144ed82471435229e26188a7137e272447782ff05a208a42d248a7914e242412388fe914f0b4c114817112c6229c3778a0292c71bbc50348a789860f9c596859513f20be41cc486d96162634453886d12c622ac5258991028e25aa525c4c3165e0f0c52586d3100e235c31e804d02612c2e4b08955048e25b24c6c98d12c7255c4a2824712c526364c68809131623644be8991129a013424d83c3097e3204460498d89862cbc1e18b0b01e22634525c3c30936292c62b895e9497130c17f8a4a96173f1c03f8b0a965f25644b28247128d2c2e26183c310f226364ad898d05fe165424b8c6490f30f0c34c849b1df521b6436887110de21e4453887505fe0f0c2618a4b8b2a319251bc5ed0bde16046a249818b92381a2fec3030bf9254e5a7802f167522fe45588be870332a4242838092a315bc2898f6c8df7110428486fb1b05253e1388c131e523f142c543ef84560fba4a1c06917bd22fe2c58d7d1fa522ce278858a8e9b114473743538ae613ec28483528df701040fa8e088df304cc69f43a1875e0e8237ac4ad09d91bc6013864708a502e61ea80b88d9f11b45e946b58432338a348c2e91d71195e74a8d2d1b95193e3278a53002e2a1a327c01d00322932317cff9031117de0378db6815b019c01280cd015a18122fac1610842049a2f4c07b1ac91786284843b07f20d0e1fa83431c8e133425281f509d9177611482d30629171e27584e706f916f614f812c8b53145c6b5459385be31722c8c4cd079e13b22b3c23506420c6c2908da887bb140c1ee455d98a63d146cb8d38885f15d41fb83f508f610b4276440b881610ba05cc0b91d4d0e9628283a51bd9) (ReplayFast.packedGroup 6 0x126c1e18b47065a235449188e511e60b4c11082a5016d097626084c31245096e24d83c30fd21fc43f287f70fce1fd4262822105a60c0419686d30d2e2c54364825b04ba101a092c5251efa08f411285b70b6634d418e82990af2178c27682fb078612e41e483710936027c19780f100fe057c09280f701f21f4a1b8c4b902a624a447388f511ae0b4c11083710d2d0f2622784550fe50dc624d892b1206132c3778fb285f712e40a9891711e2238c48a88d31202247422783c104420b4c37786971232132c495429d8146119c62683210ad214141a6425f81460894121856b0ad214bc28381d2818b028c1128f7d0fda23bc15280c5121614b468f8def0ac6087c18f823f11c214f42a388d11226243416983010d1a1c5c25985ef098a05ce2dd85fe818b028c7be87ed047a243c2288225093603142b585691c8214bc2a48172847b160c74d4225856e16142da41d3857606240db417391a2243448988e111de1fb426283bf0602035611082a5068d031610f8321047e08e412282431b0a16dc62688e111a22444222846b11de1e543f682a505a60f1c48980b78602130c34b40a38b1e166c281850b0a1216742b48563043e0c8411f8239048a090c292852d016e16ac2c081830af216b42c185e3069a13b425c8225014603140a980d511a223bc48788ff12221e5414d844a81ab054c06284b90786035446b8925120624a447388f508920a6c16986970dde24ac2a084cd123d054e46f82ff05f623aa06ac49b078612e404f80f109ea0502062c4b91216245c3cb88f111c62474480891911a6113c1e5829b05a60bec34b86ef125615042668914814712e42bc8183063e087c0b980d5053a028c0e982ff02a625bc4a387a712fa0f2449c844f031a2c4411e849512fe133c26680c5118a25e41968ab2847b094c34b415385fe12e424d81530f4a25d449b83c7088e1b6c34483cc82a7126c14e844f0786027c36d832f0d2e03c40a9868900fe057c1e68868834f0f0c227849b034e027a0e9c29d132a24fc4bb898312aa111c17d818d0786126c5888c55034f097c34b40a38972028c0d389b5092e279a0d3c29d034e074c0b889a10f860bec1b841d387862c440c6832f010a1eda0d3c49b053a1f344ee8a3513620f1c169844705f61a5a051c4b905fe028c0d381d30f62125c3dd41d389360a7422783c3068e1ebc0c68b11065e074c34b41a78f7a125c3d940a385fe0a7425c8371097e0f2c02581a71336063458880a303a6035c31486850799028e1e5844f09720c5434b8631092a028c4f284cf1185069e025829d05a605c411e866b034d12fe4ea849713550dc624d83c7010a0cbc1b8844713b60b4c7fe4371810a0f1c36a86db0c321ac42ee80d306e2266405080a706ae0ed44eb432f8936113c19740d581aa1ee44a089c1138a26fc24d83c3010a111c197c6d50d621a6206ac2a3097e25744ac895712c21e8c49a844709360f0c02583011ffe387436a8c65013e1a5c197866b0c3203ec12f81a501ae3de406a44bf85460b4c0b884bf089a26944d1849b0786113c34b8b1f0bf22c9225fc7c91412283c1e5804b010a1a6431580d6889b0c0434781d78cde075a0b9c1731426256c50589a70f8e270c1698171010a0c041518ffa82e7060c226894b133e06340b98b10889b113426387a9009612fc27ac03300bd131e1698171162206344dd87b505fe0a74025823d0d1e19ac33781a503b6063404289b2889b0a744b98a3114521f2c4ec82d305fe02147fe422580c6089422681d9097e256c4e1817114ad12fe52b8a5d031a24f40b8899e889b113426384bf054e13d43d287b10f761f3416982fb047a1a1c1e644f5809a2992263c4bf0f461ee43e28171009a295a25fc04714c911362268811103e20d43fe883b106620f418082a309360f0c16984470d2d1136226877b0efe1df424bc171031a2c42226c29d059a208c40a88471002210417d844b888e0b4c24d83c70d2d0b360258a64844b018c11282cd0fca1fdc3f587e90fea1fbc3f682d305fe0a6c223842989362422166c45105ea0b34467890111da23fc1b1c0851a9d0bd622887930f2e1e5407b849b07863152166c2cd05e90d1e169869685eb0a7c22888d111de242c48982d309360f1c6e742cd879601241a38a570c7e18f430c80d7059a236c042891c859b0a7c228823d1c3a094c478422591ae240c49487f3121e1e6447a829f068e0b4c31e823c83b307647e487ca83b3012c0238844828b24a40c68a12816f140c2b18569047208fc2ce859b016d04b659f81a314f502de2ec8d7309de072c004800f0245015e17a80570ae6125a02bc2f50b1e16ac24b84f50ada15d42cb85991ae614ac292852d0a5e16042b4853d016e0b3418e82e505e216e4222846308ce04340968057028a055407c80f70fb905160a280f902ab2ba45708257031239520a2c155028a22b43ed889501ee131a0aac893048e22720a2c49b0786051444d8247114105162618c6505f20bfc448405785e20b94166805702aa051411289e7105e271c4ee808703b2334434c415593c6222c41589db0936021c07a8699183e0552096c53d06c604b44f6436386c6225c123889e86c714f41b1844b01e610a42e1444b908a2154425883f0786130c25082f918c910a629e80f3085228e42638a0a885303cc250808702aa)) (q (ReplayFast.packedGroup 6 0x19bc07281da814f115405340d5809a11541148223014f24f449c893b126624fc09583c30936154c0ec40859efa021411482230ff1021611e82251efa021440d880f103a205c3fc8819089e0a8c1e1849b098a0d1c19782ff05f2021c40888130fae0ac462f4085847a08947be80a7163602140b8880301aa201a042c829104a0f0c58d80d502e220bc41384c5065e01fc04280e90efd035624d83c3089e1fec406880505460c0426281a704c21a5a053c23d044a3df405387fb1006201c406880505460f0c227849b06021314197869700fe0b5416787d5086a1ffa053c23d044a3df40538829105e209441383c3098a0cbc0728062814f3df415182d302e22c440c680d5014e113442a40d582e20b4c1518f7d089a2132053c44f1efa0f0c24d8b15014e20f442882b1065a361442c40a78602358405b8697098a213c41b811b0fc1027e12f80a3044a01dc2b5852f03060a7411e852d0ad215242928e41018a3df404f8045014e0a8c09280d5102a20044228849108621041698171093613141df83011efa054c34b866b088a069469a818d106504961148223126d03567be8225047a011405382a301aa28a44b78a2b135604ac169863d02a503567be8225047a011405382a301aa04ac31e8125135a28b44b882d302a504960958553093611441df812503b226c2092c12b0c7e19b422882a302e607644bb8171024a06942bc818d0b6a0ac450441d9898a137a06ac06312e60354072c07f18ee03920b9c553025628c44b983011fd504ae22888c0814f2764411899913ba25144eb89d508a20a9c1118301077e131424d84df0d2e154c16c82d10262220c4e480f11c15027e292809f13b2208c4cc89dd13ae275422883bf098a126c34a84df0d5e18cc05387bb1af601fc1b940a78446011c693409f8a4a027c095812f12e61e944bb893712e225bc22880f7008e029c1df84c509360c4a097c171163504ae2928d7b00fe04ac11480d4825725cc4bb897112de11441df84c509361a54357837281ab0a8c169817103b619cc33886b301aa28c45168a2b077e126c1b940d58c060c044d789ab135a114424d83bf098a1b6a04fc2a3102a200442488431082088c18082d302e2027c3c08d7b00fe3fea04fc3bf04460a8c05380851eee177203bc0c5053a097c051823d044a3df4278821f063e0c8411f8239048a36142db85b50306018c27384450af2027c0958077054604bc40a880110920b4c0b881530d060354131412f825e09740ec412f825e04940b987a4825f0a8c51889af12e60c042ee8641025d05ce46086390c7a1c5c092897512ee24dc26183011c3a05cc4b7412585460b4c0b8812480ef2764411899913b61eec4ee89450602130c06a8047054e13bc098822d0c7a0b4470e89c913aa14b42b1837b070a26042a3807706d104ae2bc812b03b20b347578822859b0a8c12e88010f021f640b880f9093e0e6212ec2a3008e03dc3e687b10f4a0c041698171189d04ae2bc825d0f021eec09587a484bb043412e829913b2208c44182a705b2020436c429982e2294414c88a301ee1f6214cc0f91fbd09760868801128a25dc49b88bf10de0c0416a822c813f03140518f7d044a08f414e83211b0a097c12280630b6e139c22285b50af20b3404f40d581e2056a04fc23f048a08e418f80d5054e013412e812b0f861efc3d787c109860c0404f80f101ea056c3c5409f8262027c31c87bd0e2e05ca12ec7a90f421e7c3d587ad01ee230426183010c721c5c04f87a702e714b42b185ef0a7a05ca04fc3c30936027a0a9c3010d9504ae15382d302e204947ad80f101e6056c3c7412581ee1a0446040d5848a08e411f831f043e1e1c3bf87850ef61df415182d301aa14f42b087890bde130c18085bb0b4903562b1852d0f121e0c26183010851031614e825f014608f41128f7d018a03541908d850b6e16d42738579048a08e411f8321063e087c18d83c9024a054c1b583c303aa04ac292829904ba23ec46684c3010a0cba12ec25b04b90a663bc82f509861e7212dc08504b5097624d83c311b61f9426180f7013d096e24d83c31a9e1a643fb86af09861a520eac8d90fea23dc1b1879a82a7087c18f823f0472091409283c902a61fd448c88f70f3614b47158d4e82a7091411c823f06420c7c10f831b079204ac29688f111c61fbc4698797054a03dc16983cb1a9e247436f80b700fe2184255892a8257060c2b185ef0a7a151c28285070b76097409588dd11e623ec0a98792825716ec0ea825d079204ac46d88cb0f220c0402485ff1e6a23020eac25d0fe21fdc3f3877902a70f04053830107361adc2ff412b85a6018c1e482a50256248c3ce832d0092353c53981d514b104ae12e85bb0b4a0a5c0a9412587921fcc47388f511ae249415282d3024a245c29685630bde14f42a385bb1252097468941258f3201241e588f5054a235c042862d025603c40ad886281ab028c7be823d04be0a7406283c9044a15ac2b48e410a5a14bc29e85490a0a060c09284e709c6117406a891712521fcc47388f5123e235c49283c30602130c11082a5065a0b4c67080b70e461ae449585ff072e16ec1ab848c81ab3df411e83c9044a035447888e30fde234c48e8919054a03dc11082d306020bdc36540d58786126c12d8299125e236447488f712420c0426280d48533) (q (ReplayFast.packedGroup 6 0x3de45284fb1cd63132022c2b71466264c42b8c4d06a6040402a8045116e0fbc3e8408581ee3d0c138826f01e2311c28985d90a6a0f642b78587056e14942bc85bb12a2129c276846b08ba320c27d85cd09120d846b683790a7a141c2b085490956021419182f30612046c0868125893e127445b410d821a101208dc9b9148a231c523892510a6262c11182db09920a9c2d2410d8d8a186c38b87130ba623246b18a4881ef254427184e1188e144c2ec853507b203ce2b785871e860adc242837d0b6e3edc11c8c5281d3133423f839d09d903960208e46818b0a441458322816f15d41fc40a78a4637e2051cc7b1bba314a04fcd031621025610a8079039602540614087808614340cc40838052005c3084077850a064202bc1331fd1012e00d8cee809300342798048808f015c279800d0146039407982e5008e0aec12181d3064601261828eac808f028c02b801300ee33a4233846b064e027c072800d00220184023824501d2056c04e404780ee11ac2338057001a0184051801319d2118c27380f3064e027c0728011013633940418047009601242d680a70a4a17c2025c00d00c206241948087009615e43a08e5704aa0552024c2b10b6a15e402587410e4e1cbc39a82a50091029e233846308d6004c6748011013633940238083001a018422e844505ca13e427985b10b4e0c14191804b043e1d043a380a70e7d021e02587410e4e1d0c3978735053601260248e7080ef03cc03b805701ca021a053c72704b60752025ca6500960134392408785ca004427b82a8808f004c084800d00be06243ad874f0e8a1ca414c80470e6101de04384b900ae0ca40628077064a0d340798327013e028c072818909ee13cc2dd85c901ee17646f7856b0ac615346d1821f0642091429e84d10b6e163c08680a709e613e427b812b02361d3c3b387450eae1ca43b6876b05a60a8c1e38447016d046e227812502360f0c1e5872a8257126c24a8770824b1d2c09787548237324c2fd410d8eb61d7c3ae87630e7a113c1e1849b18c503de04384b900ae0ca40628077064a0d34193809f014603940c480130b6635cc2dc858f02120c8415885690a7a04343ad875f0eba1d8c3ac844f0786126c07b410d8652051c05340f785fe3192043c4ed010e176c2ef85b9064215aa043c05700220394193809f09da12dc04e8329018a004c051810b095201dc08680f70e921d1c39f873501f2021c543410d86520c9c6df876081ef015c19480c50026028c27684b7021612a419380e501ee1d443a9873701f22b7c570847315d903de07984ed096e12a402b80130652028c072818902e203142e882bf02160ca41938b19162e2c9456b8e3908e603e439d40f380ae004427b80e5039903162c184af082d027e259809e80ef03940518057001a13cc15d82431b02074c2db80770ad20864062819c81cb08fc297856a81ab003400984d30239031615880a3048615ac03b852f0522074a053c751025e1d22041c00d00c21ce43b487330ede1d7c3a4872d009a020a051c05705d60adc2d58585044a16e4273845d1a1214bc051818504e9028e27184e7065213e427b8327048615a41918c21060a3c1a04fc52d06f5021612181b680ef15ac2f2832280af015c27780a3044a08f412f829d018a01dc2b585691c821494296852f0a7a152428285070306027c04282a708aa013405380e501aa251c4aa894b12920f0c24d812503b201fc2a986d70262046c43540d5844a08f406a804d08aa0a9c079810d060203dc4bd898507861314095869705aa0b3c4398e0b12d104ae250815b10e503de0958641062a0b5416780f710e2382c4b240f781ee126c3a6826115ad04364c780f715c503ce22a823d044a3df4078810d026218e431d863f0c7a154c38b86af0d8e1a8c07989831312263c24d86d1080e0cb42bc8e11132903ce1808153059e03cc0a2896512ce0f0c24d81d8828b14940a289790d3201fc21a414585e2076a079c2f103b62612072c525014e089411e80d5009a03cc0b88b1114ae03940af823d028a0ac42da85e506460c140e4415f85a60c040eb8e7281e7013422a82a70a4a08f41128f7d01e627844f889e907860c04262815f02e61a5c16c815b111105ce24984a11112318467289cf00fe0b44736415f81e2043409882f10c721c5c0d340f3809a11541538525047a08947be815f0c7218ec31f863d0aa61c5c35786c70d4603cc078810d05e205cc180815305a206944ef81db898a069e2ff85bb195506961e1849b0d32076403f8435139905ce4f389eb09361b44203832d0af238444fa40f382e6279c34c808701e505ce0a982d905a203cc34c88851c16272a0afc04d08aa0a9c11286d7026203c4079815f02b6221a0afc455026203c4112815b02bd04961e0812482bf0f04442888f024b131419740f380fe3394443888f110a0c0424d83c3098a076436986d50cea1a8435886d106de0e3c10040a7844a08f406a804d08aa0a9c05380f31342267c4cd899d0786126c26286d3065e18f403f8087026221ec08dc0f119c903ce0268455054e08f40b882d314ae03944d989bb136e0f0c262811b026203c4079887d05e212dc0af807f03b619bc34782f918c226a208dc2d302e218ec320863d0cde177436981db05f2128403f89a9086a21f2072cf7d00c60b4c0b8812b0c76) (ReplayFast.packedGroup 6 0x36a20d7c20b035d02d621080b4876339ec14a803f076235dc17c84d51a610f2e2bb8342879332e46838be0878f010c28e8ea1041e31242a743c188fa103a1ddc07906910ebe7bd8354875701d466443599c920d621d2c24f049505b621f8c2080af015c37c8c5909a605b21cfc38d077505de0bb8cec873710f41b14399808231a21a1c041087a35540778342872f00ac13a437d9ca2100c0c4437387f6011219ac11d1bd2048a0dac1e31c7904161fd833481a70e540ff80d281eb0a146768611049e199c0c3819f00ed015e02b8465048203d2059cc5902e60c3414b8265012206d2047c03302e604cc7338c59061a016c29f829701660414190808f194d0dc6267817286df00ac30743638ae203bc02083430cb908960f384b0817711046bb8225017605ca1b0c2651bad0d7623e840c85ff140c6c3846305fd0d6e1b38e431e310d4e6578c0e869b0f3c37a4347887a03bc1f94341958e0d045cf838f17290d061ca839317150ce612a8d0c866f3dec08f432f861a400218ac1e71ed10c4e2be857f182d0c06016833685ff167c78185a685f70ebc37e42f98882049a17bc31f04390bd62ba842f09020fda179c2e51ae90bc6162824a847f0e7c11f42e781de302a15bc4f105ce16dc18e82b71c090b9e27888b305ce161a177c03706790b9e17585ee85bb0fe41f98571083d0b6e1eb834c85b313b474e842e829f053c08540e9870603a473f42d59ba6129c2f442d38aee13b4682843907f1055e28683f502ae0fe2151ca6505462cda168c37706ea13b2167cd2316f90b3602083a4854f13f427f8b20854b0a9400f801714ad0a96545801b14990a8e0d18b1a835306a40d58322853f06a40d58e6104da0c8a14ec5171b590a6e27f8ba685330a140c942919daa3b3a145c1eb0a75084610282111a4a3fe47b441578086055a13ac06f0c2105b6099803300ae018412080b3036e0c640b6426f871e0eea131c4271d9d098621086ce84bf069422b4143860e050a064c039019109760f480751fed096e177853303f509160d78d36847f0eac276423d881210b41f840ff80da009400c8e4d01fd08e615c8e28846f0074306422f86da007474b422d88ea3c12115c0c51d0108a615481cc844f1414192856f1a89089601b84411aee05cc09984d51ef5088e2688338844301cc7908cb51c79055e25281f502ad087e2098f84843300ac7bc40958a3a0252056c017015906e615d81b8840300bc30541db80de0d7208cc03d023107662898f6082a7054c6fd41d780e20d6a0eac01109b5055e021815683a70c9c28d41b18056189207bc0f101ed03ce18180f2834f13242fe41a581da102a0ccc01309f506466c58ff082e700cc0d841718a2e37f20afc203165104ae283812a82b7141c7d44155806e0d020a9c51d1d11051e03c8d92828b3e447a04131840616a2043ce17010d04be6c58f3b002904ae005800f1d76083c7f2851d03323b6411381ce824b13fc55e411b86da01ac2398be2821b08dc6b7821c8203141420e40f780423bd207ac2ad036d03ce264816481a700bc60840b588da2f52052c25519d9024e2158692810b133c6364081845e157a026c59112a101167a180450ade17642c382b705ce144c0f0832305921732022cc47008a0c9c194804d12a2129c61d404d8ade17642c38c470a2614d41ec80450102003400980111e860f6428985d90ade049c2e6804d0b25020622e8951094e3e1a026c5611ad901166238951094e011428985d90a6a0f6407984ec808b311c7a185d90a2615bc2e682df0a6a0f642c382b708d61174022800f1ada15842c9832306120482022c56f0bb2161c62389511e86144c2e6804505be0f942898535056e013413981850486039a026c46b09c6129c2448379020d011628985d90ade17342b785d90b0e144c29a8c4707b201142358f7d1f6e254411c84a709da1214629837c808b0114026808106120c14210812081033d0c16f856f0bb2161c2898535188e0adc1918561047225441ec8513094e35b4629800f020d01366238f430ade17642c385130a6a0b7c15b8273009a1584073404d87b23e942b44045988e144c2ec853507b215bc2c38f43056e011402685cd05be16dc1f0818504e5013628985d90ade3d0c02682df0b99013602289511a7615bc2ec858708ba119c2358445188e129c289853507b23d0c15b85250af216ec2e68c61009a0c8c72085931ff215a4184853d01022914523898b137228bc42988b11482284446382dd0442128c0424081824a043404088b7117222943ee887510fe22bc44c885b05b60884042c3c1053e3582040c0f5108e216442b884f0ba602d4389404d843e090c11c8245010a04940498a331326215c49687d1116e0a9c026808105b203d463f40938ba61c3c38887150d92186420280930fba21d4432887f05b60a9c67083011171024e07a884710121e1c3fa8081079622f2042ca45148e262c49289b910a622c416d82a70602190c2ea404592a2021426c84d7088a3d0c13780f1188e144c2ec853507b215bc2c382b70a4a15e42dd84a709da133c2658045148a231c52385d30e121c5c2db858f0bf901161ec8445094e13b424284cb099e164426e84d9056e15bc2bc85bb089e114402285d30e221c4c30c865506fa01fc64280f70202024c40487e3109e1e1c052822b01a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4015804703ee05520d2c32918462e520aac06d1e1e0b4c015860d0c6e1ab42bb8329006631a41d7843f1b0606941fc83fb08da17dc0aa8af11fa22a8a1d7c577075e2e645dc83c18a0a0f2a1d7c5f7080a2e62169c02b0c0a2f141428f3f09fe33b412a8b0715de2c0c1138b0483ef0e3c1e440c7800a011c0638057000a0e645c540c7818e01b401581f708ca07040d28b9e83832bd40e08ba283ef0ca40198c6903ee2e2c12fc509079507de036802b0c0a2f1430686370aee113c5c5843d07960fd428283fb154e3f4457b41a58652308a063c02115bd015e12d85210aee0ca400280330266069402b8c69020e0b4c0fb84e50b9e031c7bd405786560ca40c581731cce1be412f842100ae09fc3344155806e397421d81551f5a0fd21ccc0370aee355421e81330526120c7bd4293887a05ca12dc577078105d621381750e19011e55d804716c1054e6118bac808f011c00283990036008400f800300022d541c784750766300c60284210756096c5268a6d02a60a4c610425b8a420ebc6c38c210562096c65a807502a6081c77f425b984209fc543817305260584800825b1dc90ebe54f8aeb00ea00cc099817318b2399c1868f7b022240043b943ab8a422a6c5738a69170232d403a847318b10e6602383e707a62d1c282832508ea006c00f83991abe0eaa1ccc3250036008400f817507da10841cc8505064a00dc00a8e4705f601d45438133075d0eae54f83ab14d90e661cc8a4c88ab081c77f832282eb1b0c33f86bb178a000403b81751a410f4e1e9804687cf011c00d83d307662e541f38075199229ea1f3c01f15510f4e0028b8b00360f4c00f8aa487bb0a1421843d3875629821d9cfd70d4a2f140bc8d40808f1154566846b07ce001422a8b9b159200bc19586051c4e2f14210852108e2140c6108d8704fe2f040fe83dd0aaa0f4c02383b3099a3e2a238c69b1c4e11240178605181a392437586ad071e13fc5d481ff0bee150c057847108de1bda235c3e7000a1154564802f0c1a19ec5b4829b08fa15bc142846a88fb0f9c0178455000a2b24306867b17fa0a1415f8e3508d733dc5d5445587ce11ac0028acb024a00bc22a4473805e09fc1468293197a077e0ef832288d70f9c20f8467800a2d52232c02f00da1814606839503fe012c5f58cb9016229d413f842102c2386220fc4751c7d0f9e1f3841f171e1176192839888ab140475f837315a50f9e55d841f000a01b41f3842d00ea332422a806d0056184433e84ff064a2ec47f0845c88c70a146ca8bfc87cf001420f8b4708c6105c01583e688c70c94036802b0c2219f463d82bf17ca2ff45d086cd174511765d98e9918462ed222ac02b0c261ab47eb804b09fe29da227cf3f1745107e002841f0536113c228c4ff1531113e092802b173a10cc5b6444d8a022de2219c36d1d2d107e5b08abb000a00ac5aa83e7082f14045b843e7808a0f6e1fd8ebe870314045ad436980e201b4541433b89a20cec1dc409580720eb404a8e12869336d41918e3d0b510a8e284833e84b70afc6754205840a0a62002c00516350816360869d084e359a031c3fb008a395a002c0630009053e1fd83e7029d013600d8a64800b2a5c0268205000908f60b08120840b081403d83270691081600f8069005e183431b8ae30a0209545f48b7107f6011422541c184aa08c20cccc231611064e7338a88822713fc5da404d9576001454b801f1dd210ac5b9811316c2013413d411380fa147c017842b16e601b430486271c92064c767827f084230845b7839503fe012c2228d2b015e044c532418f8a022d9a0a3c0ed04f5044e0cf80331dbd03a6034806d1509013624385730656147c193800f01da06646a98e4306d2308c02684170771001600280639e92112a002c07d168e08f40c5851f000a018c01e8dd3074e17a423682a301d20f5c1ba83db067a030c0fe8113004e04fe27f8a66822710840c740e98a3e0cfc27885e905aa0e9c6e9803d00fa0b340718385018603a40a381c10b9903a612d85c91aa1018e0028437168e0014152806301d2044c0348a848227102c56a4063859a018c074c5091885018e0368063009610ac5dc4063885629f2002cb47083e01f411e818b0a3e00dc0748dd3074e0b542f4846d027e0b44276838107b60cf471780c30842058408981fd040a018c0cf81b7063a07ec6a882bf031e00140a686450d7a0fb20c7c661031d04fe1d38037069610cc19e40e9968e107c09f80e905a2112e27f8b6c827f2d1c0c5803700fa147c275834b195a017402f813f0ace06da222c06d1e1510e62808ac0886f009c0158a4e886b007c54b442f804e297a215c06d085510b627f8b48847b08f45b0442b8056102a214c01f1529107e1d18485184d102e3088298847b102c5a384f1090e3552026c4f1047a01342ed85ca809b01341c24417886e0fc620f83f0881f03bc13d440d850a0862025c1a300963d42205c40b18662e3c6b48acd18860c9c28f84fb0ade2eb45d582851e7e2f9c67b440b8a3e0c9c62d8c3308160b342808bae88170c9c28f8c5b0a022e42203c079042a378a0edc1ff03b510162368d5487ef104402242d381de0b4a1f9c07517f10fbe0ff8cb6816b326405a80ce82bf00fc107815f1d890f8611c81be838f0b2c0e343cf884e389a1e6c1bb19a6083403c8289051e) (ReplayFast.packedGroup 6 0x3f20b6c1ff005617dc0d886a502c22f1465982e681fb0d440b6806f01fa00ac13a8667046200ac03786090c4e0dbc1cd827f02c20b9a118c231170107d65e28f3e82db0d540fa857102d90d1e7128f8083eb03f41a883b700de00ac30986ad0a0a0104637838717c231c4236836b068e07d41d084af1bd50ede07e8351005609d4333806f076e2e1427e8b7a876f00ac118c2311a3601da1d9c28504490ebe2938542875714741304355864a3fb21a8c0fd06a2011c558835104be0d521cdc06f00560e4c786435581fa0d440238b2301fa0a141a8839b008e01bc1aa439b87820d42089c113164505b6192816c86a30d44197822706fb33542258b3086a30d4455d43639a8a04921aac36f163d0d4619780fd06a214142b88d5508da2dbc5ba81db16e50d461cd832f882e2c6a153c2a7089a2c7208fce0908d235e40fa811f065e0d1a07ecb3701fa0cce28683ca85c33c7416ecd2316d9084e66082c50d5219ec74740fd95760ccc01280fd166d03962868c6f087a039407781f7076e0b8426a821305b903f628680fd1a7a29920ccc19916490cce03786130d5a2cdc28680fd066609845ba851d06aa2dba199c351066613f45de433386a2149403786130d5a0d541998b6e86ab0e4c660435196da010c2868f9103ce145c1a88d151d150d4602181e7041e0df475d4349833e36f21a1c5090aea0d0a199c50d078d084e0728212862b00ac22242ff85723a1a17dc079069102ee07580ba85f3010417c42ed89960bb2169c517062909861948cda84af03ac37c422d8a263d7a113c3250d99088e1e882228443142c766404782de011a109c0eb06a903f607e8357087a03bc59b850d1b92039417083b71b4e0d5416e40fd8a0a10f4077836301fa07de02082fb0a0a1074750815f00b20cda07ec0fd162506861628c45198106662808b8682ef13fc5be416d8a0a30aa082cabb07262dba07ec501168102c62828edc810301c40b640638ade011c0318e3507d60afc5f640478102006c00f80b1008e2d8419481a116c200840768ae2810300145aa8081004602c40238b61065201e4603408181fa02040238071020a03b402b8199046214040fb81771771066607e810501da020403880570c2219f4333804704ae148403c846316e605de2bb843f1b06033c17f8bb681fb0414040804700e2184400386670cfa18d40bb8057033208c401c8ced04fe07dc58280fd177107de308867d1c62392a07ec43f1b06048c1fd80fc83330ca412a8b050a4201e4231819882ef03bc0824081808e0204082850102ee01c40aa80ed0aee00f42f08bbb07ee044a0bbc50102ee14942164081810215dc02380710c22199c33e81f704aa08c401c80ef168e17845b941f78aee2bbc290807908c600f45848f370bc1070603c8f20810302c45c78afd04aa0c9403882310101069e09d82da82330c9408c41a1952e2f3c532410596c202c623380b11dfa095423a850108962dc40228e3707f638ca058c047034e068400d8021086a2b8c532803101b201e40998d5900b60d140cf8567042602c45b9828d0566316408281088343011c0d081a788ce069c01783db0a02112c0228b70834f2d1c02381a3807a3dc20d0c43517ae2d1a05dc0bb1991064e0388e490d3e00bc1c6835917862f8469583c3097611bc2248e5882eb00845f04105884204120a9c4ad0831035e0348a92816332d4073822081033c4c5d6404b8a26311c7af836b0aae0d42023c04701de011c00280810162012c06b8021155d035e02580211dee0e3c00d8021003e00bc23a83b302ea300c21081a2809700bc03880131c921ab40258acd1cd2069421380d68097004c007841f0095035e5688c2315a902c655d80b10042001402380811dee0ecc00d8021003e0004009800f1d86295461181931e620a1421884ff1d9502c655d8005008e0204009800f0162012e01582750cfa199c2dd804b175214842318152816300ac03886130d5a3f5c13a867d0cce004c5b78519184602c4078800f08c63cc2058c0710056184c36182d316122e641168113044e2eea040c0b101022b2c0178013001601b406b8b9f184603ac0e040d7805e01b43048627075e11141ca81ff033e0ccc76f80ae81030204058c0211df10206565801301022e7c5c585051e560e02040c02b00da1844333844f1e262e2a025c0710056182431386130d5a09d4374866703fe0e4c02584451e7e031c05880af0a8615140d081a7078a1c7c30c86ed01ae314404041a5871a2f620d1c0130756308c798416d8c261ab45ec412d884233f2063c39318e1011e0238aba80af0e341e4404d993209840674047808e015c026404780ae01b40158047000a04b40fb802b0c0a2f140b681a317e609fc03b80c682db00ac0fb8a74818f031c0b68b5c825b01b40158057008e15dc194812d009606946178605178a068c03b86fb17710696015806d0c0a2f140d1807700960692096c06d005618145e28a7107a60f040c5812d00ee1bec53f43d380da00ac3028bc51e7e0f4a157c2af07e90f4e2bb832914e22fc453e43af809629d2069cd4101a6199c2108bdb07f211b42fb40c794c2012c5ac4057808e031c02b8047075e031a0d2c1a517310ebe1cc8b4682ef2e4c1fb8b9682ab18145e2828502ee01da063c047018e008400f8033065231a454340c7818e)) (q (ReplayFast.packedGroup 6 0xe9c2f482ed1f3d0f765fd8c3519850f6e2848c2c85ef009417b43d380ce102a0a5c329078103e607c814a877b389c7428be0848b01d465a83bd1e420b24122410d8a4604321e8c55d06f904360f6837918a6043463c43cb9cfe309c7218df307710f1e7cf8c26878b148464a820d0592371417d43c1807631ca110c50b052a39ec110803f1f7a0f8419a43178a4601f418b831f043a370217bc06705ed0e462668eb30915020e033808286a70e340404205805e08121a8c477058a32ea102c52300fa0812154cf3f0cc60aa21a4cd8907f10c060168395197102de21f80b685f309fc2fa42f7802e333a11fc67b05e101ee03d823f1e5d0b8635f8ccc84af0b1412b42c3858a11dc5fd42a9872a0fba14dc395060108de034823684af11dc4a14213803a3ba20fbc51500f608fc168836483eb2cdc1d8812c83b7076c59b412d96e6057c1ab805914ca009c0e384ff00d604b454b41bb86a62f820afcb3706ae0164286815f06ae01640dd82a903b7112c20b8f7316e9071e0bc8154838314846d641bb808614346d681bb041a01e42908e0f1d8a0c7c11d81c6836b16fc647814a818f3cfc61880c682eb0a6c595412d96e60f745b641198c22199c33e8462820b38f40e0405980b22d5207dc2271739018e1058e0e80b3016408c806306a2016401b83251f5632340588b3701f613bc2848b6f064a37e4058807901422dcc54b8e67025a19f45fe810502cb0b145ba412d88ea01c43248bdb0d823a8c5ec83ed07d60efc24d836d0722111c57284df17f6054430e82c302ca0522082cbfd1a420afc12781c11ed2375c0da40fb88ea01c476e8cb101f619fc5b7870505ba2dd4162824d05ee09fc5b9856d017711042d3406380b204641a8805900f202ec01b81050a122cdc197837d16de018c0238b731e9e2dd2031c475011e0c9459182851cce018c5ba82c5049a3b0417b4105864a3b7433f832f06fa2cdc78e822716ea0b145fe8b7281770a741be40b19e763232048c2bf178a3b847284059957600dc05880bb06a20244082812d006e1424652802b1e7636f4112805904fe372a096c509064a30f423a8071167a0b1476e864b0cfe0534126816104fe3cec17c410595762cdc01b802b02ea00ac08286ad1fae04b2082c02b0c2a0414096c3b3170104161a48d4081230d440488105064a3c5416e41058a1203ec16e856d16ea0414096821281230d4405d80b1157600dc59b802b012205d62828edd0c2a19fc5b98f3300ed024601b8b37005601c4192817503b613bc16e8b73050a03d42588df901220d1a0edcedd16e6185433f8f3f17fa0b145c14175966e00ac038832505ba2dcc14280f5096202447b18346812309c40488e6681f70c9417040bb9f5602c604781f51b7e07dc0ba8071006e095c5928ab116220b140588b230a1235dc05d8edd070e2b5c33f8f0f19fe03ec12540b1858a076c5fe8b1f0cfe02c212bc17504ae142401b8edd0cfe2dd416282f117ca09546bb80bb08820e1c574856d0425095e55d81750782141403880371dba192c33f8b75058a0bc40a6824d04aa058413f825715d6088c56d417580e2023c5b58b1915722cd4015822316d235dc05d838702ea2b82111c17902ad07de1d881f506a20f0401b850d194a36ec095822303ed0f065ba82a996de2dcc55d83930d5507d60fa8509064a0aa20fac351064a07d428282a986fa34ec19741f585522c8c5588b1f065e0df47eb8f730d4a07d458842a9808e2cdc154832e86a3023c5b0434380e20d42047c32501de3dbc047433380f2079406c8690860f347454c42f78be6367a154cf7306f9023e07780411916023a12fc07d0a463e8c6a8830705ee0aa20abc2c502ad05b65ab84fd16b5023e0478b5482af00ac7a641038cfe093207ec501177d02ce12a806d058a343204fca93003e2c5a047c0b304be03f4047809f078a02cc2bb843d01de0f2c6aa81570a0a11b4081816d15360074573411f953e0074575410395b60074547409f81663d8c07e81030166023c08f809f008e00dc1f283251e0231a2149cb2300422baa047c1030526023a08fc3330165023e0598577011e14346a4408f811e040e05980fd0206193c7b1811e820702cc1a180ed0aee10f40ab8102868703f415280ed08b902ce1a180b2823f3af468540e5964a006c53740b381fa0c940778041002a02cc08f80e5052601d41e2411f81660c9407e804101de005403a83c281670c9402080ef002a01d407e80e5023e3eac192804101de005421e80b3068f2b8c00e8a9685273eac21e8293068e316208fc04101de10f41e0850d023e35321e0c32501fa01040778015078e01d4001800107320e8414283c0878f0c9407e804101de005403a8a5b002e2a3a072c32501fa01040778015078e0394047807501ef3bc407b8a86811f03bc21e8325011d03961ab80e4811f0a4c62c80cf1e8e023a1e3c32501fa0104077801500ea0a921e2ca81003a2ab21e1ca81002e293a1e0c2c508f22ff43038ee50cfa02a45ed8cc0876f079c16e43a194de005c550439b8ae210444a7439994da005c54f436f94ce0d5627e8a6a82f30004142817902fa31f403b4351858a11e477242e7850a12c207ec0fd157509d66918ace846314247ee410381de15dc6aa8483008210f419b83f50732040c09a81b1830e3f0c0c440fd8686) (q (ReplayFast.packedGroup 6 0x2cc5ba40fd80fa14541958577090e30cc6138e4312a20ee419d83f081e701f422580870656396c28a832700f600d40798e6701f903ce2808067152a03cc54e40fd80fa00b47f186130cbe19f457180fd0281045e1c78c50820f01c45ed86c10c220cc45ec4103871e01bc01683bc81e70cac19385231cc6112c72d8b7316de2a5c21380670601029603e8523005a109c148407b807e021c052807b003603cc152826914d103ce083801b01e60a9409f8103022d04fe1c68dc314da03ac110410780360cac1528e5b027d040e1948e9280f701ec0368aba80f7021c03d810315763b54356823916a9040e03d80a5010e2aec03e821b0a02040c5b783010842033c5b841039fc619f417882510a4601f410d818b02062d941628fe30cfa0934016860d0c8e3b54361870508ee332c1318425029a058c14386870e3a18042e04103858a3f8c33e824d04fe0bc41298251005a181460686e91daa13fc0ba81fd033a03f6285827c80f701ec562807b0206029404380fd01da041c7e78abe820f2b2c0af8a4e81fb03f421c856f157e141c10d801106c503f655b8a4f00520d4c55c407b820602940438fe30cfa041c0d2825b01fa0a2c03d8ba48517141c1d540fd81fa3aec13f8cf7170d096e5af841f16d506961808421053a00b45af835316d5041e04380a5034a0a2c0078075055e041c28082c8820f096c06784110842041c08a8ebb05350b267e78b7e855f021c5aa841f16c10a2e10d850105162dfc06784210537389c5ac428b84362d940168b59071e02020d2c087014a14041808421005a069407680cf00ae2d6a0d2ced50d5a2d840d28b5482070294043828b158a01f4291814702060c9c70a86131572098c561428b80fa086c05280870a020a2c5c18ed50602108414d829d819e066214dc02d00fa148c1938b8716d6398c1318b888517148c03e802d1daa0c9c0a38e1504fb2dcc1318b60814b3af40528ae284730e3c6604175805a0e542a18545015e17e460c40a5814a021c0ba806d010e0cac0388acb024a396c074417f88f22fea0bac0b30206183433d82b2816700b405940a5814a2dd20a0c25519da092c13f82bf033635440cf81d102fd029675e80a51575040e0148a4e814b021c01681030a0e086c75d801100ca01f413f8fe30cfa33dc052814119ae3c7457f41418cfa33dc20f8f1d15f1040e081808700da3b5434f817504fa13c457e80ef081e08e421082af1a02133c800833706323ee40a04175810e3b6c33e806d020600b419582550a02092c15f828b068205d4077829a82eb05d40c7429b87922d520bace3702e90a2e65f81751c6e2eaa13eccd715c108e637f830115ed040e04385211daa0a74081850b04720afc20f83811c6e2e7211cc02d00fa098c5b94103853a0afc76d867d0cbe3b5434f85210592107c0818af70a020a6c145829515f5040e081827d03a209fc0e6800f04710b2614e82bf1db619f432f8ed50d3e00b4290807d1aa2140413181d102060a2c14a8b08853b3b6c33e8ed50d3e092c1268be504aa09fc145850b16120a6c582428b8a4208e40098e151e3a2c3414d8b0e8473067419a82390282138c22f849883ef0ca40fb426980ea086a043c08716350706323867b038108fe23b82c507cd086e28e820f1eea3aec7f28dab039d085e2b883491f1d053e03686090c8a11dc0ed814f181d021e0438b4683ef03b466341f58256322a0edc06d05c1021e0438aba83832fd41628477199607041264087810e076a0acc02502b1076e0c581f516a9070617c814c82b3019c0e04087811e07dc5b084ff059a021c0ed850d008637b41d1839d1b62080c10582cd02b22dda0edc50d008637b41c38db103fa062c0ed83e116e60b1423b86e482b3056466f84ed05a20c8c2f3828a83ef29946d881fd0a1a010c6f6838705ee0f4454b41c1819a3f2a0dfc02115b903fe20080fe82bf0e3400d80290791052e01d80ef029600ea05ac08f168d01ee5378b83005202d201dc03b038201ea06dc0db1d7101ee01d807b163606fc0af818e837f05d403dc03b0a42085c1be807b164614045c2815f878a057a03dcb4700760df4213807b078a2c6c0df815f841a148464a82c905f60fb41e684f103ee057a03dc03b078a2c6c2808b7100f6057a0fbc2691fa906fe050818b0a022e847a98eea82bf08342908c9505920bec1f68079079a13c46e085d91efe16240df8f9a822f006c531410384aa33c413e40f38036298203dc045082610540fb848500f500ee5b080f30a1a334c13f803b1d220fac0818ec90a1a3a440c5815f053a3be2081cb17164a3b74162810281e7045c10d8b4716aa03cc6d78b6e81e72c6c050818b1fce03cc3548251047d086e6d781171d920fa2079c071058a11dc1cf8fe70d52191c33d8703029a09342e082fd01e6196c143411787d62dd45a38523042e045c5b7835116e5045e01d821b1ba20eb408b8fc087d32d445af8b8307d22e2206bc07101ad0fbe27984f707990fb615d82b11f350f8620b83e108950a761068bff04fe36c414e850d007609f433f8edd17390fae1f583cd09ee0f021f5c4f307810f9e1598ee317f50f861938f3c85670954178427d84aa09220dfc2b3037e1a2c13e8243045902de07780b6810f010c286808704863452044c06d003205440668bfb1d520222176c03d0a46) (ReplayFast.packedGroup 6 0x5c5714129805e10ba085cf1f057606c2080c579060d036e5508fe7153502de039832303de036a04bca9d003a2ba2041cc470b8e054a020c1c10c19005e02080b5002d010604b802f0082020c00b80ed016e0402020c097002e0ca402040ed9e5a03b47b58fbb021502de05b8d83087e0dc4699410b882209c47cb40f3865238b2051c38301463e7204bc01701da025c6ea810a81470f642a840978316005c1cd81610316005c1cd8f2d01060c6c0ee82cb02b1021e2b283b507c5005e00b807781463c9416e40178106005c1b081b302be3cb403b81e70a2e3dac0c48d9b02d6081c7288305092101de00b8f2d01d604cc0ae827105b9010603e8e66802f005c0f28c8903aa404400b8f2d03ca37546448de10146020c79285eb1e36123c6df814b009e0ed404180a31e4a079413a816d059e063c037898719fe290c2bd852916f1005e00b80831e5a03ac0858166802f3cb404180f1086e03a40208ab916d6298c54a80cd002e0b143028d0d1dee1884127815d030e04a47f740418106021c04b8dbf031601040f385171ed636f40c4816f1b35010607484370106062c075804101e60e841e181c1029e1994794813d033e01dc1cc40f38c1a07045be8aa108662d7a04bc0eb1fb1021e04180971b7e020c0c580eb010e079c28b8f6b1b7a04bc0c440918c0a02446864087886e020c0438a4f15022b1455e80f3156d021e07484370106062c0a78147031a0e841cc82c5050a2fbc0438b42831b184c07a86ad153e2d3c5bd811716b9053e0418307031a0b3c33e814f002e0b14178831314d5025e075808300fa3cb429182290322025c1278271031a19f417882ce831f0e3c1c98b4a831b09d41838ee902eb005c1b7416f8486343a0a7c2c500563ba40a7867d0749059e03c83bb09ee08a40ee80c88217099417f8186819338f419181670191025e0ae852300fa04dc04b84ab02ea3a7c085409780fa148c0b78e7f184e025c1d4834d021505d603e85230956042c74e8f8309ca13347d0412f9b36090c097417182d6366a0b7cc271cfe390c6fa84e1077105ae2b48d8d09d23ec46f540e38a6e0b72064c0790192328c1ea80e282c70edc0c44161837a36f416e4159830a08d472882dc827b09c47948c130ada04f20a3c2711e52304c2b6821f129e06e46d9413d8362253c15d8db2821f0b5c30b85d681a72e146118b7e815b0c945f840838106051c05680b50105031e23680b6815b020c2bb832916aa034c0638c23005e062c056810196e60ecc16e40d386520eea063cabb01da013416e8b6f1b7a067c06940ad81da104406782710b16253c09e8d8481072d84041810f1ec608c402880c71e76079c6de81a3033e10dc1738a6d07322a7c56180ad1cd20c541a2842102022e02063c231064a031c1dd8051086e01c407a8b72818f08c40288325073205645268a6706da058406383bb149d05865348ca106a9056600b8a9682af07bc0c2410f810603ac0208c8b16a9020e5a38b61010615bc7b58f25031605641fd816102ad0416087810482c32db454b836d0d4d055e0c58f2918260774792815716a9056607582711a32253a0abc0eb064e01f4733812f85fe06f2041c02f0a42062c04182dd1b16079c6de80a3044a376c0c481d504fe0a1412783bb025e058403281bd02ae08d433e8e311ca1020e017852103160b740c88d8b03ce36f405182251bb606240cf81d504fe056412783bb025e01940b08d0f048608d40b88e510b8e0afc75b824b0b4619dc33e8421179218441e186ff010505860758133066a12420afcf2d03660d8419141598ae6140c6e34157873218420a5cd1116c5050627e8b48827f0a145fe8f590491020e33b867d178a3504041413182d60c42096c1d7023730fc17840ff8422072a07ec2c51d49020e53c8b8d01062a9a079c0170235031604782ec816701b40ab40ad802e0562055c0311dad02a60b7812c813f352c000405382960002028c35700b100ee01d8000809f0c940208718800f108413f802d000e187c3048627019a013c196805300a20634094823d0155013e13f8067002e001c30f80cd05ee02b40c681611802013a043c02b058a06841a180a90c0d01ee2908454809713941c2400180022c6a01ac25901fd000655d807b0166000419483e50096008401a8ef718d1012e21a80b2800303f4059807b010e00045b08b5500422dd466e826f08422dcc0798ae280030df4043807b016603f404f8d7101fa021c03d80b3013e03141be808700f602cc07e809f00060004098838f027e2d940f68c5303fa012c0c7413f810e02cc03d838f0a2600040f68c53196a35bc101832308ea3014601829308420a2462c413196a62d645ae8395084e30241fd8045070103162858244813f10a400f8131013e0e3c000813f153e3d940088db5018904fe213850118120dcc54e4131803e114207ec0b300f600d4043832b191603f472d844a81fb03ac07b40b381662aea062c1310a160312059c0fd0166021c5aa84170ae2040e077810281fb02cc03d808701fa00d410d8011082e3c5409f40fd8166021c0a0844b010e01ec05984170a2e04fc5e38011026203140f585e51b21031606280fc8283142c09fcb5516c20f3c5b940fd806a066c0d7819c816701ec01a81f5016503ce14a8c58816701f4225808700f603cc0fb80fd15c6)))) (q (q (ReplayFast.packedGroup 6 0x72a04cc0df063e01ec00684f9002213dc19384f3023e08ec121809b013212d46cc853506f613ac1eb8d8100ba168408a859e823f037c006805f00b604ec08f832103e60a9a08fc3250022047a019c00d064a004401980df046608d402d805f034e026a019c03300f62c6c1948083064e0c8c0f4825d091e0b7c093876102f61d4a093c07b06520c9c6df411f85b6026a019c013027200ca08dce23065d0466006832505760af42d883de803b004427b8e3d03d200740e64117802213dc0e78dc103960c140ef40bf801a0044185830d017d020e2798082821b079c28b8e8a811730e40f8808b0309042e0d58d5b030504160ca81c882033e4404a80f59f2203d47288c151c0103fe6fc805281f33e440a280950416394207ac20f1ca1024608e81271a520ad404840e7807e08240ad83230512141c0ad81a90335036e230841881970e1403540bb80fa02ea063cc37053e055a061c021067102ee029820f0a0e37fc6dd409f835a36740c3809f055608347cd40b99f2201f428881e71f46354405b81430356060c1338170816f079c6c78dea81633ac413940ad9536019c55f40a79f2202547d3408d9ec60232002c0070009028e7018095858e039a019c033051a0cd2045c1a903e2339a041cd3d007501ee0038047163501d61608253049501ce0038b15008e2d42037c007163500c603e80951c260eb410a84070062154406185311a2d01ae1b38e0d06c9015e75a836680a3014c59b403d98a60de469c8c79021a036405c403985ea102416c401d85c601ca00cc007065d005e1be80078032029c00c8191025e00e4003802b00d6005c0808aba802f001c0138a64800f006402b80070072005c54b801d00d601d42b78523011e0e9c01e85e91ba604041b58e7918960cf478885c91aa20744028406b952e007400c8057000e00e400b806b00de2dcc1428219157501be291808f1d22374c16a8e79070a13ac15b406b859a2dba02bc019000e0f6c01c4007968e00bc00c806b011a001c2c7829919ea01ba003c02f003201ac01c808d0a4601f400b818b010601bc5b4811f16f601a467a8e490dd236e476780571586001c53680f91eba06cc0e881e300f601445c0839503fe0eba02bc3271e3a015c287408396da01ac00c803903a600bc04685bb0a4601f454b801d16c22dbc0348151046e33d472486470dd236e4767827f0842108c04180ff07962aec236839503fe39f40a485431f7e0ffc2ac8c62810716bc2d1406b80d62d1a03ccb6904ae2e22035c079003201ac5b9820516c101e600c85230072098454b801d00d600bc0c5850f00ae01d6074840b16e501be54a8205153d01ae5a3806b005e2a5c5ba825716c101ae0178a9716ea08dc1628647018e2fea02bc095075a08540d980a28033005c571801916a901165c1870b1711006600c804500b200e40c581e71b7a0624687824304da0c6c11a822d0596394200cc019008a0164035401980e2015c00c8027008a016401c818b00de01d407a8bb480eb023c013801900ea03d41178aaa80eb03d45d6406f8ada02b4037827f19da093c085406f8ada142405d4057808a0164532404596aa2d1c0228057007232240cf8f2304da3c6c03a81e5002e3ae40658abb00de08045b74057808a00e400b8f2304da0ccc6ea8c890316015c687406b8072005c0c58c891e4609b409e4057863602da022cb4716aa00e400b806b008a015c03c801d016101e655081e70312093c08d80da80af020c02b801d00f1020e032853680f300bc112828500722a7c38580110a6d01160f3804501063cec0f381d906ba3ebc623406b80d62db4017822f152d01ae03c8b63002e3bb454c8329005e01ac308867d0cce022c5bb80f50325022e01c8f15027e2dea03cc02f152e0074035836d1c920d64356811718a20e1c082801d0c12188c01c8b651572147403c8407042a04640e88b6901163c54065800d01850416035836d003a0d645b78039065200740358e490d5a045c017851d1e2a2dcc55d8079023103fe03c80ff03ba159c0c2410183663d7407fc0790a4203fc0f1810481ff03fc0c4408d8a4601f404640f983663e8c6a88dd90c5d00e601c812e81a7376c7b340b180d6015a04bc2c508ee076c036860d1a1a191c07c40918572060a01cc03903220b72046c577090e0d6c2e54051803a01a404640398072005c0c58f231baa3224370827705d20b7c12e80d91a1d00e65aa8039016202440138050812300e405880d300d6005c04b8b4d05ba079c79d8225012209fc142824f170a195c0c140d380722a72058c017012e2a7403582dd00af00bc0f3805680a32d340288a6a80af319c04840398072005c1a380b104b22a5c03582dd0122009c02b805114c610dc20082d3057e11d45fb40b1802e0d1c0178259016201ac09440b1802e0d1c0178259020201c404840578056052c55a403996aa015c00b818b1e46375413b82df0072097202bc08f002e02c404b8a9d02822d340358329005e348c5bc8f3b044a015c14280d28283023c5a6806b005e18343238b87058a05fa058c01704b201c41a380b10253024416e40b1811e00bc0a0802b011e0ca409480b1156902466de819f012100e619480ef00722f2a039c0731da5053623a814c821706240858186829701e429b414787ba29b209ec1e500ea343c1208eb8825f) (q (ReplayFast.packedGroup 6 0x1842004c05104e20024032408b82ea0c1a032c06505b9022659b851d0d6901960288b371f22079c7b5808b1d0601946ed810101ea05ac1828eba80c7014459b84f100c60512043c37f01c20d3c043406580a22cdc0f38f6b021a376c07c4053966e014c59b80650112079464481d5007e0052044cb3700020da403cc3ef00f1002e00580908073002c01c408380163f6a03dc00b042d01e600583c080e7002c5e640618016331a02fc00b02b901760058c8a80b7002c70c40558016048a021c00b0239005600580148083002c0e24001966e000455d800b18e900d628b80b6801f077400740339c06014a016c0e700a500961948082801b002c006401d80da088a009cf910a1608aa007c50b0085002e0778b61002600b40058025003a00ec0078007163600cc0bc842b0249002e07780eb000e2c6c0238dbf00b2001c58d8047006a002c0388adf14c22d7c1508e8d16ba03ec5ad400b80b23af4023800b008232c40dd867d004e294c1598a6e80833af40238adf14c201045af4035963614240548b54804b00b400980071636011c01280d700b203ac00380f7006a2a1c5508a4d0083095416280271a1900d60778dbf00b203ac00380f70082298437880348083002c054850903763b74013864b14a60b0c537402581de00b400280eb000e004c1668b1b01ee007400780e904be0c5c020802b0a02055457183391e4e07ec012822700b5009603c8a9e801f03bc00280eb000e2c6c291800f074e0cfc2f482d50546031437982ef1f3e133c06d834b1c5e037402a8121004a34d428088b316e101065568a81047e2b12009c013005b007459b4013800e2c6c01680eb008201c4023802f00262b8c06182bf058a31ec0bb40138a0201c40258047005e001c00980f7010239a475f83531d2e041c1c583890846126c33e8c550a02016c159804502ed0106023802d005e001c0758b55040a00cc0208ae280b7066412b8a9c80832a5c12b8b748067007401d84ff022600cc153403b98a63d1469c854b007900ce0e9803d16d900b600e80eb01de2b74599800700e62c5423b82c5056606fc12a80330cfa19e41fe83ff0c922f6c38082c30b8216fc54885d1005a2d0c0388397025a05345ec8303077e1962016c007162a3d2c21640299f221484051401d805203bc01d802d003a148c5a38f09157500b6077803b001e14dc01482dd168e03bc01d805d001603ac009850d1e3a00b201acadf15263d545af402d9b7e2a5c5aa8b611dba192c571816517f500a6077803b01d60cac095804100b600a4016803500ba193c5b78b5506a62d8202ecdf9018e13bc031403581de00ec00780e2805b03bc01d8041001e14dc095852301fe00d4291803b1f22029c016820d1b82032202dc0ef00762994020c00f0082027a025c02f038d010e0f1822a8003028400e8000808306b46444035986e0b72016c07d0a460102012c5930ab5007605085231bf201f41938035011e007405d80b9079611ec06584eb1bf2027c0478025014203a416e8c371cc603b41308571056e380c2db864f05e60afc2c4824f1a190096016802514bd00d62918df900fa027c01a850d00860b341af8db1070e07f410581450096029c25e83b70215012e327804b14de298c5268a6914a60b141d88477028d012e01282f7152a2a8404b8a86806b02842918df900fa00d405d80b900830f2c1c883831f3e129c0254035806a029c61c85231bf201f404f864f064e38545b980a516c100d62918df900fa027c0538c390c9e3bbc05080e91f22038452f8b4515222b7401280cd08a600d40a886090c8e2d34311828904ce02243c682470f1500ce5fb8b44801b00341f9401d84f63cec046400d89ee37e4006832901062cda006c033001a01ec27c84f30082017c00e404181b2004427b8bdd017a328a006c03301b20ca4041832500ba016c09c813b00c202647fa800d06520c941938b1716862d4c5ae8047084e123c6df8774801b0ca4193800d00260c94038807b091e36fc3ba87770eca1654149895316d201045c440998652003400983250022030470c84d10885016e06c83290106003400980ab1ab2016c70f812301be018605f829680b70034008816900b5017606c8329010600341928011026602ac6ac809b08b63fd4221805b82220302019c03300b60174030809d0272026204ec00d064a3bcc1ef406180ba0c94006801309f2027409c812307be018415882ab08c2035204ec03300b60ca4041800d00260424091809982763df404e809882130a5c1858116813b0ca427c801108363ce420c84ad095e0274722858881330424139809904f1042627c80d58b160cba02ec3290106004427b80d500ba037e006801302720ab409140d580660c9419480df06320c8409c82ad0576035422c811a81bf0ca4041801109ee01760db831b046a36a202dc32901060034009813300b6026c0848ff31c360ab402e80df036d04261948083001a004c1928e1f08b2017408480df1d8d026e62c8f4702e5016e099800d00260c9422b806109c6116c19b403386fa00cc27b81ed1add00ce019801109ee016c0e5409989f2162c175858680b7016c27c84f30132017c191409983f20df202fc28d0232168202dc07b0652003427c831f0642037c04c809b03e608ec02d805f0266388413980db1c09026e008803309ee) (ReplayFast.packedGroup 5 0xca45aa807d1cce006200bc005002d00665aa8523002a00040028009002f2aec0798b75003a2dca00acb55006200545aa8001031600f400b401596aa01f4291801100f611b40188009082215c405a832900e6000400382a5152e0004002802f00d2183407e8b74801709541258677178a000453280271f9900260008007163600241938082801300240058015044e004200acae3000200240c5803d04aa005433b867d178a006455d8f3f04262a6a00ccac304262a7a00acd2116e5002e0048ae30016005455a80210002062c01e800100562d3c1e98a90802b2b8c00580210012003e000818b007a14940028015001e2e04056804a802b000456180e90095003e0078aa1081a2e22007c39503fe00bc1548a9f1dd2019c10c867d0dd21814141828100ea150c6068c19015d002e00080190002062c004856d001e354466c81e1043a0c646f8830f004a002403e85230002001400a800b00d6138c011400f8012000403e8523000a003c7218085002a00040c58317000a0b2c18c8df1004b10fc6c1805b1ca60482007c07d0a46003c03e852300d615b401184e30015008e00483770002001c20c80230a6638ec058858c804700040c5800504bd0056274837500ad004e01b805c80230064000400f80f6120401c400b800200141dc83c68013005c000cb37007e2cdc0288f91002630dc0078025001614840088f1d012a00040828184800300040198015166e004c028800f004a002c0088f1d0a1a30dc0148f911ec615bc01a800903c6070c0118197030200b42c585891ca6015402184d3010e3ed2012c051166e3e4401281ad1b9a061403081c30046065a007c01300a2003c59b400b806a014459b8013186e00247c8800b03c60c8c10580231c1e065c27881811e3e00b66be8d8500a9002e59b80511f22004c61b818904da0c8c10580090046002c016403580a22cdc0098c37002a00247c881e7006a36f474180f50202351c2f281a90806002e184800a8027005400982dc806701e459b402d9b4a0722008c051166e13cc00880290356356c0c3402385120a3c1914015966e01447c8851d041e3aec00a81890b26072200acb370a0e083c76c80511f22078c0f380890645004e0048b3700a23e440f3803501a63a0a007c013001e3c5a004c05100ee2cdc03c80511e5a01440048015166e00fc0318f9100020c8c02f802d0026082c1478e0f026604dc7be8bff09e6062402081e70046162478f85db010e04c4276402380a200240b14015863a04d402f40098012014459b809f0a6e3e44132826b0646082c138824f00a6005401984ef1c1d005615f80490496005433e80230116))) (q (ReplayFast.packedGroup 4 0x2d1c02c80a914c10016002800901ae00040238dbf09fe1404001801d000e2a5c00f823f001a2d1c00d837d044e0e0400a805914d5003600e8001005e39243088e7d181e1b0c383867d088e0032004c00900d2003c54b8011064e4042007c00900da00040c580e900760492004c4ff0a02000c0008047003a00245a38013002e0314078800f0c22184c33e87050d86007c666800d088e332a00fc001008e2dd2004c07d0a4613fc28080030002011c00e802f040a392430886c30e0e3b3c33e8423001203c45ba800d803a11dc1628ccd05e216fc24e810e80130c9c0008047000e2b8c00482b30a7a05dc0228198800700040238007001a000c072400d803e00040238003001a2a82001c01d058a140423b801f0042000c27f817d05e219f433c86490e0206d200ec00516c1006e0548b5c803329ac0068a9c802f0b34004401580e2009c00d80811d7e331474b81c7077e111c260849b012500460188008801f00040158aba800b005400280b50022013457180110ae2001405a8015001e0084081401595760ca4041400f80de0002002c001000e2c6c00880190822360c0008b550a4600540088019019e005c2108005016a00740bc8023001e0492011c28501661b8c5c1401d80022d542918015003a005c05a800714da044c00d800e803b) (q (ReplayFast.packedGroup 2 0x1c58d80030002011c00e80090896145c0028c7b01a207b4172853906d6002c5a3802f1d2e2d52005c0050896314c0fe8c7b057e002402c800b001a013c56f400d889600140f6851718f6000402380d105ca14e41b5807f0a02000c00e80a91d2e089c0138018800b002400080d7000a163c0e3804b004e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20301 : (runProg 6 (evenMask 217) (s20301,get4 s20301 0) p20301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h34 h50 h52 h66 h75 h77 h85 h89 h98 h116 h127
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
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
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
  have u13 := (R (R (R (R (R Z7447 u34 34) u52 52) u77 77) u98 98) u116 116)
  have u25 := (R (R (R (R (R Z7691 u34 34) u52 52) u89 89) u98 98) u116 116)
  have u9 := (R u25 (R u13 (R u1 Z423 1) 13) 25)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s20301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4956,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u21 21),Z5658,(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2146,(R Z3236 u64 64)⟩,⟨⟨Z261,Z5115,Z261,Z261⟩,⟨(R u25 Z1362 25),(R (R Z6891 u34 34) u98 98),(R u25 Z1362 25),(R u25 Z1362 25)⟩,Z2332,Z3564⟩,⟨⟨Z497,Z5354,Z497,Z497⟩,⟨(R u32 Z1581 32),Z7277,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3869⟩,⟨⟨Z920,Z5477,Z920,Z920⟩,⟨Z1974,(R (R Z7764 u34 34) u98 98),Z1974,Z1974⟩,Z2973,Z4741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1203 32),(R Z5737 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2189,Z3352⟩,⟨⟨Z300,(R Z5147 u127 127),Z300,Z300⟩,⟨(R u32 Z1420 32),(R (R Z7000 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2363 48),Z3654⟩,⟨⟨(R u75 Z561 75),Z5391,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1652 96),(R (R Z7528 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 (R u85 Z2725 85) 113),Z3885⟩,⟨⟨Z990,(R Z5520 u127 127),Z990,Z990⟩,⟨Z2009,(R (R Z7805 u52 52) u116 116),Z2009,Z2009⟩,(R Z3047 u127 127),Z4800⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5012,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1244 96),Z5817,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u75 Z2235 75),Z3437⟩,⟨⟨Z348,Z5214,Z348,Z348⟩,⟨(R u25 Z1473 25),(R (R Z7134 u34 34) u98 98),(R u25 Z1473 25),(R u25 Z1473 25)⟩,(R u48 Z2406 48),Z3704⟩,⟨⟨(R Z617 u80 80),Z5431,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1815,(R (R Z7620 u52 52) u116 116),Z1815,Z1815⟩,Z2807,Z4264⟩,⟨⟨(R u85 Z1070 85),Z5589,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2035 48),(R (R Z3131 u53 53) u57 57),Z4832⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5079,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1325,(R (R Z6840 u34 34) u98 98),Z1325,Z1325⟩,(R u112 Z2279 112),Z3500⟩,⟨⟨(R Z400 u80 80),Z5330,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1547 96),(R (R Z7250 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2472 112),Z3820⟩,⟨⟨Z724,(R Z5453 u127 127),Z724,Z724⟩,⟨Z1906,(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116),Z1906,Z1906⟩,Z2870,Z4452⟩,⟨⟨(R u85 Z1125 85),Z5618,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u112 Z2076 112),Z3193,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4960,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,(R Z5671 u127 127),Z1181,Z1181⟩,Z2165,Z3321⟩,⟨⟨Z269,Z5120,Z269,Z269⟩,⟨(R u75 Z1394 75),(R (R Z6911 u52 52) u116 116),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R Z2343 u77 77),Z3578⟩,⟨⟨(R Z509 u66 66),Z5363,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1601 96),(R (R Z7281 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2615 113),Z3873⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5487 u127 127),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1978,(R (R Z7768 u34 34) u98 98),Z1978,Z1978⟩,(R Z2994 u114 114),(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4984,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1212 32),Z5754,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2212 u11 11),Z3392⟩,⟨⟨Z320,Z5159,Z320,Z320⟩,⟨(R u32 Z1432 32),(R (R Z7023 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2377 112),Z3666⟩,⟨⟨Z565,(R Z5402 u127 127),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u50 Z2752 50),Z4012⟩,⟨⟨Z1016,Z5535,Z1016,Z1016⟩,⟨Z2017,(R (R Z7819 u52 52) u116 116),Z2017,Z2017⟩,(R (R Z3073 u52 52) u64 64),Z4806⟩⟩,⟨⟨⟨Z159,(R Z5020 u127 127),Z159,Z159⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z5862 u127 127),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2247 48),Z3447⟩,⟨⟨Z352,Z5301,Z352,Z352⟩,⟨(R u85 Z1507 85),Z7145,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2411 48),Z3710⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5435,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7736 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2820,Z4288⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5598,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,(R u48 Z2047 48),Z3141,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z5088,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1349,(R (R Z6844 u34 34) u98 98),Z1349,Z1349⟩,(R u112 Z2286 112),Z3506⟩,⟨⟨(R Z405 u80 80),Z5334,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1557 96),(R (R Z7254 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2478 112),Z3824⟩,⟨⟨(R u75 Z768 75),Z5457,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1923,(R (R Z7752 u34 34) u98 98),Z1923,Z1923⟩,(R (R Z2891 u116 116) u128 128),Z4564⟩,⟨⟨(R u85 Z1129 85),Z5625,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3205 u128 128),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4967,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u85 Z1188 85),Z5687,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2172,Z3326⟩,⟨⟨Z281,Z5127,Z281,Z281⟩,⟨Z1404,(R (R Z6992 u34 34) u98 98),Z1404,Z1404⟩,(R Z2347 u77 77),Z3616⟩,⟨⟨(R u75 Z544 75),Z5376,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1624 u127 127),(R (R Z7491 u34 34) u98 98),(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u113 Z2708 113),Z3877⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5494,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1991,Z7779,Z1991,Z1991⟩,Z3005,Z4784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1221 32),(R Z5773 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2223,Z3397⟩,⟨⟨Z326,Z5172,Z326,Z326⟩,⟨(R u96 Z1446 96),(R (R Z7085 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2387 112),Z3675⟩,⟨⟨(R Z591 u16 16),(R Z5411 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1783,(R (R Z7552 u52 52) u116 116),Z1783,Z1783⟩,Z2776,Z4084⟩,⟨⟨Z1023,(R Z5550 u127 127),Z1023,Z1023⟩,⟨Z2022,(R (R Z7833 u52 52) u116 116),Z2022,Z2022⟩,Z3088,Z4816⟩⟩,⟨⟨⟨Z163,(R Z5035 u127 127),Z163,Z163⟩,⟨(R u25 Z1309 25),Z6750,(R u25 Z1309 25),(R u25 Z1309 25)⟩,(R u48 Z2255 48),Z3454⟩,⟨⟨(R Z375 u16 16),Z5317,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u32 Z1521 32),(R (R Z7159 u52 52) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2432 112),Z3756⟩,⟨⟨(R u13 Z676 13),Z5439,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z7740 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R Z2837 u127 127),Z4344⟩,⟨⟨Z1095,Z5602,Z1095,Z1095⟩,(R u112 Z2061 112),Z3158,Z4892⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z5093,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1353,(R (R Z6850 u52 52) u116 116),Z1353,Z1353⟩,(R u13 Z2310 13),Z3531⟩,⟨⟨Z459,Z5343,Z459,Z459⟩,⟨(R u96 Z1561 96),Z7261,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2512 113),Z3831⟩,⟨⟨Z894,Z5465,Z894,Z894⟩,⟨Z1948,(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116),Z1948,Z1948⟩,(R u113 Z2927 113),Z4604⟩,⟨⟨Z1134,(R Z5637 u127 127),Z1134,Z1134⟩,Z2130,(R Z3210 u128 128),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4971,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,(R Z5701 u127 127),Z1192,Z1192⟩,(R Z2184 u98 98),Z3335⟩,⟨⟨(R Z294 u66 66),Z5132,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1413,(R (R Z6996 u34 34) u98 98),Z1413,Z1413⟩,(R u48 Z2352 48),Z3620⟩,⟨⟨(R u75 Z551 75),Z5384,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1644 96),(R (R Z7524 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2718 113),Z3881⟩,⟨⟨(R Z985 u81 81),Z5511,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1999,(R (R Z7785 u52 52) u116 116),Z1999,Z1999⟩,Z3029,Z4792⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4995,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1236 96),(R Z5801 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u75 Z2228 75),Z3432⟩,⟨⟨Z336,(R Z5182 u127 127),Z336,Z336⟩,⟨(R u96 Z1456 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2401,Z3688⟩,⟨⟨(R u75 Z599 75),Z5422,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1796,(R (R Z7594 u34 34) u98 98),Z1796,Z1796⟩,(R Z2785 u114 114),Z4164⟩,⟨⟨(R Z1038 u116 116),Z5566,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2028,(R (R Z7838 u52 52) u116 116),Z2028,Z2028⟩,(R (R Z3104 u116 116) u128 128),Z4826⟩⟩,⟨⟨⟨Z187,(R Z5046 u127 127),Z187,Z187⟩,⟨(R u25 Z1317 25),Z6797,(R u25 Z1317 25),(R u25 Z1317 25)⟩,(R u112 Z2269 112),Z3460⟩,⟨⟨Z380,Z5321,Z380,Z380⟩,⟨(R u32 Z1533 32),Z7208,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2461 48),Z3761⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5445,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7744 u34 34) u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2843,Z4424⟩,⟨⟨(R Z1119 u21 21),Z5610,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u112 Z2070 112),Z3189,Z4911⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R Z5101 u127 127),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R Z1357 u89 89),Z6859,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u13 Z2315 13),Z3557⟩,⟨⟨Z478,Z5347,Z478,Z478⟩,⟨(R u32 Z1576 32),Z7269,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2518 113),Z3862⟩,⟨⟨(R u50 Z899 50),Z5473,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1960,(R (R Z7760 u34 34) u98 98),Z1960,Z1960⟩,Z2946,Z4735⟩,⟨⟨Z1141,Z5653,Z1141,Z1141⟩,Z2135,Z3226,Z4952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4957,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1175 85),Z5665,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2158 u34 34),Z3317⟩,⟨⟨Z262,Z5117,Z262,Z262⟩,⟨(R u25 Z1371 25),Z6893,(R u25 Z1371 25),(R u25 Z1371 25)⟩,Z2333,Z3566⟩,⟨⟨Z501,Z5356,Z501,Z501⟩,⟨(R u32 Z1582 32),(R (R Z7278 u52 52) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2612 113),Z3870⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5480 u127 127),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1975 u98 98),(R (R Z7765 u34 34) u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2984,Z4742⟩⟩,⟨⟨⟨Z88,Z4981,Z88,Z88⟩,⟨(R u32 Z1206 32),Z5738,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2191,Z3375⟩,⟨⟨Z308,Z5150,Z308,Z308⟩,⟨(R u32 Z1424 32),Z7005,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2364 48),Z3656⟩,⟨⟨(R u75 Z562 75),(R Z5396 u127 127),(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7529 u34 34) u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 (R u85 Z2726 85) 113),Z3886⟩,⟨⟨Z992,Z5522,Z992,Z992⟩,⟨Z2014,(R (R Z7806 u52 52) u116 116),Z2014,Z2014⟩,(R Z3048 u127 127),Z4801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5013,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1245 96),Z5830,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2236,Z3439⟩,⟨⟨Z349,Z5238,Z349,Z349⟩,⟨(R u25 (R u13 Z1478 13) 25),(R (R Z7135 u34 34) u98 98),(R u25 (R u13 Z1478 13) 25),(R u25 (R u13 Z1478 13) 25)⟩,(R u48 Z2407 48),Z3706⟩,⟨⟨(R u13 Z621 13),Z5432,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1817,(R (R Z7733 u34 34) u98 98),Z1817,Z1817⟩,(R (R Z2810 u51 51) u53 53),Z4268⟩,⟨⟨(R u85 Z1071 85),Z5591,(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R u48 Z2041 48),Z3137,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5081,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1333,(R (R Z6841 u34 34) u98 98),Z1333,Z1333⟩,(R u112 Z2280 112),Z3501⟩,⟨⟨(R Z401 u80 80),Z5331,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2473 112),Z3821⟩,⟨⟨(R u13 Z738 13),Z5454,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1918,(R (R Z7749 u34 34) u98 98),Z1918,Z1918⟩,(R (R Z2887 u116 116) u128 128),(R Z4468 u127 127)⟩,⟨⟨(R u85 Z1126 85),Z5619,(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2079,Z3201,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4961,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1185 85),Z5673,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2166,Z3322⟩,⟨⟨Z270,Z5121,Z270,Z270⟩,⟨Z1395,(R (R Z6949 u34 34) u98 98),Z1395,Z1395⟩,(R Z2344 u77 77),Z3613⟩,⟨⟨(R Z510 u66 66),Z5373,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1603 96),(R (R Z7282 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2616 113),Z3874⟩,⟨⟨Z936,Z5488,Z936,Z936⟩,⟨Z1988,(R (R Z7770 u52 52) u116 116),Z1988,Z1988⟩,(R Z2996 u114 114),Z4755⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4985,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1215 32),(R Z5760 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2214 u11 11),Z3393⟩,⟨⟨Z321,Z5160,Z321,Z321⟩,⟨(R u96 Z1440 96),(R (R Z7025 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2378 112),Z3668⟩,⟨⟨(R (R Z587 u11 11) u16 16),Z5403,(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,⟨Z1765,(R (R Z7546 u52 52) u116 116),Z1765,Z1765⟩,Z2762,Z4016⟩,⟨⟨Z1017,Z5542,Z1017,Z1017⟩,⟨Z2018,(R (R Z7820 u52 52) u116 116),Z2018,Z2018⟩,(R (R Z3077 u52 52) u64 64),Z4807⟩⟩,⟨⟨⟨Z160,Z5022,Z160,Z160⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6714,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2248 48),Z3449⟩,⟨⟨Z353,Z5313,Z353,Z353⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z7146 u52 52) u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2428 112),Z3713⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5436,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨Z1853,(R (R Z7737 u34 34) u98 98),Z1853,Z1853⟩,Z2823,(R Z4312 u127 127)⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),Z5599,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,(R u48 Z2048 48),(R Z3152 u127 127),Z4861⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5089,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,(R (R Z6845 u34 34) u98 98),Z1350,Z1350⟩,(R u112 Z2287 112),Z3510⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5339 u127 127),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1558 96),(R (R Z7255 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2481 112),Z3825⟩,⟨⟨(R u75 Z769 75),Z5458,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1924,(R (R Z7753 u34 34) u98 98),Z1924,Z1924⟩,(R (R Z2892 u116 116) u128 128),Z4568⟩,⟨⟨(R u85 Z1130 85),(R Z5631 u127 127),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3206 u128 128),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4968,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1189 85),(R Z5692 u127 127),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2178,Z3327⟩,⟨⟨Z288,Z5128,Z288,Z288⟩,⟨(R u75 Z1405 75),(R (R Z6993 u34 34) u98 98),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2348,Z3617⟩,⟨⟨(R u75 Z545 75),(R Z5381 u127 127),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1636 32),(R (R Z7495 u52 52) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2712 113),Z3878⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5497,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1993,(R (R Z7782 u52 52) u116 116),Z1993,Z1993⟩,Z3006,Z4786⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4992,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u96 Z1229 96),Z5777,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u75 Z2224 75),Z3399⟩,⟨⟨Z328,Z5173,Z328,Z328⟩,⟨(R u96 Z1450 96),Z7098,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2388 112),Z3677⟩,⟨⟨(R u75 Z593 75),Z5418,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7588 u34 34) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2780,Z4096⟩,⟨⟨Z1027,Z5552,Z1027,Z1027⟩,⟨Z2025,(R (R Z7834 u52 52) u116 116),Z2025,Z2025⟩,(R (R Z3099 u116 116) u128 128),Z4817⟩⟩,⟨⟨⟨Z164,Z5036,Z164,Z164⟩,⟨(R u25 Z1312 25),(R (R Z6754 u34 34) u98 98),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u48 Z2259 48),Z3455⟩,⟨⟨(R Z377 u16 16),Z5318,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1530 32),(R (R Z7160 u52 52) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2434 112),Z3758⟩,⟨⟨Z688,Z5440,Z688,Z688⟩,⟨(R Z1869 u116 116),(R (R Z7741 u34 34) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z2838 u127 127),Z4352⟩,⟨⟨Z1112,(R Z5607 u127 127),Z1112,Z1112⟩,(R u112 Z2064 112),(R Z3179 u64 64),Z4905⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5095,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u89 89),Z6851,(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2312,Z3533⟩,⟨⟨Z471,Z5344,Z471,Z471⟩,⟨Z1572,Z7265,Z1572,Z1572⟩,(R u113 Z2513 113),Z3854⟩,⟨⟨(R u50 Z896 50),Z5466,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1950 u34 34),(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u113 Z2930 113),Z4632⟩,⟨⟨Z1137,Z5638,Z1137,Z1137⟩,Z2131,Z3222,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4972,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5711,Z1193,Z1193⟩,(R Z2186 u98 98),Z3337⟩,⟨⟨(R Z296 u66 66),(R Z5137 u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1414 32),(R (R Z6997 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2359 48),Z3644⟩,⟨⟨(R u75 Z557 75),Z5385,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7525 u34 34) u52 52) u98 98) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2719 113),Z3882⟩,⟨⟨(R Z986 u81 81),Z5512,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2002,(R (R Z7797 u52 52) u116 116),Z2002,Z2002⟩,Z3033,Z4793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4996,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1238 96),Z5802,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,Z3433⟩,⟨⟨Z341,(R Z5186 u127 127),Z341,Z341⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2402 48),Z3699⟩,⟨⟨(R u75 Z600 75),Z5423,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1808,(R (R Z7595 u34 34) u98 98),Z1808,Z1808⟩,(R Z2786 u114 114),Z4172⟩,⟨⟨(R Z1039 u116 116),(R Z5571 u127 127),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2029,(R (R Z7840 u52 52) u116 116),Z2029,Z2029⟩,Z3105,Z4828⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5067,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1321,(R (R Z6808 u34 34) u98 98),Z1321,Z1321⟩,(R u112 Z2273 112),Z3465⟩,⟨⟨Z382,(R Z5326 u127 127),Z382,Z382⟩,⟨(R u32 Z1534 32),(R (R Z7217 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2462 48),Z3762⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5447,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7745 u34 34) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z2861 u52 52) u64 64),Z4432⟩,⟨⟨Z1121,Z5611,Z1121,Z1121⟩,(R u112 Z2071 112),Z3190,Z4912⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5102,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1358 u89 89),(R (R Z6870 u52 52) u116 116),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2326,Z3559⟩,⟨⟨Z479,(R Z5351 u127 127),Z479,Z479⟩,⟨(R u32 Z1577 32),Z7270,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3863⟩,⟨⟨(R u50 Z901 50),Z5474,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1971 u98 98),(R (R Z7761 u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u50 Z2963 50),Z4736⟩,⟨⟨Z1147,Z5654,Z1147,Z1147⟩,Z2136,(R Z3232 u64 64),Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4958,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1177 85),Z5666,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2159,Z3319⟩,⟨⟨Z263,Z5118,Z263,Z263⟩,⟨(R u25 Z1375 25),(R (R Z6895 u52 52) u116 116),(R u25 Z1375 25),(R u25 Z1375 25)⟩,Z2335,Z3572⟩,⟨⟨(R Z506 u66 66),Z5357,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1599 96),(R (R Z7279 u52 52) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2613 113),Z3871⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5481,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1976 u98 98),(R (R Z7766 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2985,Z4744⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4982,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1209 32),(R Z5742 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2200,Z3384⟩,⟨⟨Z309,Z5151,Z309,Z309⟩,⟨(R u32 Z1425 32),(R (R Z7010 u52 52) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2375 112),Z3663⟩,⟨⟨(R u75 Z563 75),Z5397,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7530 u34 34) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2734,Z3976⟩,⟨⟨Z1010,Z5523,Z1010,Z1010⟩,⟨Z2015,Z7814,Z2015,Z2015⟩,(R Z3050 u127 127),Z4803⟩⟩,⟨⟨⟨Z141,Z5014,Z141,Z141⟩,⟨(R u96 Z1247 96),Z5841,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2242,Z3445⟩,⟨⟨Z350,Z5277,Z350,Z350⟩,⟨(R u25 (R u13 Z1485 13) 25),(R (R Z7136 u34 34) u98 98),(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩,(R u48 Z2409 48),Z3707⟩,⟨⟨(R u13 Z622 13),Z5433,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1818,(R (R Z7734 u34 34) u98 98),Z1818,Z1818⟩,(R (R Z2813 u51 51) u53 53),Z4276⟩,⟨⟨(R u85 Z1076 85),Z5592,(R u85 Z1076 85),(R u85 Z1076 85)⟩,(R u48 Z2044 48),Z3138,Z4839⟩⟩,⟨⟨⟨Z194,Z5082,Z194,Z194⟩,⟨Z1347,(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116),Z1347,Z1347⟩,(R u112 Z2281 112),Z3503⟩,⟨⟨(R Z403 u80 80),Z5332,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1549 96),(R (R Z7252 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2474 112),Z3822⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z5455,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1920,(R (R Z7750 u34 34) u98 98),Z1920,Z1920⟩,(R (R Z2888 u116 116) u128 128),Z4496⟩,⟨⟨(R u85 Z1127 85),Z5620,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2083,Z3202,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4965 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1186 85),Z5675,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2168,Z3323⟩,⟨⟨Z272,Z5122,Z272,Z272⟩,⟨(R u75 Z1396 75),(R (R Z6953 u52 52) u116 116),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R Z2345 u77 77),Z3614⟩,⟨⟨(R Z511 u66 66),Z5374,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1604 96),Z7287,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2617 113),Z3875⟩,⟨⟨Z941,Z5489,Z941,Z941⟩,⟨Z1989,Z7772,Z1989,Z1989⟩,(R Z2997 u114 114),Z4756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4986,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1218 32),(R Z5767 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2218,Z3394⟩,⟨⟨Z322,(R Z5164 u127 127),Z322,Z322⟩,⟨(R u96 Z1444 96),(R (R Z7043 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2385 112),Z3670⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z5406,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,⟨Z1770,Z7550,Z1770,Z1770⟩,Z2774,Z4024⟩,⟨⟨Z1018,Z5543,Z1018,Z1018⟩,⟨Z2019,(R (R Z7821 u52 52) u116 116),Z2019,Z2019⟩,Z3081,(R Z4812 u127 127)⟩⟩,⟨⟨⟨Z161,(R Z5028 u127 127),Z161,Z161⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z6721 u34 34) u98 98),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2249 48),Z3451⟩,⟨⟨Z354,Z5314,Z354,Z354⟩,⟨Z1519,(R (R Z7152 u52 52) u116 116),Z1519,Z1519⟩,(R u112 Z2429 112),Z3716⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5437,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7738 u34 34) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R Z2834 u127 127),Z4320⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),Z5600,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,(R u48 Z2050 48),(R Z3153 u127 127),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z5090,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1351,(R (R Z6846 u34 34) u98 98),Z1351,Z1351⟩,Z2295,Z3512⟩,⟨⟨(R u65 Z441 65),Z5340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1559 96),(R (R Z7256 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3829⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5463 u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1934,(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116),Z1934,Z1934⟩,(R u113 Z2921 113),(R Z4588 u127 127)⟩,⟨⟨(R u85 Z1131 85),Z5632,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3207 u128 128),Z4942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4969,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u85 Z1190 85),Z5693,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2181,Z3328⟩,⟨⟨Z289,Z5129,Z289,Z289⟩,⟨(R u75 Z1406 75),(R (R Z6994 u34 34) u98 98),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2349 48),Z3618⟩,⟨⟨(R u75 Z548 75),Z5382,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7522 u34 34) u98 98),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨Z969,(R Z5498 u127 127),Z969,Z969⟩,⟨Z1996,(R (R Z7783 u52 52) u116 116),Z1996,Z1996⟩,Z3018,Z4789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4993,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1232 96),(R Z5778 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u75 Z2225 75),Z3412⟩,⟨⟨Z334,(R Z5177 u127 127),Z334,Z334⟩,⟨(R u96 Z1451 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2389 112),Z3680⟩,⟨⟨(R u75 Z594 75),Z5419,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7590 u34 34) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R Z2782 u114 114),Z4128⟩,⟨⟨Z1029,(R Z5558 u127 127),Z1029,Z1029⟩,⟨Z2026,(R (R Z7835 u52 52) u116 116),Z2026,Z2026⟩,(R (R Z3100 u116 116) u128 128),Z4819⟩⟩,⟨⟨⟨Z185,(R Z5041 u127 127),Z185,Z185⟩,⟨(R u25 Z1315 25),(R (R Z6758 u52 52) u116 116),(R u25 Z1315 25),(R u25 Z1315 25)⟩,(R u48 Z2260 48),Z3456⟩,⟨⟨(R Z378 u16 16),Z5319,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1531 32),(R (R Z7161 u52 52) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2436 112),Z3759⟩,⟨⟨(R Z697 u16 16),(R Z5442 u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R Z2839 u127 127),(R Z4368 u127 127)⟩,⟨⟨Z1114,Z5608,Z1114,Z1114⟩,(R u112 Z2065 112),(R Z3182 u64 64),Z4906⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5096,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z1355 u89 89),(R (R Z6857 u52 52) u116 116),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u13 Z2313 13),Z3543⟩,⟨⟨Z472,Z5345,Z472,Z472⟩,⟨(R u32 Z1573 32),(R (R Z7266 u52 52) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2515 113),Z3860⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨Z1953,(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116),Z1953,Z1953⟩,(R u113 Z2933 113),Z4676⟩,⟨⟨Z1138,(R Z5642 u127 127),Z1138,Z1138⟩,Z2133,Z3223,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4978 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1199,Z5719,Z1199,Z1199⟩,(R Z2187 u98 98),Z3339⟩,⟨⟨(R Z298 u66 66),Z5138,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1418 32),(R (R Z6998 u34 34) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2360 48),Z3649⟩,⟨⟨(R u75 Z559 75),(R Z5389 u127 127),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1648 96),(R (R Z7526 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 (R u85 Z2720 85) 113),Z3883⟩,⟨⟨(R Z988 u81 81),Z5513,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2004,(R (R Z7803 u52 52) u116 116),Z2004,Z2004⟩,Z3034,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5001 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1241 96),(R Z5806 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u75 Z2230 75),Z3434⟩,⟨⟨Z346,Z5208,Z346,Z346⟩,⟨(R u96 Z1458 96),(R (R Z7132 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2403 48),Z3701⟩,⟨⟨Z605,Z5424,Z605,Z605⟩,⟨Z1813,(R (R Z7596 u34 34) u98 98),Z1813,Z1813⟩,Z2787,Z4204⟩,⟨⟨(R Z1040 u116 116),Z5587,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2030,(R (R Z7841 u52 52) u116 116),Z2030,Z2030⟩,Z3121,Z4829⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5073,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1322,(R (R Z6812 u52 52) u116 116),Z1322,Z1322⟩,(R u112 Z2274 112),Z3467⟩,⟨⟨Z385,Z5327,Z385,Z385⟩,⟨(R u32 Z1535 32),(R (R Z7248 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2465 48),Z3763⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5448,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7746 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R (R Z2865 u52 52) u64 64),Z4436⟩,⟨⟨(R u85 Z1122 85),(R Z5616 u127 127),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2073 112),Z3191,Z4915⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5108,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1359,(R (R Z6872 u52 52) u116 116),Z1359,Z1359⟩,Z2327,Z3560⟩,⟨⟨(R Z483 u9 9),Z5352,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7272 u52 52) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u50 (R u49 Z2527 49) 50),Z3866⟩,⟨⟨(R u50 Z903 50),Z5475,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1972 u98 98),(R (R Z7762 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u50 Z2964 50),Z4737⟩,⟨⟨Z1148,Z5656,Z1148,Z1148⟩,Z2140,(R Z3234 u64 64),Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4959,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u85 Z1178 85),Z5667,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R Z2162 u34 34),Z3320⟩,⟨⟨Z267,Z5119,Z267,Z267⟩,⟨(R Z1385 u11 11),(R (R Z6907 u34 34) u98 98),(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2338,Z3575⟩,⟨⟨(R Z507 u66 66),(R Z5362 u127 127),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1600 96),(R (R Z7280 u52 52) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2614 113),Z3872⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5483,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R (R Z7767 u34 34) u98 98),Z1977,Z1977⟩,(R Z2993 u114 114),Z4745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4983,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1210 32),(R Z5746 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2203,Z3385⟩,⟨⟨Z310,Z5158,Z310,Z310⟩,⟨(R u32 Z1430 32),Z7012,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2376 112),Z3665⟩,⟨⟨(R u75 Z564 75),Z5398,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7539,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u50 Z2746 50),Z3988⟩,⟨⟨(R Z1015 u52 52),Z5525,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2016,(R (R Z7818 u52 52) u116 116),Z2016,Z2016⟩,(R Z3051 u127 127),Z4804⟩⟩,⟨⟨⟨Z158,Z5015,Z158,Z158⟩,⟨(R u25 Z1255 25),(R Z5842 u127 127),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u48 Z2243 48),Z3446⟩,⟨⟨Z351,Z5292,Z351,Z351⟩,⟨(R u85 Z1501 85),(R (R Z7139 u52 52) u116 116),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2410 48),Z3708⟩,⟨⟨(R u13 Z628 13),Z5434,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1840 u34 34),(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2819,Z4280⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z5597 u127 127),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,(R u48 Z2045 48),Z3139,Z4842⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5083,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,(R (R Z6843 u34 34) u98 98),Z1348,Z1348⟩,(R u112 Z2285 112),Z3505⟩,⟨⟨(R Z404 u80 80),Z5333,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1556 96),(R (R Z7253 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2477 112),Z3823⟩,⟨⟨(R u75 Z767 75),Z5456,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1922,(R (R Z7751 u34 34) u98 98),Z1922,Z1922⟩,(R Z2890 u128 128),Z4556⟩,⟨⟨(R u85 Z1128 85),(R Z5624 u127 127),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2084,Z3204,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1187 85),(R Z5679 u127 127),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2169,Z3325⟩,⟨⟨Z275,(R Z5126 u127 127),Z275,Z275⟩,⟨(R u75 Z1403 75),(R (R Z6961 u34 34) u98 98),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R Z2346 u77 77),Z3615⟩,⟨⟨(R u75 Z539 75),Z5375,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1606 96),Z7290,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2626 u116 116),Z3876⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z5493 u127 127),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1990,(R (R Z7776 u52 52) u116 116),Z1990,Z1990⟩,Z2999,Z4761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4990 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1219 32),Z5768,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u75 Z2219 75),Z3395⟩,⟨⟨Z323,Z5166,Z323,Z323⟩,⟨(R u96 Z1445 96),(R (R Z7047 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2386 112),Z3672⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R Z5407 u127 127),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨Z1774,Z7551,Z1774,Z1774⟩,Z2775,Z4060⟩,⟨⟨Z1021,Z5544,Z1021,Z1021⟩,⟨Z2020,Z7827,Z2020,Z2020⟩,Z3082,Z4813⟩⟩,⟨⟨⟨Z162,Z5030,Z162,Z162⟩,⟨Z1307,(R (R Z6738 u34 34) u98 98),Z1307,Z1307⟩,(R u48 Z2253 48),Z3452⟩,⟨⟨Z366,Z5315,Z366,Z366⟩,⟨(R u32 Z1520 32),(R (R Z7158 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2431 112),Z3719⟩,⟨⟨Z671,Z5438,Z671,Z671⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7739 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R Z2835 u127 127),Z4332⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),Z5601,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,(R u112 Z2058 112),(R Z3157 u127 127),Z4869⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5092,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1352,(R (R Z6847 u34 34) u98 98),Z1352,Z1352⟩,(R u13 Z2304 13),Z3528⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5342,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1560 96),(R (R Z7259 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨Z883,Z5464,Z883,Z883⟩,⟨(R Z1945 u34 34),(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u113 Z2924 113),Z4596⟩,⟨⟨Z1133,Z5633,Z1133,Z1133⟩,Z2110,(R Z3208 u128 128),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4970,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,(R Z5697 u127 127),Z1191,Z1191⟩,(R Z2183 u98 98),Z3333⟩,⟨⟨Z293,Z5131,Z293,Z293⟩,⟨(R Z1408 u89 89),(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2350 48),Z3619⟩,⟨⟨(R u75 Z550 75),Z5383,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1643 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 (R u85 Z2714 85) 113),Z3880⟩,⟨⟨(R Z983 u81 81),(R Z5502 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1998,(R (R Z7784 u52 52) u116 116),Z1998,Z1998⟩,Z3028,Z4790⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4994,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1235 96),Z5797,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2227,Z3417⟩,⟨⟨Z335,Z5181,Z335,Z335⟩,⟨(R u96 Z1452 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2390 112),Z3684⟩,⟨⟨(R u75 Z595 75),Z5421,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R Z2783 u114 114),Z4132⟩,⟨⟨(R Z1037 u116 116),Z5559,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2027,(R (R Z7837 u52 52) u116 116),Z2027,Z2027⟩,(R (R Z3103 u116 116) u128 128),(R Z4825 u127 127)⟩⟩,⟨⟨⟨Z186,Z5045,Z186,Z186⟩,⟨(R u25 Z1316 25),(R (R Z6796 u34 34) u98 98),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u48 Z2261 48),Z3458⟩,⟨⟨(R Z379 u16 16),Z5320,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 Z1532 32),(R (R Z7205 u34 34) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z3760⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5444,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1871,(R (R Z7743 u34 34) u98 98),Z1871,Z1871⟩,Z2840,Z4384⟩,⟨⟨(R Z1117 u21 21),Z5609,(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u112 Z2067 112),(R Z3184 u64 64),Z4907⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5097,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1356 u89 89),Z6858,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u13 Z2314 13),Z3555⟩,⟨⟨Z475,Z5346,Z475,Z475⟩,⟨(R u32 Z1574 32),Z7268,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨(R u50 Z898 50),(R Z5472 u127 127),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1958,(R (R Z7759 u34 34) u98 98),Z1958,Z1958⟩,(R u113 Z2936 113),(R Z4708 u127 127)⟩,⟨⟨Z1139,(R Z5646 u127 127),Z1139,Z1139⟩,Z2134,Z3225,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4979,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5732,Z1201,Z1201⟩,(R Z2188 u98 98),Z3351⟩,⟨⟨(R Z299 u66 66),Z5141,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1419 32),(R (R Z6999 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2361 48),Z3651⟩,⟨⟨(R u75 Z560 75),Z5390,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1649 96),(R (R Z7527 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2724 113),Z3884⟩,⟨⟨Z989,Z5514,Z989,Z989⟩,⟨Z2007,(R (R Z7804 u52 52) u116 116),Z2007,Z2007⟩,(R Z3046 u127 127),Z4799⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5005,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1242 96),(R Z5810 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u75 Z2231 75),Z3436⟩,⟨⟨Z347,Z5209,Z347,Z347⟩,⟨Z1466,(R (R Z7133 u34 34) u98 98),Z1466,Z1466⟩,(R u48 Z2404 48),Z3703⟩,⟨⟨Z611,(R Z5430 u127 127),Z611,Z611⟩,⟨Z1814,(R (R Z7619 u52 52) u116 116),Z1814,Z1814⟩,Z2795,Z4256⟩,⟨⟨(R Z1041 u116 116),Z5588,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2032 48),Z7850,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3130 u53 53) u57 57),Z4831⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5075,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1324,(R (R Z6839 u34 34) u98 98),Z1324,Z1324⟩,(R u112 Z2275 112),Z3495⟩,⟨⟨Z391,Z5328,Z391,Z391⟩,⟨(R u96 Z1546 96),(R (R Z7249 u34 34) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3764⟩,⟨⟨(R Z723 u80 80),Z5449,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1899,(R (R Z7747 u34 34) u98 98),Z1899,Z1899⟩,(R (R Z2866 u52 52) u64 64),Z4444⟩,⟨⟨(R u85 Z1124 85),Z5617,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2074 112),Z3192,(R Z4920 u127 127)⟩⟩,⟨⟨⟨Z247,Z5109,Z247,Z247⟩,⟨Z1360,Z6879,Z1360,Z1360⟩,Z2329,Z3561⟩,⟨⟨(R Z484 u9 9),Z5353,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1579 32),Z7275,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3868⟩,⟨⟨(R Z904 u17 17),Z5476,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1973 u98 98),(R (R Z7763 u34 34) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u50 Z2966 50),Z4738⟩,⟨⟨Z1167,Z5657,Z1167,Z1167⟩,Z2143,(R Z3235 u64 64),Z4955⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20301 ok20301)

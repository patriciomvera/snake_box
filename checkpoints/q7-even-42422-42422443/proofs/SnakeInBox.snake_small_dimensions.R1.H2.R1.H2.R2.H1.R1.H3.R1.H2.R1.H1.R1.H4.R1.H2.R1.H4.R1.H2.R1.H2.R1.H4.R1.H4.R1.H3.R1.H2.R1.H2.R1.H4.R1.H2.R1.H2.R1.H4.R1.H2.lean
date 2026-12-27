import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 270359) (lf 7600896307069098344464) (lf 270359) (lf 270359)) (node (lf 614467) (lf 122606553006116) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 945837291111841812) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740061028098481635332) (lf 3178869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 9298122867041077215256) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806791) (lf 1099000917779185732) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 9002902910864219226148) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170764) (lf 1116999920173121560) (lf 87970662170764) (lf 87970662170764)) (node (lf 7583686697) (lf 9150548923247225389096) (lf 7583686697) (lf 7583686697)) (node (lf 121510599237829) (lf 7969759126551875895304) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7305793456577180106802) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846101) (lf 1080977173353726030) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136297) (lf 9298140915524447191126) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 9002857861673805905932) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 972885277557784644) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 9150548910053085855760) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 1004423674323501094) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999657) (lf 6789167521225479897124) (lf 16711999657) (lf 16711999657))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 3959808043) (lf 6862972507520915324956) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 122610042732624) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 8707628905994274553894) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 783718705078321192) (lf 12013756563) (lf 12013756563)) (node (lf 16308986035) (lf 9150539919346505515054) (lf 16308986035) (lf 16308986035)) (node (lf 48934106587159) (lf 6272559594774731063308) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615731) (lf 9002893914660080746552) (lf 8389615731) (lf 8389615731))) (node (node (lf 119309428007049) (lf 1117024662070427760) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416524441) (lf 1004411577682149384) (lf 12416524441) (lf 12416524441)) (node (lf 14832803997) (lf 7453223277486374420500) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 9002983994349209714758) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7895963151853741735960) (lf 1368227) (lf 1368227)) (node (lf 1613961) (lf 122607492530226) (lf 1613961) (lf 1613961)) (node (lf 8255266891) (lf 8707664933691781955620) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 783715955024183312) (lf 10537279629) (lf 10537279629)) (node (lf 892971) (lf 8043744272225569259548) (lf 892971) (lf 892971)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 7231952432688632627242) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 837765199141748782) (lf 10537312403) (lf 10537312403)) (node (lf 12685090965) (lf 9298140897932261146678) (lf 12685090965) (lf 12685090965)) (node (lf 8120901719) (lf 8117306059743079727116) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 8117450201319434911804) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 6420169578360718196752) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486450858) (lf 1004413776973873164) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876647) (lf 7231925398996240449556) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 8117540285406610391122) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 7822257240352062128152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 1004410481660166204) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 7748479277853414228004) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 878287699444989976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315365901) (lf 8855256902879259574312) (lf 7315365901) (lf 7315365901)) (node (lf 64327403610133) (lf 6567779555349635563528) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513108) (lf 8707746001783609655338) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838675991) (lf 954870335600754742) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 8043744299713359953998) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 6936777489418304241676) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 9002956967253887303740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280076) (lf 9150341744470226436112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2072765) (lf 1004411578487455764) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 8117414150532183326740) (lf 1990851) (lf 1990851)) (lf 3490077)))) (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 1319063) (lf 7822347307946563190800) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1062972118612672548) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 8117513229723985657876) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 31338833158153) (lf 9150666008041444212760) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758551566) (lf 1004421477447696454) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 972867685371740196) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 925713) (lf 9298275998224501112872) (lf 925713) (lf 925713)) (node (lf 134704738771093) (lf 7748434226463977652232) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950812216) (lf 9002902918560800620594) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 981901280086278228) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1405189058262908968) (lf 9298276025712291807322) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398294557) (lf 1062926485121794060) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058960071049438) (lf 9002956971651933814852) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 270353) (lf 9298239956233342550032) (lf 270353) (lf 270353)) (node (lf 12027736546106338197510) (lf 1004406082405629994) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040037) (lf 7453250307880231714852) (lf 2040037) (lf 2040037))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 8855220867485170778140) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 1004421478253002834) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 9002839861568947552294) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 878304193193394216) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 8855419035764380090414) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419557713788998) (lf 8707529812508821061644) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255332443) (lf 1062950674377605176) (lf 8255332443) (lf 8255332443))) (node (node (lf 7969822186296669536392) (lf 5756068777307456864272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622825) (lf 1004421473286946824) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 8707601874500905631764) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 7969939306820854759498) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (node (lf 2751766533) (lf 6715398552731947221016) (lf 2751766533) (lf 2751766533)) (node (lf 58829979639883) (lf 1062972119552196658) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 7305739405685070168100) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 837748700024881168) (lf 3154255887) (lf 3154255887)) (node (lf 4093992973) (lf 9150666010240467468316) (lf 4093992973) (lf 4093992973)) (node (lf 48933972369429) (lf 6936606350433440595976) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087124272316500) (lf 8707691958588081111082) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537345173) (lf 954870335063883822) (lf 10537345173) (lf 10537345173)) (node (lf 16443187349) (lf 8043735281518988918842) (lf 16443187349) (lf 16443187349)) (node (lf 5973385241) (lf 6936723446222775697420) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 7748524327043827548220) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 7822122127965194256400) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1004423672578670604) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8117369114535909539860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 8707854113463434182744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 7822347312344609701912) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463885) (lf 1004418178241675324) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 9002857874867945439268) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 878297595049787416) (lf 1140973577) (lf 1140973577)) (node (lf 96218744414351) (lf 8043618178033072422952) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 7305649318299359805448) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 8117540263416377835562) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 1116999922186387510) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 9298140911126400680014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 8707664920497642422284) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 9003002003250161090620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223348365) (lf 7600842263873569800208) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 1004421474092253204) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 7453367392674450538516) (lf 1876069) (lf 1876069)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 9150512881256066826256) (lf 1269903) (lf 1269903)) (node (lf 1459212463387459588) (lf 1004403883113906214) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892519) (lf 9002983966861419020308) (lf 1892519) (lf 1892519))) (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335497) (lf 6715371533333206204444) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 1099000917913403462) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194349) (lf 8117513238520078680100) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 5570453523) (lf 5570453523)) (node (lf 63225878470707) (lf 9150404811357684154414) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406084) (lf 882780299124572168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114393) (lf 9003001997752602951730) (lf 16712114393) (lf 16712114393))) (node (node (lf 119307280507029) (lf 981902379597906006) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622839) (lf 1004379691844468744) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 9002983962463372509196) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 9003002007648207601732) (lf 1056893) (lf 1056893)))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 10805780625) (lf 7822122132363240767512) (lf 10805780625) (lf 10805780625)) (node (lf 14430036103) (lf 1004423674591936554) (lf 14430036103) (lf 14430036103)) (node (lf 16712081577) (lf 8117333094534983532580) (lf 16712081577) (lf 16712081577))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 837765199679471754) (lf 7822239228152575868956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133604958691475) (lf 1099000918718709842) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 7969876236634862157862) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 1080956280485314600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443187379) (lf 9298239972726016966702) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002144061571270) (lf 6789140486433576091660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 8707836081472738623544) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 7600743184681767469072) (lf 1946378259) (lf 1946378259)) (node (lf 67624059232307) (lf 1004384090159480844) (lf 67624059232307) (lf 67624059232307)) (node (lf 1585337443753328720) (lf 9002758786880050085908) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3350935) (lf 9003002010946742485066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 15369314469) (lf 7895990173451506008088) (lf 15369314469) (lf 15369314469)) (node (lf 12175328519691862294538) (lf 1004411580903374904) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 7969822192339821985828) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 5301985295) (lf 5301985295)) (node (lf 303117) (lf 7600842277067709333544) (lf 303117) (lf 303117)) (node (lf 64327135158341) (lf 9002641686692668473352) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 7453331375972059414570) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295441557) (lf 1080959579020197934) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 9150566947541339553850) (lf 16443023509) (lf 16443023509)) (node (lf 14564384981) (lf 7231889365801174908940) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 7969903270327254335548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 9150287701274697891856) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 1004392886789505044) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 7969822183543728963604) (lf 1876131) (lf 1876131)) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 7896161310237346398232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611341) (lf 1099000917242314812) (lf 15906611341) (lf 15906611341)) (node (lf 7449927759) (lf 7969876235535350530084) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 954852741401444376) (lf 5435957261) (lf 5435957261)) (node (lf 96218677297294) (lf 8855364989270316662824) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510599237843) (lf 7969732104954111623176) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130803) (lf 9003001993354556440618) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669479) (lf 8855401042256591503444) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191309338) (lf 7231970430594467725324) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007679) (lf 8117459212916736180292) (lf 1007679) (lf 1007679))) (node (node (lf 121508719730837) (lf 8855220860888101011472) (lf 121508719730837) (lf 121508719730837)) (node (lf 12617973920) (lf 1004393987374891044) (lf 12617973920) (lf 12617973920)) (node (lf 7852564549) (lf 8117450179329202356244) (lf 7852564549) (lf 7852564549)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 1826959) (lf 8855391997673941401616) (lf 1826959) (lf 1826959)) (node (lf 1745093) (lf 1004413778718703654) (lf 1745093) (lf 1745093)) (node (lf 16712081639) (lf 6936723459416915230756) (lf 16712081639) (lf 16712081639))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 8855193845887406506012) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 1004423676739420234) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 8707854084876131860516) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 9150422825756193669166) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834291348) (lf 972852292208951304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018041) (lf 7748515317645549535288) (lf 17249018041) (lf 17249018041))) (node (node (lf 119307280490633) (lf 1135024766928781398) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297241) (lf 1004400582565707784) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766869) (lf 6789140490831622602772) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050873) (lf 945864778902536262) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 9297861658262689251352) (lf 319523) (lf 319523)) (node (lf 1777863) (lf 1004406082942500914) (lf 1777863) (lf 1777863)) (node (lf 1925227) (lf 6936777502612443775012) (lf 1925227) (lf 1925227))) (node (node (lf 1946296333) (lf 734172510832263184) (lf 1946296333) (lf 1946296333)) (node (lf 8633913991695749628042) (lf 8043708243428550230044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 1062972122370768988) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 7231925411090868355114) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046451145187332) (lf 1134999476013858856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12013838485) (lf 8855364996966898057270) (lf 12013838485) (lf 12013838485)) (node (lf 9076798001593970114710) (lf 7453223273088327909388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 9003074058645175894072) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 8855121781696298680336) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 1004400582834143244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337443484827680) (lf 7969759133148945661972) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3260681) (lf 990910671452045392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 30239321546759) (lf 9297942723055982067736) (lf 30239321546759) (lf 30239321546759)) (node (lf 15772246155) (lf 1004421476508172344) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 7231970443788607258660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 13892722831) (lf 13892722831)) (node (lf 892941) (lf 8855220874082240544808) (lf 892941) (lf 892941)) (node (lf 64327672078421) (lf 7748299118475156291592) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205973) (lf 8707709972986590625834) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 1098979476094877844) (lf 8043735292514105196622) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 136903762043033) (lf 7969759128750899150860) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719085) (lf 1062952873400860732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 6862945479326081286160) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 1004403881905946644) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 7305757411287486660628) (lf 1892515) (lf 1892515)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 2751782949) (lf 9298113859841822457880) (lf 2751782949) (lf 2751782949)) (node (lf 129757137633420) (lf 1004418178778546244) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 7453376408669798318116) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417976457) (lf 981891931351760920) (lf 88520417976457) (lf 88520417976457)) (node (lf 385065) (lf 8043735271623384268840) (lf 385065) (lf 385065)) (node (lf 134705007206611) (lf 8707610875103090622472) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880279) (lf 7748461271151486107698) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 1135014320964337722) (lf 1253401) (lf 1253401)) (node (lf 1107986675685179542) (lf 9298140914424935563348) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675162) (lf 7748479264659274694668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 7969903274725300846660) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 7600878292670588829712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17181376672) (lf 1004406082002976804) (lf 17181376672) (lf 17181376672)) (node (lf 2007269) (lf 9002902902068126203924) (lf 2007269) (lf 2007269)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 90117) (lf 90117)) (node (lf 221207) (lf 8855274904083629555728) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1004418176631062564) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 972858889278717972) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061028098951421958) (lf 3277173) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 8855419023669752184856) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523106831) (lf 1004413780866187334) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 7748542328248197529636) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170760) (lf 1135014318682636312) (lf 87970662170760) (lf 87970662170760)) (node (lf 7583686673) (lf 9298140890235679752232) (lf 7583686673) (lf 7583686673)) (node (lf 134705007239381) (lf 8117333079141820743688) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926621122649) (lf 7748515314347014651954) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48932092846089) (lf 1117005970372755534) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136281) (lf 9150666042126304673878) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 7969876222341210996748) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 1098986069003206724) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 9150566924451595370512) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 1062972118746890278) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892521) (lf 6936741473815424745508) (lf 1892521) (lf 1892521))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 3959775243) (lf 7600842270470639566876) (lf 3959775243) (lf 3959775243)) (node (lf 50033618231379) (lf 122610311200848) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 9002812839971183280166) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 878297596123529256) (lf 14161240211) (lf 14161240211)) (node (lf 133603213631667) (lf 9298113871936450363438) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 6789068428839538032652) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615723) (lf 7969885253729721565240) (lf 8389615723) (lf 8389615723))) (node (node (lf 6789122479188201341064) (lf 1135039058432458864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 1004413776705437704) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 7748371182666264117268) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 9003002008747719229510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 8855193843688383250456) (lf 1400995) (lf 1400995)) (node (lf 1777801) (lf 1004418177570586674) (lf 1777801) (lf 1777801)) (node (lf 7181262891) (lf 9002812838871671652388) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 10537246853) (lf 10537246853)) (node (lf 4093992997) (lf 9150548916650155622428) (lf 4093992997) (lf 4093992997)) (node (lf 51133264076883) (lf 6272523563778688778248) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 828755795293700138) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670547) (lf 878304193596047406) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443220153) (lf 9150666024534118629430) (lf 16443220153) (lf 16443220153)) (node (lf 5973401625) (lf 8707601870102859120652) (lf 5973401625) (lf 5973401625)) (node (lf 70926889558125) (lf 8707746011679214305340) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 6715317483540607893520) (lf 12550627475) (lf 12550627475)) (node (lf 1126003273486450842) (lf 122604942393356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942183) (lf 7305712375291212873748) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9002984000946279481426) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 7896044216647034552344) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713357) (lf 891816085010505788) (lf 13624713357) (lf 13624713357)) (node (lf 16980517101) (lf 7969840206738331500580) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 756694357796782104) (lf 1187857) (lf 1187857)) (node (lf 11068532865973654683660) (lf 9150404808059149271080) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 64327672045637) (lf 6789140484234552836104) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 972870983906623530) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 963877534855512118) (lf 5838659603) (lf 5838659603)) (node (lf 30239992635415) (lf 8855401038958056620110) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117012018962530456) (lf 7231925394598193938444) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 139104127525053) (lf 8117540273311982485564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 1004413777510744084) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 8707709960891962720276) (lf 1990819) (lf 1990819)) (lf 3522845)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 1319055) (lf 7896134284241535614992) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 1099000915631702052) (lf 1728707) (lf 1728707)) (node (lf 1958119) (lf 9002956945263654748180) (lf 1958119) (lf 1958119))) (node (node (lf 9731907717) (lf 3277175) (lf 9731907717) (lf 9731907717)) (node (lf 3825541129) (lf 9298239960631389061144) (lf 3825541129) (lf 3825541129)) (node (lf 12322920481182758518798) (lf 1004423676470984774) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194641) (lf 990882084149657636) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 7583637521) (lf 6863008546213539004462) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206597) (lf 7969822176946659196936) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259286072) (lf 945853783786258482) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210760) (lf 1080980471888609364) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515703) (lf 9298276037806919712880) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 7969939272735994298380) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 8117540277710028996676) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 10805813401) (lf 9298275985030361579536) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 1004410480452206634) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711983273) (lf 765702101975515172) (lf 16711983273) (lf 16711983273))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 9150368772665060474908) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 1004423677276291154) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 8707709970787567370278) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 927848736896958504) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685090995) (lf 9150566940944269787182) (lf 12685090995) (lf 12685090995)) (node (lf 12618104419557713788950) (lf 6125057699778824273932) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255135803) (lf 7969939296925250109496) (lf 8255135803) (lf 8255135803))) (node (node (lf 7969822190145161576584) (lf 6198790635077291409424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 1004423672310235144) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 6789149498030877360148) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 8117513259410799607882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 6778331173) (lf 6862972505321892069400) (lf 6778331173) (lf 6778331173)) (node (lf 50033081278475) (lf 1099000916571226162) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 7453313358275015016484) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 878304191582781456) (lf 5301739535) (lf 5301739535)) (node (lf 7315365931) (lf 9298239962830412316700) (lf 7315365931) (lf 7315365931)) (node (lf 51132995625029) (lf 7231754255613330292744) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 9002839863767970807850) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525703317) (lf 963865988708352046) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684927125) (lf 9298113878533520130106) (lf 12684927125) (lf 12684927125)) (node (lf 66526426865689) (lf 8707610877302113878028) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419804) (lf 8707755018878469062716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 7895909104260166680592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 1062926485121654796) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 9003002018643323879512) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 7896134288639582126104) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 1004421476776607804) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 7305793448880598712356) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 878301993096364056) (lf 5435957263) (lf 5435957263)) (node (lf 131403384971431) (lf 8855274917277769089064) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 7453223270889304653832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 8707836073776157229098) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 1135014320695902262) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 9150666037728258162766) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 6936804511016068513804) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513899808129212) (lf 891820483728162884) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 7822203192758487072784) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 1004423673115541524) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 882786896194338836) (lf 7852630117) (lf 7852630117)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 1826971) (lf 9298086833846011674640) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 1004406082137194534) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 9003001981259928535060) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 12416524455) (lf 6862945485923151052828) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998050958) (lf 122609103142986) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952557) (lf 8117540260117842952228) (lf 17248952557) (lf 17248952557))) (node (node (lf 82814444134824463330082835) (lf 954870333855924252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920815357227327522) (lf 9297978763947629002798) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8117540287063797563540) (lf 7748515291257270468616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114361) (lf 7969840217733447778360) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715094462601) (lf 1080981571400237142) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639145) (lf 1004384089891045384) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 9003074034455920082956) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 9003074065242245660740) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 1319065) (lf 7895909108658213191704) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 1062972119015325738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974441) (lf 8707628904894762926116) (lf 1974441) (lf 1974441))) (node (node (lf 11476885643) (lf 95668450910254) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422562) (lf 8855256896282189807644) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 1004423677678944344) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 9002893904764476096550) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187346) (lf 1080971124227833896) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685041829) (lf 9298276001523035996206) (lf 12685041829) (lf 12685041829)) (node (lf 8191327264458147414166) (lf 6936714439023520940044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 9002983986652628320312) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 7822104113566684741648) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232299) (lf 1004392886252634124) (lf 67624059232299) (lf 67624059232299)) (node (lf 1585317652275527712) (lf 6789167512429386874900) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3178761) (lf 972892974139195472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 1026913085091496068) (lf 8043564126041450856472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698537163) (lf 1004413779926663224) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 8117396144929766834212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 9731956875) (lf 9731956875)) (node (lf 892965) (lf 7822203205952626606120) (lf 892965) (lf 892965)) (node (lf 46734814781461) (lf 6051198663690790535176) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 846770193803214890) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537312389) (lf 1080971124630487086) (lf 10537312389) (lf 10537312389)) (node (lf 846777896962130068) (lf 9298140900131284402234) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 119311441764505) (lf 7305676342096147333132) (lf 119311441764505) (lf 119311441764505)) (node (lf 114852675792886373586534460) (lf 8117477222917199183932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143888187405) (lf 9297861653864642740240) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548475) (lf 1004393986301149204) (lf 1548475) (lf 1548475)) (node (lf 1925351) (lf 8117396136133673811988) (lf 1925351) (lf 1925351)) (lf 3408153))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 8043735262827291246616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682628) (lf 1004411581708681284) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449731119) (lf 8117450188125295378468) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957257) (lf 954870333587488792) (lf 5435957257) (lf 5435957257)) (node (lf 130853629149350) (lf 9150512894450206359592) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704738771155) (lf 8117306057544056471560) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130791) (lf 6936804531906789441586) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 981891933633462330) (lf 12282159239) (lf 12282159239)) (node (lf 828762948696850582) (lf 9150548947436481200212) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 7305757406889440149516) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 9002902928456405270596) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719730829) (lf 9150368766067990708240) (lf 121508719730829) (lf 121508719730829)) (node (lf 17181409464) (lf 1004396186398179364) (lf 17181409464) (lf 17181409464)) (node (lf 7852564517) (lf 8707745989688981749780) (lf 7852564517) (lf 7852564517)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 999887088542466190) (lf 9150539902853831098384) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1876165) (lf 122606687223846) (lf 1876165) (lf 1876165)) (node (lf 1974503) (lf 747687703466000420) (lf 1974503) (lf 1974503))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 12416524425) (lf 9150341751067296202780) (lf 12416524425) (lf 12416524425)) (node (lf 5436465169) (lf 1098989367538040895) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 1116982328255512604) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9150512897748741242926) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 9002956938666584981512) (lf 1761367) (lf 1761367)) (node (lf 16711884985) (lf 7969876246530466807864) (lf 16711884985) (lf 16711884985))) (node (node (lf 119309428007061) (lf 1080983770423492698) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515689) (lf 1004403881100640264) (lf 1515689) (lf 1515689)) (node (lf 16980353243) (lf 6936714443421567451156) (lf 16980353243) (lf 16980353243)) (node (lf 17249050865) (lf 1098987168514834502) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 6420223625954293252120) (lf 352291) (lf 352291)) (node (lf 1630345) (lf 1004410480989077554) (lf 1630345) (lf 1630345)) (node (lf 7315742795) (lf 7231925407792333471780) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 878287698908119056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 352293) (lf 8043735265026314502172) (lf 352293) (lf 352293)) (node (lf 8043744303020015894674) (lf 1099000919389798492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 7748434245155675324458) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657363) (lf 1135014319756378152) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443138213) (lf 8043735279319965663286) (lf 16443138213) (lf 16443138213)) (node (lf 1777753) (lf 738667310071709708) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 7305793462074738245692) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 9150269686876188377104) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 1004403881369075724) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 8117333085738890510356) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 1062968266563715152) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 56628540153895) (lf 7896026202248525037592) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 1004423675531460664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177963) (lf 7305757420083579682852) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 11745222795) (lf 11745222795)) (node (lf 4093943821) (lf 9150368779262130241576) (lf 4093943821) (lf 4093943821)) (node (lf 51133264076821) (lf 8707529810309797806088) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114389) (lf 9002857878166480322602) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910035) (lf 1135014320159031342) (lf 1677910035) (lf 1677910035)) (node (lf 1098981675118133396) (lf 8855392031758801862734) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16711885013) (lf 8707628891700623392780) (lf 16711885013) (lf 16711885013)) (node (lf 141304224653501) (lf 7969939299124273365052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 7600815242275805528080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 846758098034458644) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 7453331363877431509012) (lf 1990891) (lf 1990891)) (lf 3375389))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 8043744270026546003992) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1004421477313478724) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7748524313849688014884) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 1080971123154092056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 385041) (lf 8855392010868080934952) (lf 385041) (lf 385041)) (node (lf 121510330785941) (lf 6789167505832317108232) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 9002839868166017318962) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 954876383787122766) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986125593821334) (lf 9150666041026793046100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029609626) (lf 7969840193544191967244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 8117477227315245695044) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 8043600150440423374864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 1004410480049553444) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 7748542319452104507412) (lf 1876165) (lf 1876165)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 155653) (lf 155653)) (node (lf 10551816850932691550222) (lf 9150422809263519252496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1614019) (lf 1004421475165995044) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1098959680724140052) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740061028098951421956) (lf 3309941) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825541157) (lf 9150566928849641881624) (lf 3825541157) (lf 3825541157)) (node (lf 61028197556295) (lf 122608834707526) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 7969903257133114802212) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662154376) (lf 756694358065217564) (lf 87970662154376) (lf 87970662154376)) (node (lf 335889) (lf 9150666016837537234984) (lf 335889) (lf 335889)) (node (lf 121510599237781) (lf 8707628889501600137224) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528305946681) (lf 7969876243231931924530) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84626873552489231146975240) (lf 1135020368882270286) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279021593) (lf 9298276023513268551766) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869853) (lf 8707745985290935238668) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 7969939303522319876164) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 9298140877041540218896) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 1099000915765919782) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081637) (lf 7231889378995314442276) (lf 16712081637) (lf 16712081637))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 7181131819) (lf 7822203199355556839452) (lf 7181131819) (lf 7181131819)) (node (lf 102158438002440724053245970) (lf 129757338239056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 6936804525309719674918) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 878301994170105896) (lf 14161436819) (lf 14161436819)) (node (lf 133602945163411) (lf 8043744282121173909550) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 6936642381429482881036) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 7969903268128231079992) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969714099905612644488) (lf 1135039060579942512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 122604673957896) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 7969732111551181389844) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 945866977925791818) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 9150341748868272947224) (lf 1466531) (lf 1466531)) (node (lf 118760544960648) (lf 1004421476105519154) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040960235) (lf 6936804524210208047140) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2885984269) (lf 8855419025868775440412) (lf 2885984269) (lf 2885984269)) (node (lf 48933972369477) (lf 6567671468958578475016) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306045013) (lf 7969822195638356869162) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295408787) (lf 927848737299611694) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 9298239977124063477814) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882073) (lf 9002749775282748817420) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 9002893916859104002108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 6862891436130552741904) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486385306) (lf 1004418175020449804) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942187) (lf 7748434233061047418900) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 9003002015344788996178) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 8855274908481676066840) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 1004411581171810364) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 8117414159328276348964) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 878294296514854936) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 9297978760649094119464) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 6936714436824497684488) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 1062942977796210730) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258023) (lf 9150548944137946316878) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 7305712370893166362636) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 8707836083671761879100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 6715398548333900709904) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 122605479264276) (lf 16980091037) (lf 16980091037)) (node (lf 1597603) (lf 9002857866071852417044) (lf 1597603) (lf 1597603)) (lf 3359007)))) (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 1826977) (lf 8043708236831480463376) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 1004396186532397094) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 8117540251321749930004) (lf 2023655) (lf 2023655))) (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 92919941079177) (lf 9298275989428408090648) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 1062972120894373958) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657969233) (lf 1062939679261327396) (lf 8657969233) (lf 8657969233))) (node (node (lf 5570224147) (lf 878301993364799516) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 7822239238048180518958) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 8707691939896383438856) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130777) (lf 9002956961756329164850) (lf 16712130777) (lf 16712130777))) (node (node (lf 84628054252200188107194376) (lf 1117009268907638868) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 122604673818632) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 9002956940865608237068) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 8707836088069808390212) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 6198808653873847435288) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 1004418177033715754) (lf 14430101703) (lf 14430101703)) (node (lf 1876137) (lf 7748398213060121411620) (lf 1876137) (lf 1876137))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 9297942725255005323292) (lf 129204361715851) (lf 129204361715851)) (node (lf 118211795902611) (lf 1062972121699680338) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 882796791798988838) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 963877533915988008) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416606373) (lf 9298140893534214635566) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419557713690646) (lf 6272631652368769122316) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599027) (lf 9002956965054864048184) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161560200) (lf 6420151563962208682000) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 1062972116733624328) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 7231871355800711905300) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 9002956974950468698186) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 7600842268271616311320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 1004406083345154104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 828752496758816804) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 927820693310300176) (lf 5301723147) (lf 5301723147)) (node (lf 7315218445) (lf 6715398561528040243240) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045651) (lf 7969624018563054534664) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 7231970447087142141994) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876933) (lf 963877534318641198) (lf 10268876933) (lf 10268876933)) (node (lf 16443220133) (lf 9150548933142830039098) (lf 16443220133) (lf 16443220133)) (node (lf 8120901657) (lf 6789167508031340363788) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 9002902924058358759484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 1062972117002059788) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 8855364980474223640600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832672909) (lf 1004423675799896124) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 882795692287361060) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 878304192119652376) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971407) (lf 9150422822457658785832) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 738665111048454152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 9002983978956046925866) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 927848738104918074) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669491) (lf 9298239990318203011150) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765561280206010400794) (lf 7969822179145682452492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056831) (lf 7748524331441874059332) (lf 1056831) (lf 1056831))) (node (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685090977) (lf 1062972117538930708) (lf 12685090977) (lf 12685090977)) (node (lf 7315693637) (lf 7748515297854340235284) (lf 7315693637) (lf 7315693637)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1237135) (lf 7896161305839299887120) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1004410480183771174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 6272640672762163413028) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3506553) (lf 11342585993) (lf 11342585993)) (node (lf 11342766217) (lf 7822176177757792567324) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998018190) (lf 1004418179181199434) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 8707836070477622345764) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 7600896323561772761134) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 8707745983091911983112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641107641) (lf 8707709980683172020280) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119309428007063) (lf 1117010366271782998) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639129) (lf 1004392885984198664) (lf 12416639129) (lf 12416639129)) (node (lf 12839492372788973043740) (lf 6272631656766815633428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056889) (lf 7748542346939895201862) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 1319057) (lf 8043483061248158040088) (lf 1319057) (lf 1319057)) (node (lf 14564253893) (lf 1099000916034355242) (lf 14564253893) (lf 14564253893)) (node (lf 2039977) (lf 9002776810074652622884) (lf 2039977) (lf 2039977))) (node (node (lf 13624500363) (lf 116561319460899) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981793255562) (lf 9297978754052024352796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953375891) (lf 1062972122102333528) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 9002956955159259398182) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981044251920580612) (lf 1116985077504344104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 8043618185729653817398) (lf 12685041813) (lf 12685041813)) (node (lf 9076798002144061571222) (lf 7231862344203410636812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 8707854095871248138296) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 7895891089861657165840) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1004393985764278284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337443753328672) (lf 6936741465019331723284) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3211529) (lf 990907372917112912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8855220865286147522584) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 122607895183416) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 9731956871) (lf 9731956871)) (node (lf 499725) (lf 7895990182247599030312) (lf 499725) (lf 499725)) (node (lf 64327135158293) (lf 6272559592575707807752) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 7969840210036866383914) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 1116988376039227438) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675520901284) (lf 9150666026733141884986) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16711885015) (lf 765688907835981836) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 9002920938456868274236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 6420223621556246741008) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 1004396185324437524) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 8707691946493453205524) (lf 1990887) (lf 1990887)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 8855392002071987912728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120959836651660) (lf 1004413780731969604) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 8707745998485074772004) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 963859940656201752) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 130853629149326) (lf 9298086847040151207976) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311307530389) (lf 8707601867903835865096) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 7231952437086679138354) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277862) (lf 9298122900026426048596) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 7453331359479384997900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 909834882237677636) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 9297942718657935556624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750106329248) (lf 1004400584444756004) (lf 140750106329248) (lf 140750106329248)) (node (lf 6778560549) (lf 9002893894868871446548) (lf 6778560549) (lf 6778560549)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 9298113855443775946768) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 1004418176765280294) (lf 14295801989) (lf 14295801989)) (node (lf 16175128745) (lf 7969741127546529169444) (lf 16175128745) (lf 16175128745))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 9297915703657241051164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965201) (lf 1099000918181838922) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 6936741474914936373286) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 9298086850338686091310) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 8707836055084459556872) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 8117450199120411656248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715631349897) (lf 1117012567442522202) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515673) (lf 1004406080123928584) (lf 1515673) (lf 1515673)) (node (lf 14832853149) (lf 7231862348601457147924) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 8117513257211776352326) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 6862945483724127797272) (lf 417827) (lf 417827)) (node (lf 1777861) (lf 1004411580500721714) (lf 1777861) (lf 1777861)) (node (lf 7315742763) (lf 7305712384087305895972) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 756694357259911184) (lf 9731940491) (lf 9731940491)) (node (lf 499755) (lf 8855392004271011168284) (lf 499755) (lf 499755)) (node (lf 8929188018558074372242) (lf 1099008066416705644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 9002812842170206535722) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876947) (lf 819750800632234030) (lf 10268876947) (lf 10268876947)) (node (lf 16443138197) (lf 8855401025763917086774) (lf 16443138197) (lf 16443138197)) (node (lf 5973401685) (lf 7748371178268217606156) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 7748515319844572790844) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 9297843639466133225488) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 1004410478438940684) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 8707628896098669903892) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1098997064119550032) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 8043600154838469885976) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 1062972119954849848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 7453331372673524531236) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 7315365925) (lf 9297942731852075089960) (lf 7315365925) (lf 7315365925)) (node (lf 64327403610181) (lf 9002677715489687502856) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549845) (lf 7969876238833885413418) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910023) (lf 878304194132918326) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675520786580) (lf 9150539936938691559502) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14564368537) (lf 9002776796880513089548) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 8117513251714218213436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127537679366701088780) (lf 7822176171160722800656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 1004406080929234964) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 7748479269057321205780) (lf 1925315) (lf 1925315)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 8855401009271242670104) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 1004423676336767044) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 7969885242734605287460) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 1116976278524944408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 925743) (lf 9150539916047970631720) (lf 925743) (lf 925743)) (node (lf 134704470319301) (lf 6936741458422261956616) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 7969840214434912895026) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 963883583041880142) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8855419057754612645974) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 8117414146134136815628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 9002920942854914785348) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 8855256889685120040976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 1004411579561197604) (lf 565315) (lf 565315)) (node (lf 1876133) (lf 7969903248337021779988) (lf 1876133) (lf 1876133)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 286725) (lf 286725)) (node (lf 1319067) (lf 9297996761853464100880) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 1004423674189283364) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 7969939277134040809492) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 3342709) (lf 9731907719) (lf 9731907719)) (node (lf 2751766537) (lf 9298140881439586730008) (lf 2751766537) (lf 2751766537)) (node (lf 43435743043599) (lf 1004418178912763974) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 8707773020082839044132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 878294296783290396) (lf 1204243) (lf 1204243)) (node (lf 925737) (lf 9298239969427482083368) (lf 925737) (lf 925737)) (node (lf 119311307415701) (lf 7305712368694143107080) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710259515480) (lf 9002893911361545863218) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 84628054144109948558278664) (lf 963886881576763476) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1405154423445192728) (lf 9298239996915272777818) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605909) (lf 7748542315054057996300) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8117513256112264724548) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 270361) (lf 9150666003643397701648) (lf 270361) (lf 270361)) (node (lf 12027664488512300269574) (lf 1004400584847409194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974501) (lf 7305676355290286866468) (lf 1974501) (lf 1974501))) (node (node (lf 80396297311661228071944203) (lf 3359103) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 32438747488267) (lf 7895990175650529263644) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 134155384815696) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 7969822193439333613606) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 9150548926545760272430) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 7969660049559096819724) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 972878680488017976) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576596) (lf 1135043458626453624) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416524441) (lf 1004418174752014344) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703452) (lf 8117306064141126238228) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 1098989367538090058) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 9297915701458217795608) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1004423675128807474) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 7231952429390097743908) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 837748699420712976) (lf 1171471) (lf 1171471)) (node (lf 7315218469) (lf 9298140883638609985564) (lf 7315218469) (lf 7315218469)) (node (lf 64327403610195) (lf 6789032397843495747592) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 8117396148228301717546) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321931657349) (lf 954858789453594670) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187365) (lf 8855364999165921312826) (lf 16443187365) (lf 16443187365)) (node (lf 8120901717) (lf 6272640659568023879692) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 7453376421863937851452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 7600761199080276983824) (lf 14698111115) (lf 14698111115)) (node (lf 1126002723126591642) (lf 1004421473555382284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876579) (lf 7969795161945964691476) (lf 876579) (lf 876579)) (node (lf 3391763) (lf 9003074072938827055186) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 9150422813661565763608) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722061) (lf 122608163618876) (lf 14832722061) (lf 14832722061)) (node (lf 1135039063399416036) (lf 8707709969688055742500) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973581) (lf 783715955561054232) (lf 1140973581) (lf 1140973581)) (node (lf 3154468903) (lf 7822257249148155150376) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045589) (lf 7231862342004387381256) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 7969939289228668715050) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893331) (lf 1080971125167358006) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9150566958536455831630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 7748434228663000907788) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131196) (lf 8707854098070271393852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 6862972500923845558288) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 1004418175557320724) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 7305793440084505690132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 8855364976076177129488) (lf 1269911) (lf 1269911)) (node (lf 1459221260487139394) (lf 1004400584578973734) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892551) (lf 8707836061681529323540) (lf 1892551) (lf 1892551))) (node (node (lf 11342520453) (lf 3408249) (lf 11342520453) (lf 11342520453)) (node (lf 11342766245) (lf 6420223628153316507676) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770998051014) (lf 1098987168514752575) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242064) (lf 7969939285930133831716) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570256915) (lf 878304192388087836) (lf 5570256915) (lf 5570256915)) (node (lf 32439284424723) (lf 8855256906177794457646) (lf 32439284424723) (lf 32439284424723)) (node (lf 134705007206549) (lf 8707709954294892953608) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130745) (lf 8117540267814424346674) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462613) (lf 1135023667417153620) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 122606552866852) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 8707836057283482812428) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 9002983993249698086980) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 1319069) (lf 6420169582758764707864) (lf 1319069) (lf 1319069)) (node (lf 15503909063) (lf 1004421475568648234) (lf 15503909063) (lf 15503909063)) (node (lf 2040049) (lf 7969759141945038684196) (lf 2040049) (lf 2040049))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 129205167022219) (lf 6863008536317934354460) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361361107) (lf 1098993765584617535) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 7748515307749944885286) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 981891932425502760) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606357) (lf 9150666020136072118318) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 6567779557548658819084) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 8117540271112959230008) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 6862873421732043227152) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 1099000913752653832) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241853521) (lf 7748380189865518874644) (lf 6241853521) (lf 6241853521)) (node (lf 3326211) (lf 9002983996548232970314) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 11342749829) (lf 7822203197156533583896) (lf 11342749829) (lf 11342749829)) (node (lf 12175328513094792527882) (lf 1004410481391730744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 7748461263454904713252) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 499749) (lf 6862972514117985091624) (lf 499749) (lf 499749)) (node (lf 51132995624981) (lf 8707493781512778776584) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 7305757423382114566186) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108257235077) (lf 981891932828155950) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443220117) (lf 8855419042361449857082) (lf 16443220117) (lf 16443220117)) (node (lf 12691900403601495457816) (lf 6936741460621285212172) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 114852675792889672658288700) (lf 7748542341442337062972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 1099000914021089292) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 7748461254658811691028) (lf 1876163) (lf 1876163)) (lf 3326229))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 9150512885654113337368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906414733) (lf 1062972120223285308) (lf 15906414733) (lf 15906414733)) (node (lf 7449960527) (lf 7748515306650433257508) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 927848735823216664) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7896134297435675148328) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 7748371176069194350600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113038991888536552793096246) (lf 8707854088174666743850) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 8043744303011894837332) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 8707691942095406694412) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 7969885260326791331908) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 8043564121643404345360) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248526521) (lf 1099000914557960212) (lf 17248526521) (lf 17248526521)) (node (lf 7315693605) (lf 7969876226739257507860) (lf 7315693605) (lf 7315693605)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1826967) (lf 8043735258429244735504) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 1004411579695415334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (node (lf 12416524453) (lf 7895963154052764991516) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 1004421477716131914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9002983975657512042532) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 8855274920576303972398) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002017000365523092) (lf 9002893888271801679880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018073) (lf 882806687403638840) (lf 17249018073) (lf 17249018073))) (node (node (lf 101715094446217) (lf 1117010368419266646) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 1004393985495842824) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 6567779561946705330196) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 9002920943954426413126) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 8855139800492854706200) (lf 303139) (lf 303139)) (node (lf 1630405) (lf 1004403883919212594) (lf 1630405) (lf 1630405)) (node (lf 1117024664420122792) (lf 6789203550022498926628) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 9297996768450533867548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 1099000919121363032) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 9002983976757023670310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 1116999921246863400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 8855274924974350483510) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061472918) (lf 7305649320498383061004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 9003002001051137835064) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127827) (lf 8043465042451602014224) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 1004396184787566604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337443753263136) (lf 7231889370199221420052) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3227913) (lf 1098993765584617552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 9150368770466037219352) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 1004418177973239864) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 9002839860469435924516) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 11745239183) (lf 11745239183)) (node (lf 892989) (lf 8043564134837543878696) (lf 892989) (lf 892989)) (node (lf 51133264076869) (lf 7231790284410349322248) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980582645) (lf 8117414162626811232298) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822122132367603810436) (lf 1116999921649516590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675520901268) (lf 7896161339924160348238) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564384921) (lf 7748398199865981878284) (lf 14564384921) (lf 14564384921)) (node (lf 139105067049149) (lf 945859281344397372) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 6715371526736136437776) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 1004400583371014164) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 9150539907251877609496) (lf 1384489) (lf 1384489)) (node (lf 129755929673868) (lf 122608700489796) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194343) (lf 9002893903664964468772) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 963877532842246168) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629116558) (lf 7896161319033439420456) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330785989) (lf 747672310303211528) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130743) (lf 7305739413381651562546) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1116999922454822970) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685277846) (lf 8855419056655101018196) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191345281055680184474) (lf 846753701128798220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 7748542345840383574084) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 6863008529720864587792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17181409440) (lf 1004403882979688484) (lf 17181409440) (lf 17181409440)) (node (lf 1941733) (lf 7748524305053594992660) (lf 1941733) (lf 1941733)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 8855401004873196158992) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 1004421475300212774) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 8707610890496253411364) (lf 2040039) (lf 2040039))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 6715398554930970476572) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 122609640030288) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332435) (lf 7969759143044550311974) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8043735274921919152174) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254355) (lf 6051198665889813790732) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 8707746009480191049784) (lf 2056315) (lf 2056315))) (node (node (lf 119309428072601) (lf 1135026965952036954) (lf 119309428072601) (lf 119309428072601)) (node (lf 2039993) (lf 1004410478170505224) (lf 2039993) (lf 2039993)) (node (lf 16980353237) (lf 7305649324896429572116) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 9002956972751445442630) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 7822176175558769311768) (lf 1351843) (lf 1351843)) (node (lf 14564237449) (lf 1004413779524010034) (lf 14564237449) (lf 14564237449)) (node (lf 7449960523) (lf 7748434241857140441124) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940485) (lf 878294295977984016) (lf 9731940485) (lf 9731940485)) (node (lf 352269) (lf 9298113862040845713436) (lf 352269) (lf 352269)) (node (lf 8929206034056095482002) (lf 5460866824533992112136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 6936804527508742930474) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235091) (lf 878301994572759086) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685090981) (lf 9150548930943806783542) (lf 12685090981) (lf 12685090981)) (node (lf 66526426882133) (lf 7969732107153134878732) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 7969876248729490063420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 6198808649475800924176) (lf 12550643867) (lf 12550643867)) (node (lf 846779546229620890) (lf 1004411577950584844) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942181) (lf 6789203541226405904404) (lf 942181) (lf 942181)) (node (lf 3522827) (lf 1098999263142838352) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 8855256894083166552088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 1099000916973879352) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091621) (lf 846766895268331556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 734172511369134104) (lf 13892968591) (lf 13892968591)) (node (lf 7315169293) (lf 7822239234749645635624) (lf 7315169293) (lf 7315169293)) (node (lf 48933972254741) (lf 6272631650169745866760) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 8117450191423830261802) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 9298113889528636407886) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 6789203536828359393292) (lf 136903762026649) (lf 136903762026649)) (node (lf 139104664527037) (lf 8707809062073997606972) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 8855193839290336739344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548445) (lf 1004410478975811604) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 7969840197942238478356) (lf 1925283) (lf 1925283)) (lf 3440925))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3825541159) (lf 9150548914451132366872) (lf 3825541159) (lf 3825541159)) (node (lf 61028331806795) (lf 1062972120760156228) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 8707755005684329529380) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724123619464) (lf 1116982327987077144) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154452497) (lf 9298113868637915480104) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 7231889363602151653384) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8707709977384637136946) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 981897981551394894) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 9150566962934502342742) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 8707709956493916209164) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 945863679390908484) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 9297978747454954586128) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1004413778584485924) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9002920916466635718676) (lf 16443613413) (lf 16443613413)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p29547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41fe1ce907ea0cf08d4833505f8d6a417a80ac3fd202940c61ff9030a07316a481c44978b5a125a158c24305610ad612182b48567090c15945758b5215d222ec40908b912462d68490891f16b424744958b5a125225cc40b097109ce120827284df09041374275848209d215bc243056d12fe20584be8977102c25d45398b5614e229bc5ab0a6d14d62d585348653091419442b984860ae2219c407086514c62d585308a6716ac299457d8b5215f22bcc5a90af115de2d485768af716a42bd50c3880e43221ccc39921854276300904ca117102c845507b848641ea2f2c5e5213941961179064a01f16ac807436f84820dba3eec5b510d2227c3ee83e7036640340f080c7016e03ea86cc18921af21ac3eac8930fa909b613682730c260bd286ac61104e5434e17880dd01ae02623f3c7e70409216643888589017224c40550d18462040a867c6c9219b105441488849b6304247a24dad9b5a36c2865c23307ed0bbe3c482ef0435432603a86170865431e06e80db005910561fe8414a18b175c0108270a1871bdc757c16b06ed36be6d784c709c213746f64daf9b5e13542688dee9b5f381c2748f84897b102c25e4dad9b5a36bc2748eae9b5b13542688daca183035c7fd50bf847e184482b801104e542f60d981de90ab1e5485b84a310ba217c454889f10ce215483482010a5542ee3ca85470b1e429c85cc22310e6077c3f1c81f0fc542de0dc872b094615ba85ac093216708c40d14e919d2239bc6ce84cf1ce519de33b86750bcd42c60b58372a15f088c2c790ad8f2a41a4855c707215321ac448c8931121429e111858f0b69429630886368c0b01a4023809880ab181402a50a39bea3e3c2648f88a143384c7c884d31f893d161fe8041026a41b420a44bd8d6a12f2759c40b080a14526d8cdb11d6a134c7594de59bca3d842698f44897b049425e509f881219442f3509d8bae0084139509b840e083c0d15099809201a404c50978032008404c5095a1124232849c04702ae007404c5091a122132c2618e70a1233a3c26b8e6ea11f16ac2b1508d80d209ca845c5a90b5612e2844c6150c261e2218ac23d0629421e11581a2a10b1ccc1e14e919d22368c2658da69d2313942698e90a1071e741fa47bb90ca1eea7b9cf731efa11f47c1508184821844137507f84660f841fa507d8e660f1283dc651016a0ada83cc22f07e1356e6ad8d4f058235fa6adc2d7057a356a7f0c2d51fc141de341867f0bcd153e28e854e88230ff42084d279a4e060c0bf8d229a4f35b40be8d26a0eb03c40798cc6a0e733ec6d9817f1d89105e2f68416905321944145071840e083c0d5506f870a1b22836c82b0f9f20743e7405580aa094a7f7c6171fdd41ae2fb86110e5941a62a385b4a0cf035c080506587c6418e3ce83f6a0c308d41fb4f9387fa17b42094e77880e16b42d5843290031c3c38c8788820b225c40040ff820a082c07f41ad835a17cc2f78f92835b39d42f58e76835306a410481aca0bf049425f436787d20d9a82ec0370826416e03e90598f6a208a82bc5fd04a5415601b8412a0a7101c03780df0865414629e854314f10c96016816f064a0dda827c5fd209b0134129504b805a06ec10d50498b6e0774823c869208b227c3ee472f8a9a372a396c72f0e5a179a821c23501ae040a129c23f04a509c612082709fdf09047f750418f3e0e5c1fc503f8bf21c4c31b503d880e08d4081806f01b210ca81dc1b50ae1124e2d680df092540e639a84af0af121be438886ea06f08d4081411580960454016503582d608cc1ca81aa83fb1cec33a878883f707ec10381fca06713a40848136a0631824031842aa05f1fc43dac8990f6940b633d8694a03317f472885f7203140ae3d28820a0531d1427386caa04f08ac0d35025a03a07b408a80f70189408e06281e503d2086a810c06700ca004480e901f8776086a80ec1eb01f2031280dc2e71d8940661698f308f571eac44186caa02f1bfc0bb8376906f20dc44b8820a02b17c402084e9082d404e34986910f11404626a810b026d403e37f81770a69403611182050b6a1f944548866a0171fcc3e6c87b0f9940260b086e90316401e38590058fae21c444a50038cf21a52800c20b04120bdc3c183789ff719ec17b4dcb87d2057c37583690e162024454888c999f372c16982d1199d372e66082d919e91c5e05680c48e1b1c3438b878886df1844149836f00e209ca08bc1171bca0d1c6e54117869a0cfc6eb4007800e00147fd4115822e045410d44938d0a124a7ffc5ad0d0a125a7fec2cb1c613fee34d83148ffb16b424947b18f621ff2419c865106520b644b88368f4b1e944164ff988de3a327fbc16d0435212e3d5884a90071eac4014ff59072222442447f9912e1fe23e2c87f0f8905d60b88175005905be0b9816f00593fce0b4816700593fc62fb86949fdf01d41394fed87aa3fae11783f69fd32054454889a9fcf0b4c16882bb1ab53f9674a82d91a7d3f8e74d82d91a893f8616c82bf1db13f7e2a485470a7a29fa7eeca1b0a8228527edcfdb0986135c78c4fdb9e36132c7954fd98ef61de42038409092d3f5e12080210bae09d2191c2410baa0c8c13a4fd58eea06fc1e14fd38ef63f46036807104353f3e1fe84df08213f367e68fcf006200d468f4fcf9f9a334c01d8cbe9f9b00cc01c803f1981) (ReplayFast.packedGroup 6 0x44620a7c23501ae053c8bc9042a33716440f0519982c21ba429551979cce0a1c6875195902e21da8c9c59121fd46462fa8414a31f0e7c8c6c79f07f145260d983cf229143fe1e790fea293452488c518b903616d2407d187101e21ca0a7c23501ae419c056918d05d6090c8c5838b029e0fe41f8877707a60adc2ee80bf063705bc016831b06ed463617b877907ee0f4c887518ba202419c056824301ae08d48c583f70eea1de417b85e520860114034908d005a174c15b81c3063f0c7c1e1518ba202419c05680d707a6443c15b85d3211a410a08ac0ad048604528c4c223036a1614873d0e70b69048e1c181229f9f1c9c0d98fcea30f0e0c0af86eb06d1461616c82d31a61460e6b782d11ca9450e39291429fcb3f9416982d11b1d46060bb8538a223089c8884a398b0628e28bfc725215945f6113818aa2f71ba4384412382be45ea08fc123023e086a8bdc795044e15348884b4f8e4e1c945a7517985ea0bc43bc868307f20e6c1c5908c9fe30f848314b67873a068a5aec1bf04351cee3ba87370e763fc42f34a1b96ba126c50d4a2396ce126c51151778f2e195c39285830ea145d68ba8a2709362daa8bac49d093228428b9c68501be12528aac16522a945c6056916ca2df0254081516d8c960ad283ec3dd20f945ae0df9084a29345240f0426b82ca1bb4102880d06cd053e06e826b05ed04fe09f814f00591f7e02280c481d3150c0b0906b0b71039e0d983e7044203a40ed80e701da1efc3ea818481d31f7c3ed87d50f5e03a40c251578d0a455a8b4c64f056d459e3928750a2cb45240ef4489891220f641e886ca2bf1634113915ea2c705dc29b516182da14da8afc54922bb16d4851874ea15b1e44856515ba18e0bda8acc40b081215da8abc0df05ed45563768366a2a7124c83d90cea2a3219c2db445788ae071c2bd514f838a086a8a6c7270e4a2d4289ec39307f21ddc3bc913ca29743f40f051498fc2206287fc1b30e4e43fc0f051478faa1efa8a2c04b0189450e0da856ea28308442bd513f8aba06a289ec26305ee08541bc50cf81be433a89dc4650d2944e60cb8047226f019c04c5135a14616d2899c211020506361118549025e0634853513182d6069a897d07b08e5200e42f88688f53214c43385b882bb1e84830415b82ba056c18a88030f51435e0d990d6837b06ec0de802ca22f070c10d50d7879e445a831c23520c541f60df907c831b435c0c6512d8cc61daa895c6f90f1144a63398488a24f1cdc1e186af8d5e1e22892c22f22471e841fb51218ef20bda88fc86f0b6544762c887910b6d446e3ce90caa23306cc88bc727076d445632582b29fef0b446aa41478b563fda09dc147027600b2889c2a1076d44462dc90d70315443e17882f70cfe0ada886c5f52217010c207824d0fee20aa884c2150345441e068848aa20b1cf42be510384660e9c1fc5101812a410a87fc75121fb1f8c45250fb812a03fa87cc0d9020543de6ac82df1dd543d620c8444a1e701a413850f18876040a856d0ad0b6d43be3088270a1db19ac24450eb8e4a15c2874c0d705e9439e82381e0a1cb198c80150e381ae4352870c01b056d437e0d981e0a1bb1e8c41050dba08a1f4a86ac67b05e9433e34282f4a193184484650bf9096209a857c87b10ed42b63a890a390f621a284ac7eb10cd41ae3d78866a0d308bc1fc406780ca019c10d47ad8f5a1f9282ec5f70c6d415611983f8a093081443a5033818a40a600d8098a04b17c486750238f2240862c885b4a03b1c5c06280db05e1402633d82f29f9f0edc40dc81b10e51f7611187dc9b97012c81148b180364082457c04b204909b6120826c915b090486a48558dd22152455c547215922a61209094914f088c824489f87fa417244ec545201122662a390ae912f36bc85148938f2a41a2445c3831b9522262f590288e5f0e0c3974883848241aa20bc3fd082d21fe1fe905490e31e8434a4865808a4072430c041206510961ff842488570ffc215436987d20da2130c23904c1097e11c825e889f1004227424d846e093218bc23d062d0c4e11e831288270ff4209481f80823f3a207c3fd081d129620184a4884f0ffc213442987fe10a23e3c81f0f8d029e40f80a69037207c40d480f903e203a3ecc81f0fb1081643882048fc321c43f0481d90e221823ebc8710fad003e40e800e8fef20743fb47bd903a1ef2403c81d100d1eb643287ac90872194421484d90ca213243ec87f10f920f643f883c90a3224c42848579126215a089c89f022521ee44f889c90bf227c42f4817913e205a3ffc89f0ffd1fae45487ea8f5f22a43d7485d91522172429c8a910a520ee454883a902b22a440a480991522022377c87b0ddd21e643d8882902721ec40948639112218a420c889108120e644488388f8722243e1485b9132216a41fc899107d172644b85c88f47225c3d14847912e211a3b9c8b10ee521de455877290eb22bc3b947ed915a1dca3f5c8a70ee51bbe44586ee8b9321d42e447e990f217223f2c8770b9108163f582048f8f1fb410247bf8fd208123d7c7e50409044e3e38112814f1efc053400f8f5e003a3d6c7ad001d1ea63d4800e8f4f1e9c00747a38f46003a1dac3e707690ede1f383b6889b1004226445188021142253c403094d426614790be851b0a3484c508d8482423284fc243213d)) (q (ReplayFast.packedGroup 6 0xb3c15d8ed2a5bf03c40798cc0a5bb0be445e52db802e006433b48b18be21052032c0ad00ca01a445892d9a21e0ac28b1c6ff22c54b5e305860d0f1148462a39210a5ab1bac1b352d38bfa0a7241ec0ad01520bd2245c5b7107a122a968c29920ad4b3e3c1877f0d6e19da037c06f043509a6134837884df0e441d1826ea59b0cbc19581f6a59716b406c821a8e5b090420386170e5923de2c285b491eb23d447b85e6a56b150495a49958a862652964c5490b1e383233ec67d0bcd4b1e05682b6a29f16a48a752138f3e484a962c22f07e94b0e26484e109be320490f8c78a5832ec426484e1178a49f45e752bf836a4ada95ec53d216e200c2d952bb8446077a95cc22909361f1295bc22303c14ad63ca917a986b327491a8c34a5671a6c18a47a98f2a089c3d49198a56314745b152af908e1292956c51d23814aae085810918851dc62b787710f5d2bde2a08af6a5531aa425f52a785ea09c2952c2c7176d4a8e2e48639250d4a863ca9188a53f301c0ec8bf88e2b16ac38a81a10ac54a7626d84cf19514a6e0fa85a6a3ab00cc8ea4e778b5616a473b52678b5616b493352618b5616b4930525383da451250dc5ad24a629dc0498a1aa3d3042c26491e8a41f041411e85c9062e18e490752998832145294bc2f504e94a5615b82f4a3c303cc8f05293807e04d2948c3490a254a3e53c83cd14c12e5e2d585ad1742430c5cb528d8b5616b462890c318212aee2d585ad15750a46148908ca51702b415a52898e2a4a225b4cb590b1a2da2944c19b0a12423a943c5a90b5a4a16057845ca5072f9c82f8bd6a50308641068102a4ff06649204b8785fa2cb2565cb87159549f627c921e970f16145c34c3385be0b14619527b82220c5a93cc47d24a149de1a88cbca4eb0734939c7410b4d49c623e851d14d548c60f885a90a1e48c2937c3e90dd61faa936c64b056d49ae1b08c1489f713ec90e52698c861722933cbf121862ff2932c19b2481498e2358bec8fb31f643b95261982a430c639525f8b5616b460f90c3191149762d585ad184a430c64852238b5616a4911525b9842430c645525986a2301a92bc64b0ccd47e62b291f8a437104490d882aa4ab1c1c44887eca4a715342d5854316e5494603186090851493e2a68b64a11716a42d6847d0aca2ae273bc4bb211600742ea8e76a49b089c3ca924b8b6a4926854870aa48f1a64812524589ea4872921c69b0d954906282908e9097058411385430f2243642da40038c7621244258839104e11440018416a47f2084207523d869206aa91dc7ab104d48e624c8b76a46f02dc23a44ff89fe487255fc5a9157e16145bc52358b5216b4919c0b50ca21172918c7610b4d41263e688270821149e1a181a68a4b149c2928487090a4122917c0ef08fa26c2067c5ad14d2126453a40cd819a033c3d1522d91221c2a051c4d1014548a62d49228a45716ac2d4905e946b28d42c28591150d48a653985851461489e2f88f44a3ff207c8ff882a96fb05242d34b758b5616b4535849914f92dbe2d585a90b0616345b74ac18b5616a45ba8581170128562d585a90b0616445604131a0da04c23e1c49b14291ede03e80bb0f861eda5b0c5ab0b5216b45be849916c1489626084c5243a2f12911c11b097d48762d585a92439488626084e909a62f3c5e2921f8d52422a90ec11b0975486e3e78136a4332f145dc905f8816417a90bc38302692aee5df90c317691d4e3c88752910b160c55d40078be2220444281051052001c20a52158d421c9c18b521384660eac1fc52118b1a1b0c44990a90e1128e61ed9084946b28e451a4a218a9a2882907c3ad056d4836031825ea4171844900469f8d3e1a8c1da520988fa2822903d1f9109b2134402419f8e6215d204ec09d040906560cf8195043548160e0857ca407028431d844ea4030dac13951ff8f9e04d28c0c6ff230142fe85f8414a3fb0f3c36551fb8472096412d87aca3f3044435184a6a3ef474443a50cd82fe02025a9c5f50086104a55bcb530b0a2ada3f4c317100e1fa2051d0cd0d95017e11c80a300be003a8fac5db0dc147ce3d8882aa3930c548e48804a35b016c13e91aca38b010c8e251f1905240528f7c5030dc147b626886c8a3d7134c20a51e9830204d28f3c0a1089d47960858134a3c71fdc12651e1806e105482c807ea3bf076409b51dda00a06228edc5ff0eba1b828ecc8790d9136c62748db0a3af017404051d580ba05f404051d38c86113a510ca210a8626ea8e8c0d10409473e30b807504e947360c18080a39702943218450a39320a420a51c78f1a222a092c1250d6a0ca2837d06f0269471612687f51052104a8e1c0ad0561402e01f8135201609328e0c6a3022212928dfc3a502a2069a8ccc545233146f61f387270fd546ee021803f1b6d46e6121824105e51ace3d091028d5f1acc35751b78e4e1d428dac65508ed44a60689128a36705b40d244898452032c24485b8845b030411681f8a36308cc1f851af806a0a242f991ad810240be817824ca357016c01b80812353416420850078dd205843ca8227200e06228d3c1c90e7a15e28aec79122b9469606980d50059468e0d9872707691f163c885830b6d03d6110886710da1ebc3e281cf01e946863bc8fd305ed467e20c8516a33b08d48c6c3a9231945e617b910f0ef23fb288cc3d10542) (ReplayFast.packedGroup 6 0x458434282e50ef23fac67b8e471d5b09e414382d319f1391e57889df059e0b4c24d8f5899ef391c21c8cf70efe1de43b3824d0fea1eec4148b5321c237ac7568d111f02016c8664e479c8e33de13c828719f21a2c67b4e478efe1de43b3824d0fde1fd43fc882916a6391c870c68b25d23d0a723cf6b1d5a344402e860904bd2e0e1838309137d21b62e685cb10da0f7c99680c50036036c986486d8ef20fdc7f5820b0e2e0314178801b04d90a365448543170501963168064827f0b047104065827e019443685cd0ef24b8c1fc9301041608cc8b0828d01ee391c97292df04fe17e422186291fc63f943828f28851b0124146809907a64382971c13f00ca21b43bc92d3808a0fe498082332052219209fc06510da17342e587790f0604fc1fc8209260e4b4c2fe80f705d64b8c15a83b900360ddc13a5313965e0bec51353078ef24c048b086850bfa333c723828b260e4c4c4ef530785160c244ed8499206d3ca64f08309160939b61c289b89a87350c6b782bf1d91391e8c28e549a870b641608d4c827f0194436862d027d22a679482c11d8517ee184830713b904fe2fd87830b961de41fc9301045e4584454820b0b9a350c3bc930122c21a142e692e5264a39b4995813f0516385e4ef849913b5350e17888af87a64b1a454c209009a0314983833300360ddc139413f8bd239547238ce3058238849728e1705023902033c07104e50196436813f07da0194998833f053603dc97283ed0b9a1e1c8b082ed261e086c0c9806700260f4c15b40f7a64e350a033c3ed0f0e22a404c930f00cd019643683ed027e0a6c2fd85f9067e173c2e685cb0f0e1e0c0228443087618a403280f70126021c0a786872516124470d80af005a22bc08f85310a2a3f7c98e82fd060e2b4a032c13f10da0a6c8b0839d00c94cc62e685cb2607419c9818100a65f2cc417d8a2883cf02ac0f3532da58e0f5438b52fba5f639d298ed32116f54bee16c8d34a5bf387c16c8d2a80cb01144548064a2c34c7418482fd060e2752454c77f0f0e1de44548069072a026281bce8d05b234ea09fc13f0b9a172c821868701b240da80fd321151215245bd4ced82121eb23ecc07504e110c682c8084827f18b443692fb265a33b43ec931d0c52289c1f689df0f064b7c997854d0a8e26e450c813f0a82458209fd30f0b9e172c80f8431028e46cc06d813ea65f33c41408e1ca5bf1e0c1b792e525be14dc70d8541143d4cb63168ced0b9a0c1498e868515e2126c1e9932ea2c3458450f52dfa5ca3fbc70d8395238f15344dc4e6d81e64cb4175932a99db1f646764e1b9d2a0b047174ced860e0bf418485cd0bf618a431689e113aa1a144ed84991d1233b49928e6d0a9a151c8d58e1a9c83016c9754d439c660afc6a147d98a7617343348e410e3618b41be838b07a60f841ef839d265e4b7c4ef8a2713fa280c51489cf1372471c1f486eb02be1c9c3c6821f05021f640c552dfa5be03cc963932aa65f3a3499182d9258e34ea8e3c38b07c20e744fe8a29238e26e2984c0db26112bee57d830514314cb696f80f325164cae67a93298582337a993c2d9058234b2992ce8d26460b64175928b1a754c8e74682c11c5539062f485f90bf618b4183830906820cac1f0839d13c626ac32b8e40967b05840af8b3ca64315342a38a74a63f1bac908530f84224c3c178531da63a277c17c89f0a63b0bec1828ad8a63726e417d8a54a633165c2548510a03f1a143c3843320a6006c80f53178a9a4a82869d1bd0fa101963c3804501320194869531586de086a989d2df1a7603b467653118f2a089c2a685b883cf079c062501f80e6443c80f82f0a3931fec41990309c8339d474d8da91c8233d48e4804109d21a6c0bf90250f26222c140805b23c23a328e4ce751d3636a4720804109d21a6c08491c8a61f0eec059910ea61b09cc178530b87760ada984c0ad05e14c1e10581eb0e2e0bc2982d0d90b714c0e06c8686a60308d41fc52ff80ba4baa97ec72b212943e62e685cb208643e434352fb867e21b2979c59f0ec921b6979886ca5f349242dc52f38bf20b5c97952f78dd61c2a916c6eb24594bce2fe877f0ef21d9c976862d25e54bae01b92eaa5e70b0471185cd015a0ad41758e190ef24bcc1fb8feb046a1f7c672828113be4bd60798e5ea5e70c2432b830720c2278a975c07f20b221fa870d0e105e121b62fc862d10d921f606b82f090db1dfc3bc876725e6173415e85fd25da38cc05692e5056a387c43682bd1c664bb40568feb029e1f7c67a828125d521b63bc83071fd64ba2347c86d10fa1a3a8f8c3ad062e47c440252f38bfa399a978d07b08ed4bbe10383f6a5db4bb416b82d51a854bb669982d91ccd4b962e685cb25c94bae58383d115314ba618483f7046a278c1e889bea5cf042495952e585d609c400d82b4a5c70bac15952e1840e0f0a39dc77f0e7503a611380e8864b178419248af804622ba95ec581257947ae02091eaa5bb00f420952118f1a48428bfc58322fd122624d8488a337088c8cd515f8f22457a42ac54110a94afe17d92dca37f137445848f7844623da5b7c585257d1ea62a087a895832dbc560455f8abe46fa8e8c3eb23a12d9e1198b66a34303748d042698f420fe20b9c17304d14b0e26092c2a3470f3c8d1511d84464472968c04925a141fe3ce907e9da7))) (q (q (ReplayFast.packedGroup 6 0x204c51547d78612386c34287790fae26c41fc83f30932087411789a907920f4c1f089af102626f23ebc22704c60c2470d86850ef20fe41f9822f07921f5c1c183d307c227e23ebce1b0ef20fcc1e483f9045e1534113826306120c1c342866907a60f844fc87d7215212644e39365142527e64fc89c313ee27fc24c88138cae204a9b9c6eb101644f41b39373143d386e1cd8e1a84c71e0c70d82631a87386c8808d42a6a7158c2224d438cf601943bc900126a641dc9bd839b1a864df41848967070623ea9bec8c5070622da6a1c019004e19ec3bc83f9045e03141f9867f00ca0f4c1f082b726c6350a9bdc9a1061223629a9c24304820bc4983c20b26a54b9645f830912652e0e5c192e49e533ca49064afba60e0c1c18489e28bf717ec57d513f812e44fa9bcc15103494dde09e81a2a6eb090411f829c84bb08a424d85b883631bac0af83eb0f1a087c40487af0fd6461c96a81b104b94bce0af86eb23b9094e36e92f280934134129804901fd4bce3bf877925e54cd61f4815f01a24cd29b8c591245a21ac2da5337842a0402979c66325e542a6113933721524dc29b9c30d26a94dc62a6936f8f2a4bda9b6d34d0ced12ae2558534a6d71de41e992ef0cea1dfc1e183c5048a0c8415a80270ced44fe1d08151227d4da610a8102a6cf106428c5211844e48429b2c54d044e1bac0af83e90f2616442da886b10ce1f5440591bd0fd6062496a91870e4204ac019831700b601fc3dd88048c174c0434480650736182a9b1c6450ccd4d86120824506e94d7e326928aa6bb1dfc3bc859f0ed12f2e10f85b510d621a43ea90451796062244cc6e91131182e3058636a6b7468c1e781b322c94d5e3bc9356a6b30e4c980535787164c02340c2270a9a1e4c2dc886b112237ca33ec6810cf945ee19083c2a2ab1e343618708a0973fcc8254263871a098a89ec89122aa1ae48bd426384c644f29aac77f0f0612ac36986b6a27b0c741ba45318816101c29846b5848a102c35a85e6a0030e4c89e826320014d4e1cd83f8a6a30e6c9a7c3e107e54d3618e8376a2ab1bb40b2877f0f06215c4059154a6971524113812f21b2429a43ec243048221f29a4c1750a6d4556295915509420c3435b50558ef24152991c39f0e39386e33d868300ca18da56dc3e10dba1da24f9ce1b26450386070821a93c3278418282f913e5278656d82fb13c14d1e04980fea68b095c6d652dfa5be16ca772c0b10569386e1698ee48e471c8c70d534385a63a229a0d0451e2d43f687e81de9dcb3b9415d8e8ca26b44d48db533f8e4e1fb2391c2bb05a63baa12ec72304ba1fa299ec727245a1fb27f3c1b302be4032682c2bb1a0903de7f380f6a677128c7db50dba5da4a2c7194185a1b606128eed1dd0e114ce637591bca66f15343ca85b882ef05dc1bd40658c4e019299ad22d03661efa999c3df22494cc656e82fb13c54cae10f878d0b2215343a9d1350ea54c9e52a82f9148541561ce9054a64b0c1c17e8a3aa63b0594295530da612443a972d2e515314c1e5838305145121b64fe8b39168a2cdc4368ab2824701ec09150b9a17216da974ce35057e3512972c305139d3ca61838f28a08f411c2da52e39b4a0aec6dc52dfa08e4ada969c543160148365828305144d46ee8dd8d31057635328ddc2d1057e38828cac9cf05f62aa28c9c2bf1a69451e17e830913e543e617e830913c943868e483648faf057c3c9917d0fae225497b50df8f2216342da50cd859e0b5469f502f863228e27c0c15f25a93c5e11183cb21bd3b8651b918915053ab6374852c80cb17dc0324b718a862dc2750c0430829391e05f816e9be71bac1c1870a80cb17440324cf9a28e0622090c1210435062e079818a8d0f05dc1bc447b80860932032c62d00c90d96304920c80cb0d940328235266101961b2806505a60aec23d8279050e33e40a785cd0b964a2c8798ea088f70d9403282bb05a637cc07185cd0b96053c343928b08f63b9420d849f1dc220fc4118b529be70bf41b2823500ca0aec16985cd029e4a2c87c8093088618a451d8eeb0a9a2b6a688c1b52296459a67ccd0525ca33e267bc03500b60e1e817807e86cb01941c3836504f20b4c7f382d125ca352a5e5c20303bd277e1ef8fea86cb4584342877906ca0fcc1fc821d045e0f241e983e113be2e0c16982d1061227644f1879723250d9667b8d110cd20e7c1c583d307c20cac1b28a99160e2c145708aeb05761e3486b83e90dd634521b2c66917060b4c15d8fe705a20c247948bcb25ca35a44f189d913ae1e4c6a5836521ae345639391949a230f7c67bc2cf05a60b446bf4387870e01920f1c591223a411c0f143878ef233dc1f983f922c20f4c1ef821d07c20f249698685070e277c142828705a634324efcaf113be2c1c5758a9905a621b624d88138e4e164485643878ef233dc1f983f904121e0c8b0820b0b9a0f4c963886d06ee0cd41af92d30bd2106c1838e470fea1fcc414881316a60e1c3458d10870f3c7c68a83871be534463fa87f31052204c5a98f171a2237ac1c3c17d070d21b6178886d002209b2723c24d057646ea67bd1610b961dfc3bc838b10da0044009827319ee0d0c19883f7040e082c1e1910e99ef172c1c5916110da0044139804b009e011401785cd0bd233dc1e992c71d5a09343fa882916a60b4c15d8ee099ef) (ReplayFast.packedGroup 6 0x231c46482fb13761e3417e89b900ca03d445c936b135d22e62c891191172206416c87e11e2d232607a88c700ca26b41848a55060a28ec3bc935114b223249998a2e919319e4526849b0172164488e8869208a3c5c9b58a4a918f03d40d8860b262618cc4f048b987a244647f491b68cfb4ccc55541b183623fc433e81b1031603d41f0906505f60be43bc83f311720e6c4df48b98ef20fcc1be88b90a9a1e54113867905f60be4032936b0736276c4eb933513b122e63bc838b269d19f60d880f51fe219f2350d2fd11ed19f63bc935122c112261cd83f28363062c17d82f907d6182c07a80650ef219a411387950a9a06c44ef848926d619f4350930102ba0df41c5839b06562a4454e8905120e2a4c375931f0cee1c9c3f68a9526aa44f454b46a18ef2277c2a68795044e0fac33487831172274c4df88bb138a19dc1cd82a10e4e0fe4104934d13861bac1c1931f0fda3b144e4913d0aa2272a244c9df232a1a0454c41b18a9a1e54113818b05f20fac30580f500ca1de433481b1046a4c041fb837d07160e6c1a1832b07920f4c24486a10cf2231c49d893915ea2b9457f8677259e03440af84af15462c0a463c79505f216442da886710d2205443d911915422b9c493892915d219dc25792ce8d431e541f58b0715c22bac3758d15223106c62a68795044e0bec0328779155a4dac0d8837d07060fe410486a113fe27dc2c8918b22311a863c1934d06ee4d8433b830d11ba232c8d18591231506c6032936b0cf215343ca82fb05f20fac3bc866909122d0c0d889e3143a236c46e8a13140e27fc1cd867701a206cc0af83f91546403410389f9144906c62a68795044e0fac2c885b510d6219c4058891102a446446388c913ee28043758f8101a21fac38486a10d8206c2556c2fb0ef228a48b08591073616d41f9886707a6205488c8a02954716140da900c954316443ca92a10da30b648b342538816469c4cf418b81ea1de40c590651fe20f841f9837d07362cdc8b0848904a61ad64f5830515a50e4e6ca82c11b51062e30580f500ca1de4334818b26020df41c986b526664dac1c58a9f155a2a841f486eb0f1a153499e46b58ef208d41fb83df15510e4e3bc818b046a0fdc980837d0c1603d4032839326ae4dac1a1832b0f2a153424486b51626256c4ac8b230cee4b3c91684af10d623dc59646b58a9a1e5410f86690b2216d4435886710ae217435a8aa30da248b449e4aa38f2a250c99c893e8da319dc9679355094212bc8cc914316491ad69168b0c8727087c1be8b310f2a15342c885b5071621ac9168b0e8317182c07a80650ef21e0c0c5837d07060fe4104822f07262a7c8ca890b12124db21c9c77907e60f241fc8209040e087403283930d6a279458987950a9a02e49b58b4703662c2a35ac67507921dfc3c387790f064d841bb837921121ad49a686770812230c2be80b9262e253a1c9c3c9166227c43ca854d01720f4c5a381b3162d062e30580f50ef20e4c0c586d10cf24ccc4e08a9f168a2a8a368c9df1551062e1c980650ef219a40c5867926d6087c3ca854d0da20e6c1f983c9162a27d44f289e70b221c9c1f486eb212a16d258ac54d0f2a087c05c8b1503662d1c5898b4516392d1e2c8904723352c565858b15168b126c85446d18a9a1e5410f86d113ea4dc44f246d1860a2b745688acd159e164406583e91fcd062e10f8b3113e22c3c3ca854d0b22057c2da886b21521f540c543938ef20e4c3688b43a6662d0a1c9c1cd07262d0e03287790f064dac1c5867d07f20fcc9b0820906ee4d3419992db0cee009c59cc0c523750e4e10f8779166245844f887950a9a16441c980b90b6a0fcc1e9886926822c5a59bc9c1060a2a3a368caa922c208bc1c983f889131e54244468187364c0233ec64d0565182e3bc80f50c16451c3bc8b370cfa0df49a7467d86120bf459b906513821e4c46088c300ca12244f58681093227a433e86d107c24d72340c689166e45843bc868121f20e4c9a744898a9a089c2c78489025e429c9a582d510d2080c82281dc966f1534113830905fa27d418482fd0ef22cdc4ef89c0966f195c3c9868922c20c2417e877907a216442da839b10d20fcc43d83d3236e279a541c2d305a234a252fc725215d289e0268716940b281416b82bd1d91281675f82c11e2927e62bf903890db0b0471148139fc2356a3ebd185230512ce3bf87790ece11c43b444ab85a60aec6de4489a696080c13140f5829e03d2131c12f217503d633d86850ef2386c3eb8263241a45d45b58a2715120fe41f99001019608a411783c916862b241f4815f01720f4c1f08b55171606cc3c8859103c64474806817f01e9098e3eb8e1b1a8619ec342877f0ef219a43c1879504c6204c4dc8a5f14da1bac1fc83f3040e082411783c9146e02e4255825d09124a8443584471506215c2be84a109664c7453e44ab8a76150499084ab14f9204e2a682630f2a1f5c70d8d430cf61de433483f907e608bc40989fd139e0fa4375838302be4d2c50c83d307c24dcc501933f1451204e3bc83f307920fe4117854d044e1e5433d868507a60f84409838302be1bac2a687950cf61a1433490a9093603cc5a38b6d21a645f2409cb39156621b459b8b4504ba0b047e747d79c3619ec342877906121f5c8ba89bb07f20fcc113822f079227441e983e1140a)) (q (ReplayFast.packedGroup 6 0x461432582d1179202b40f69171258e451417b83ad077211bc6238c7d02060a548648b5306be20840828312a30b0b4c65c5183859e31b28b5c10b021245aa8b7c69b0d3245ae623922b19551d4e3c88752a2d3010c0208d96a2cf1644111915c8db308241fc46cf8db21b3c2f351658d061e22293c34f0a4d457e11a916ea1cf088c87341c7866e405a0e2c1c70389452e8a5874e891b08d41f8445388a6123c24687fc88b71cd42f3845b0af50eae1d5823307e9450e1be83f4a28317442f186e0a27b1de424741c5838a00b289ac79922670e9438e44af88aa12ba246c211091a15f2883c48f09221e0c10a8538a20b08442be50fd891e12443bf9140a1ef072488250378b3615d239cc2a1206d1cd639a87390bcd00a600b802902ad28060098a008df3183437c85e6a1a7013406250bb83de4512189c69b0625211603f87bd108942ce3518314a15f1e741f950a9806201fa844c7970b6d421e37b8788a0ab4ba416882bb1ab93f467e88274a08f0ef48b44fe98cf63fec7f482f2a06f06cc8b290d6a0434c547fd46b18036036c1398ffa8d5b1ac43568788a00f1be43c486b10a713fa606d82b69fcf09e41b248259fd20eda353c84110491a9635386a50f113ab611083d101720782426c69b02224acc42684a498b31c942c3874a82a705040a990c68de7316410d46f18de61bc42f348638f3e0e7c83445b982c21514756442d8f3e4c02042c79701090da62169172810b08a424e85b88107095c1b44001810a0004041459590c616527f0c64908b93f3e8dc802d218e01a417b4f818a324aa42894f2d82d6068a78cc5ff23ea199a78bc409080a17742e7866708e512e635484b88b97172c2e986669dd708841e880b91a213b8e323866682730e7c1f94133827200140994ed384163fea754c10b02123c0a723c5ed25b921562c08854835b19540d64b118e662c4270dc79d26a1380e37d934c9be30e0c7c04dd78ce6441a6e7c037237d1a1e37f86868fb3185c3ec4dbd87ba45aa3f4c23d0fd12c2e2a0900682b7057c0ad49958f2a16d247fcb0b132a23fa585c54d0a8223d2170c2e11615363e6c782df059a38926c7cd51058e34d2694c9931336128c4c542e19a520b8416582dd1a5934a66948d33058e353a694c2df1a5136260c9821a9ab7225c6d784df098a382a431c8631049350e2fa91c49a3313442748da2964f2c9c68c4b7187c2057253ecb7114ea14f453e4b718a922dc2520cd43148a15045204d438a9a4b4a347c7970d1e16da162ce551ade0b147644d29859a0b847114b27964e38bc1668d3e9a333bac6c782c51d29345e05291d29a2b35ec73182c51da9344e11a83e121053416144827d1d511eb603187ac99ef18bc07a4cdd9fe642ca66cc10b0be213447a24cd79b9a375c2688dce9797042c2698f4496e713448124b6d803a09ca5b5c03720492d465a884e909a63cb25a8cf2109aa3c625a2cb4519ae33642688cdc968b2d1427484d31a352d1668b84d51a252d0e13e8cf6966f1a643654b35906e113a596c34903492cae11192de964f0b1c87b48c785d6231a592cda502fa39421c3c035070d10c643f8037086104861228120964701042749024963b17c49754b198bde09320d6c5ed03592c5681b82d31b120b4481b4b13847e093c0164b1187b60f12586c38325e52c2e6bf8ed9058a399a584ce0909a237c2581c1b50b0a4aea57fc6dd0a212bd60da81b316692bce09792c895db2dcc2a18a7695d31b5c38e47ed8a9a151c3f64ae7817a391a572c407080a1112571c727036643f43a8481ba23a206c86b4ad38d86151c2c6915c955b018c1304aa18f1a15348104a9b8a8a04a40c44a9790f61d2a090c12100592a4e3ca86e90a824be2548c149210d29662378444944305e45104a479a32291c7934a4b83664b7a524c591226904863c3811d02410a36146854d0a8229f218dc0d9092105ce0b9831a948f05f47014a3d8a624d22516c20926d1078e11181e293bb06d40d98b50815717b497540a9815602a410d40f5a0aa03d235ac6b505f62772503cd0519e9231e32682b48cef02cc10d460b9fe64ddc016418b8a82059455140f581ea062c3058a91264a4c9a305c0f5031618cc50388c70ef24c0433b860a8fdb1504538460b8f2a0df40ae933307a63fc41c5860b14b228bc5278a4904464c7a33bc8c7031603d43198a070ef24c041be815d07a63fc41c5832b266601943ca860b11ce23a433b93550fda15045284a0794ae0be452247ed80ca19a43ca860b11ce23a452c8a511496292433b86e907ce1c9c89e87ec8c170be45168a3d1172291a0d8cee305823eea0c5c60b03160be45038a9103622c12548c8c70ef21a02503d333036219e40c588c70ef218cc17c8a9b15e64c040ae8ff107a6087c1c58b0915da2b8c88c81b302be474440c4a018046055a4fcced31cbe0af471549d3840e44ca33ec6c3119112be2cb85748317182c07a84af03162cba257c4af1fe2231a257c1b1118e03d40328b330cfa255c4aa867702ba0f243bc930106fa1dfc3c189cb16421e44369832b13a61adc2578b2a93a7255c4aa86770cd24dac1c5832b16322c449aa83e7164e150c37686a0939704bc2c987910a922f2a4e2c209266d232639383cd22bd231e3bc88c711920bec17c89ab26a2232446382fb05fa26e44de93331352) (ReplayFast.packedGroup 6 0x1024205819ea6a31c9c92252ef84164352842c79d07ae4bbc842534f8b22160c48b534d8b221634489534982da14ca2aac5550deb1bd4298534182aa145a99fc0b708ed4cf601384050032102406284748aaf101c205816d0aae14ca81bc3cf236d1cc6204840b0e6240da342c59d0381037e34284070812037c24b4ffd841e08240fb4fcb818207ea7e0c40508163f047c584d11f953bbe7778ffd1d314ce6202840b1f823e2c2698e0c9ddf0b0c16e8eee8cf319e424741c18382456299bc91325e6449406088d10612262a96fc4070812032406592dea66b28e4399833d0ed14c563ce822f26294c862a685432642263437a8986a64f101c205815f02c24ba2990c53b0a8614c44c3531f878a0efc3ba9315a59a41a297ec22b029207da97cc65508e54bce202840908e94ba64b09181130d4b7e4bd8fff12914b6e1cb83f2a5a70e5c37b8377041241020ddc1bb028207da967c22f07be07da964d0cd1cc54aa61158b5ca4b7167c28b52598bfe4732353c6a7093d42c61ca90b0a48b164411190aca45b272c4df520d8c8a191c3c451f58a9a057c1c1917c81c302a4070517ba2f60fda8f8c209042a44841fb511785d2445c93651d38eee0fe28e6d0770bce192c17a4a3f8a8e28fa8e2c28d060e29028dfc6450c9643a251fca3f0a9a2bf28d4ce6305a235ea8cdd04707de1e2236ac6cd0daa179a8cac83d0fbd2c062a3853d160136463ba83c4980f301c6c584d11b21293624c8a4ca3170bdc7fd918580ca4d8a8b7c64b22dd36c62f88db0a2f7082c17b501b87be41e2217d01b1d4d05c6203842f02e245ea8c1c69b062d45ee29a84b70bcd45be93682b301620bda8b5c47103ed457e1838d42a26b20f47e7512b850a443287fc2851a8515660b686f50ab214d2872d0c30889432611185850b6d019e3088066a033406431b50b38c964b1a844c3e90dd621d2033c16b00cd1bfe1e482cf25d905de37f8176a01f060c8eb500380b6400a5adcb5b2185400e14191cc8227044c3f34d11874e46c2655c1b3079e0782651c58b1a210eae3cf83aa9007088c2c29089100615ba53bc5ab225529ce1c5827294c329840a789ba94c30c241828a890c662912518c3d3091126ce40a85910366435c1e791b7059a466a478c3e902be1f1a2b8c5b7100615c2313ca771366189c1848a748c4f29dc4d983051955062e3ca818a88a729dc4d98ca3146202e411088f111e6403c53c878d216629d43d08591093629a42d686792006189c32a865b0c3643fc77585e714c229cc39b86ad08a542ce53b849d1365403e53b89b3201e127453a500f8f3a403c8728a68a01f29dc24d89b299af1e841f94cbb8e6e45ea53bc14f149e29dc0ae82fd14e929de53b8a4f05420f4c5304cb38b96417253bc2351966410480783c919ae29e465d8cb3194628c453b878d07160f4c53090d7102a226c8db865714ea416e3d09300a01f32cc11a8dd187160fc266bccb3046a0f841c59082996732cc53a82fd029e293a65dcca30b2228c265cc39b07e132ce65980d722be19ec06b82f72192410a659ca4f05f232ae3198a3e99470f7c11783f107be44941cd8a3f060e29d264cc6b90ed119de15880b10ced1a1e1c5868699171dfc3c3877925ae40fa63ecb5119ad31b6251919898b704448594c3188ea3f8423c4c21a2820d52603c4c509ba36325f5cf1b1e56134c6e84bc98ba6173431b4bab8bae173c31b4b638bb2174431b4b5ba01e3fba50fd1630fb21a1a504c6d722690c4e50f8cb30626110c5d5431399462d6c5e480f10626301c6108a0910561ef4854828b05aa316c19f8c6c9413282463e8b5b179200f4618841096b7282463e8a1f1966328c1898c0708862eac610803701e62d6c65c909d04ee30c48d4807e96b7328c1898c07141231f450f8cb308862eac0798c210bfa02ac13b904c943f0c4c6038a1f25a22eaa50fca0918fa328c6108a1f17d603cc5ad4a1f941231f450f85f119760c4c92c4b5b806e207c0bf905a943f282463e8c21143e32e46518313180e21fc41587bd16b62f2407790a9113e09dc0bf8beb00a2415a5adcc21141231f46518313180e427413b8c3123c1287e5048c7d0626301c65185ed143e2f24026905725a209dc5d58c311842478250fca090caa02dc23c4a0999461e1c10c877b0b560834504846308c22f2465c843d1966040434a80f10d16287c20c853d1431282664c8a09197210dc6458ca308fa1e1c3bd85ab0b5a1a543458b5b16c5282623784371916328c23e82190b5608342d68bc90202110421e8bab196603bc5044c478476027c3d14c318626301c2608c3119760d4490f8beb09a632aa3d6c2390f592d6e21e8419196614f45ad4c3189ba13a42688cb317d649146554a099416106429e8a08984316ac2d6805b00ba496a189cc47230a45ac1898bab22de31f42fa8787043216ac2d6917105ee0a1c8618c8b00ba4bac0798ca286270c4c21d8c8a862745bc63e8313042e1e141688bc919460b4c65c8469193211f45a988210f4a20b49288c21052a432468b8c310c964b1c1678c6d07720d0c1bb516fa30a11bc6234313862645ae15d8c30966b2cd45a943138626311e1688bc886270c4c169846f19710c4e056918318fa0c4c62383b924da4612189c313197645ac8b7918523e249b2189d18319761e1c10c820d17d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a7a6f7c4050812102c6f785131bfa381c706856509964a52773cf631d3f42fc8fc4389a67e0e2474f828504fe387274fc38904ee4d72408c5f508f50e2699f80270bba102c74f812307120ad4408810518b63a3c15d8ee69d3f0d7c1b08123267e009c2ee8fd7056a387415d8e9ea6fb101499f82851ce14d7609190c4a3db17c434d8c5b100e221c8f653558dee0dd299fd2d115c9480e0918948906f11f496e883724054cf691d840ea5cb054428a52b78246248a782c3c923610986031860904c20d8419e8f04a52b26240cf81c1269a263a830c79f20c147ce0888411104220b442387a3089e108c8e051f182460ad28e9c791168d46de336866b1306037c4ab518d8812102c3ba879d0aea267a7d4c4050812102c7bc84d11f512ba63be87750e391e663cc8ae8a2ef15948e54aad8c122ab2888c36523e62d4a882c405081636bc7c78e119c22134c7e150eda302265a85bc96b23022662655c027080a0064204849b0cf226143318473195611da525c57f0b22160c99e4a318cf21e843408e1b11ba126c4c244898f42122409187a11462256c34082fb11b928c63d08a3102461e8452589430d020bec4654a4b8f220f2410f85b310d221ec4338815149646dc7f6c2cd21ad3f561f483eb127d3b4e35989229ba31cc401384050b4a03046184d5b880e102418d4cab8b4a0312492c6631249072e33184050812072a539c53b1ab524ae28f856e924b101420484728cf3101c20486788247053c091480f8caa4cfa368c3950da20ee41f8468fa69e4d5448f459b8cd6126434741cb8b3e11ca091cfd50396048c4074139818a03da091c35f0272037c01085d7124a4ccc488849b125609cc4838ffb0246082c2cd88e092571e8433d80270bba0e6c5188cab04d1048e091862f1239249609c8a73124a04e42bf83df10c6057c11283e906be037c01085d7080e102420590791fd64dc41cd87770eea1de4139920523e20bdc29c80c726ca16dc433883b0f5e24ac4998123134124ae185892b125a24bc49b90ed0ad61ea2539c139124a0f7c53988fb20f20e6c18588e4924b0c2448c480f83963f5409c880f01be101c2058925230240041c58dd11da62464499899310c641a403d816113421e2c2a2838526ca4442769c30b2036241a6e8c38b004e177433d8cd704d20f4c655c20b25292496486822f07be41e41cd89250616448c4b3480f8396203c48688eb14e70f7c1ce9078901f0e2c80081cb1faa04e46e888e1120e08cc134935c8eaf0dc413942ef845e46320e5cfd503960bba368c233072a05ac8e983768bcb08cc2cdc39d04d10bbe09c80df05de15fc11083051255088605c822109360c14204840b12760f4488e8869208a32ac5b7892921ee24ba177c63305dd156647c90f711d90bbe0e68027003203142e785dd0cce1014204847683973f5409c81cd0396386c97241cb804e17740e5826919ae082c1eb82b721a9072e70d879d004e1774204840b05de0fdc1eb8757056e072c88290d485df19ec105820d1da63fec3c483710bc904e609c88d70f42008401385dd0bae0bbc7f482b721aa082c1fc839b14e50bbe09c88d70f423fb445d8409081643dc46a855910d20f4c8918cd72196082c45b8ffb0b360bbc816459b99ae40041d488c5101e2362177c8bb044600842eb82ef04e623741cb8aa111b115667f688bb0272235c2ac840b081243dc46a81b5044615fc822887b03be4adc2cd88dd0f221b424d9c2d90ea1166e1eb911b0b3e166a2acc0210bae0f241e8912319ae23741059085073648047fd41399fda22ec11180df119e15fc3cb84990b6e219c434885d208a21ec4d988d90f3e156446590b7079204e285bc40b081243dc46a81b5044615fc0ef917711ba0f5c2cf83ab0b37234409788b68ab31e5c111857f081606cc1e581df26f623742cd859f11aa234409790b7116e1564469537b8cae46da844c8c52302234a4d9d08911960f9c3cb857f1fda22ec11180df119e12642db886910f6411443788670cd60c1c45f9001118a26cc37588dd10ea166c39588d4a1131e5c2bf8fed1176088c06f88cf093216dc437866b26f60c1c45f9001211223129bdc40b081243dc46a857f0e4a23743ce83d726f640bc1c5820707e94dee4628797044616dc435889120fe22dc2a68df29fdb037c467857f0812102c6e888c507d2218c46c87950dd63fb446b866b09324dcc43387eb0e3e481446a87250b4a23729b9c795262216c445b85410aae234a7f6c22f0f4209a47f693729ba308bc6e8480f8f2a1e8489190cb041622dc7fd854d04aa203c47b53779016461a9b9c5dd073617947f4533d9176070446a4fd59faa4cf29b8c7950f2e26829b5c4050816055428942c58cae0b121f1c22f07c6420a7ead36b045e00842eb8fd504e637461ef8dd09fab08bc01385dd1faa0fe41f8877907aa4db27eac02722f2084411785dd13be0f7c96687791faa4db615b82f2a6d708bc1cd83df07e14da6202840b0db614429b2c49b093a26029b0c90d230224529aec30b12314d5e3ba83f6a6ab16144cf52ef8a862382972c30525c93b4e01385dd0efe1ccc94a42ef8f3a00842eb92ef03960f5c8428cd72246480476941cb8056008401385dd0bae3fa415b81cb04e643541058219042a0fe41b882eea5df009c2ee87330eaa0adc9779122833f) (ReplayFast.packedGroup 6 0x356437187770efa1e0c0ac820f041208542be849722860e241b3880d107224044ce89831a0e247410f81b523a2048c4ab4d078a761bd46ac890117d715242d0932090730014203840b0a76356429887770a6608248a1854d0a8e23cc41c85a111c120e629d8d590a9a101c2058533042a10242988783092e23bc107877d0afa23e4371815907120d9c4068223036a474409188e888f719b44c043898a76101c2058d590dea4604475854d12d100ee2cf8998800b0e242f085cf0bba10142eb803b107207c45f58d07066a0d040a88d0911ea15346af80051c8643fc7834005807620e40f883891a0e0d046848beb0bba175c0a885cf0bc223d42a68335080a001471d82d11ac500162f8847b0d321b248128881000a4aba6afc40508163bec77a8d5f1df200f49234d0990720e2401d81f117d614ec2bf815106820cd409486f51a1224742a688e09a1314ec37a8407081646046b28d091abe0b4471b4d098042175c1e983e1024609d468487051c863a8c13d910c9acb14ec37a84051dea3c1c38283d307c2342648089a712ee087c9ad4d07866a341a3b8c85d0a3a148c3b84d0786823424203847b0a3a38f477b8f0900861c14923447b881611ea5f5c53b00560064203840b02ae244c19a834117d635644c38d07012623446b2851d0172359a6b2c0b91ac9341e6838d09880a101c2058f030a3a3c02683c4070816342428e8e3d1af6341a684ce3f1a1235ee144910c9ab3101c205934897d7101c2058ef71df214742ab8986907300ec29d8eb310720d641c4839d10934c8447948398a763acc1c4884911e60cac2f0802b107214ec0b58233034d21261c4932090730f4c194403b87120d3c01d476183023d1201dc343066e10142058761107214744248e3b1ac6370477a803b1d5247a40c087c9108e12942df8285201521263b09169109236fc8958d969093042c4248e37209247a2424c5f51e8a06041688d5e907310142038f011c7a370c77b91690bea47ac83691e88ec310142058f0308f738fc8958ef88713102c1c484c509be11ec1a783371b8911ee1c484dd098a10142058a73066a3c321c4c40508160e245398335080a102c78184c71e0d0e26202840b069e0cdc6e084c91e050a4614882db05863562148d33f1a7e0b24717400f801e1c0418685e10b9e098414883890b421b821c4d33f004e17743ae8dbd056e1c8a148c261001e1c042f085cf07120a4437087611c0d0a46202933f071239c423d8e950bda102c747811105223944130800f0982143c6d28f2f082a208441581050f9e485c62d447ba67e101c1c48e7d08123a14007870104c20a442bf86b9061a17842e785dd0caa1d748ed86670a1e0d4c7448679079211f44c2891104461d4a1c4c00f0e02098414885e10b9e009c2ee83890dc211ec23891f10fdf0aec1688d5888f7130416984051e6244ac7c6438984c21d846bd42919c1a098699f84050812102c13087ef05220e247428e8f1d2615949489294871309841a482610fde101420585131bde244c1a1838903b22fac79f4389859e3d8a148c7ef080a102c0e683490a260d0c99b426185224cfc20283891ce20984321834f059e3cfa130c40508123de47c5840b1f0a15949be84071ede00842eb91f9252a213c28987b1100e098462d8eb106be048c13a4389a67e009c2ee84050812102c1c48e851d1e3a4c08886a30aca4244253884f1092201c41c831723960eb415b8e2e87130e24321834f059e11ec7b14389801e1c04186933f07120d3c1678bea980f010c2fa8e9e97d7010c2fa840908163d6c7738f50871317842e784050812102c28983530dc21d7c2394291a67e1014603400fa67e10141c4800f05222fac603ce511e3617d40218dfc97d7101420587ef0692144c389898c8fdf0d24321c405081637bc99c84cf09ca3e12148c00f267e101420585110fde0a448828fc121220d04167847b880a102c7ad84cb1e7d0a461cf898c801f08f499f8ae5004e0fec20285d7080e1024205847b0fde3adc0078e711d0a3a3c73e8e97022217c48f684d10d920d7c44082911c3a18242e4920f0c8638ba007c2d1081611ec75b87ef047a2b9401385dd07f610142eb840708122fac0078f6f1ef23e147c781110be61b24440810518b60c5c1af83ad05220adc7588edd0c1249a2007c5f50086003a5f5cae50056101400c840b098244140cb815703de301c6c1400f88163adc3f7823d15ca009c2ee83fb080a175c203840917d63dbc7bc8f851f1e04443648881110e041462d831706be0eb414882b71d62003c76e4beb88163adc20a8821105604145f54eb78d461a6c7e14beb8fde08f457280270bba0fec2eb84070812102c8128faf1f863e840888c5b062e0d7c1d68291056e3adc776800f80c6029400747ef87124cfc202840b1ca23c6c7958f3300861a8c5b9447b8712383423d87ef069e3c4a3f7d33f059e394223dc3890816383499f8e51080a3c6c5f5847b0db6443417c920288f70e242058f2b0d46044499f8e51080a3c6c2fa84071e462b9401383fb1e4a09dc14a847b1d4e1fbc30482bb241e3b12792c4071e46102479285d720323c9c33c847d13053cbe99f8405008200fc7384e0d868635ec703d33f1cc64b2416b84711d2935ee16782d305a23d942388d7a9bfb1014204840b1e363cac7928f2f1fb6)) (q (ReplayFast.packedGroup 6 0x23ec29d826b0916048c474919d06022392110c00500c20884317826b8a82150c48042218c5e14ec377800500c209ac09186b30442150417f895684d70014030854111b1088600280610a8224da002c005039a14ec6ac86f50f89001600280270032031429d85310f061ddc37a800508e21a0434a8baa80c31b1c00280270032031411a853b0bc2173c2ee84050bae101c222809311ea15348c7899680771c4c1fa40058a7617842e785dd0bae0e641c480050a82153447a8061122a00ec3a0826a80c300142a0870107120e641108060800b0e241cc8221000a14ec22889970a86240489f8151126e3acc1a381a90126236466b830b134111461cc853b08a2148c2a186350c5e239447d8123060223a2291c389044218d4317892d1326418418588d2871314ec1c443998a760e64291869d1ab221242b8c5490ee1148e29e85bc873314ec37a83990a4317842e785dd0bae148c4c3854911e90e661d58221800a14ec202840b069a0cfc1a58eb314e64c8447992d1035108163a5814b8e4e1c944b94005829615fc2028409000a14f42a0854308ee19e431786330cc6260c480898d268e168446c8221123900162cd814b000a0c342bf853b080a101c204853d0a82150c4c589a111f6167c2d085970732269448c899b12ce1e4411181b50e4a0fa40b28477088a195404988d70a4208149b245218e4a088c2a185410a3614ec8568123079214842b8459b8296001418685410a86166c31f8303024623a490989568c7f1e5c2a185410a7a15fc2038409116e236446883990b3e16842cb88c511ba22ec46a83e902ca1bb41118725036a18fc46782058922123c0638669040918fe3cb84990cd620322cdc14b0a8615fc29d8405080e10246ad844508ee024c32a852311de18fc111859a829714ec0a583898dea35641c487c58f8a153447085470b4223ca3e2c90117d624721c4c4070a7614c43c18409081614cc10a8497041e1df42be838907d21b8c6ac86f50afe1f1440187db26e215344ce8983134e26848db87250932203643a886f21911f6e6ac8407081614cc20287db0889200e2028407081223bc111844508ee19542cd88fb0fb718cc4e290968f8b14ec6ac86f50f8a24042cf854711e51f162cf854926411dc62a389008e730c0c0e846ef880a101c495414b8296261c226c5e10b9e17742eb85490a8e23d49098996829714ec2f085cf0bba175c0a5859f089a265c2a688f504d60f7c48a426b8b2e15fc135444d8a76052c2cf89990afe17842e785dd0bae484c47a8227024625341e4840508160f4c43186db12e2245428a81290e710d9e0a8839d06a5052e0a589970b4224542bf853b0bc2173c2ee85d70b3e153422688f4829741841d5853b0915018629d85e10b9e17742eb814a800b0d9c03080050d8e24520a5c9970a9a052c47a46c78b42218c34ec9870a8e265a2e3c5a10b3e247a002c061000a171c31f853b0d3a11442a0891c8d3b00142d085c68c7f168497745c78a7a148c1d585bd8a822632291c53d0a8623ca0a5c14b045607d4107851f873a069a228c40508161b6c972406180c2150403083670afe14ec2f085cf0bba175c2a6854711ea261c2cf844d8b2e09ae4c88795133210142038409088a11dc04986551dd6234a0e8c1231299044e06f894880c30d9c0028061022614f44c69321075623ca089c5e10b9e17742eb8987132e15241d588f480c30d9c2bf853b0812102c03081131322088c87b859912e2266439391a30f220f3c9ad88150252226c75986b90e9d044e030800502261a7401385dd0816074428e8d3d0586048c15a8d5683a3009c2ee84071a6e0b0c8f88d52822709ac08982db080e10242058e790a3a3a0a089c1d5080e044c28e81d10a1e0b6c6cf41d18a3a1304202840703a20b6c73541d18142101c01e8411104220b422885c5204a0b6c74041138982101c205851f0a1e044c16d8e7a822707540e882230a460f44202840b02260b6c737411381420fec205803d08222084413882d10f2114422685bd0b8a171c21184870d8e1e8c65781128a3f075420582db1b4509ae260840708162034050826b007a10444108827105a211c43c8451089a16f42e2863f0c82147c7a4847d1ead147e11184c10afe147428f84a718c6042c08781df1bb21f6c28787eb1e9a1e44363426b880a101c2058f3d0a3a3cea030c061036a0d9c002826a8d3b101c2058d730a3a35e2303c679134909ae111853b080e102409186070a8615c448089571306356c11983eb10720324135913d07e909ae1be839504d625a22b8c3ab0ae223ba303c53b132e25f41d585719ab6122e2028407088a18d484b4061836a0d9c002857f0bc2173c2ee85d70b3e088c091885f0a42265c4cc894d07561c943c887c507d619cc06888f510ce21cc245885d0f5e1fac478856f00c2181c34e86ef106210aa290c5430a421e8431790cb120114862a1885f044606d46838839019614841d5890311d21c943c886730ae21dc42454521844606d44ab89a126e2269c1f586730e4a081429088029a0f14ec202840720c22404495c0930889217e24c849b0fce150c41c815d13420eac47d483991b20eac45b47e79326057446947718ee211f48a84205840a1f9c43a885f12552036203840908163d1c28e8f4e86cf001429d84070812102c29885330dea) (ReplayFast.packedGroup 6 0xf4c1c5831906ad14c600285910f22088c2da8869208a21ac3ea84070816148c4b985310312212c0af83368a630f4c01385dd06fa0fc41f982b5040e3642291c3cf2179148600285910f22088c2da8869208a10142038409081643dc2cb851722b215d409481af040e083c3be877503be14e41e483cf12e20fd41be884a891706d439280050b221e4411185b510d221ec1e889b3168d1226203840b12be46044be4451880e102c844439991e205848768968871300140ed81fb0b221e4411185b510d2411443780031202114447c8725036a0e2445b83991606048c1e488e9046a05741f588fb0cda0fc443a838b0dd623aa1ccc3d1000a1e441118399168d11462028409081643dc2cb88ed0a2e0f3c0d9812903bd0e6605b80050b221e4411185b510d221ec202840903aa46d43a843898b2200143c882230b6a21a482281b51d5907ee001840508160e240fd88e08713000c202840b071207ec48e4389844e076c3c88003000a1014203840908160e243e887d510a621ac98885b50afe145c0aa8261269e43dc8ac857521fa243c107877d122246f429c84810b7224521c4c1db00061014203840b071246041cc81fb044e1e4400284050816098448a8161089b062409485170afe492a1ccc37d070a048c80d890712160e6445d86810f420bf448c439985f6242a1c4c38906fa0e0c80d890c8713089c3c88005080a102c1cc85170afe16d4435889107110e66002812902aa06240af890c87131e440028df3080a102c48681fb82aa168428b41db83b6171c204840b03f606d40d9899f061743dc4bc41fb800a240c11389a70f2a076c2bf85b510ce240c17f822703f60c06091895a83f70fac3d780c901a20c020edc903134e000c202840b0a2e04a40aa891f03f621a482281db25e50bfe203840b02c2057c85b41db923e0bfc11380b703b6077217fc1af036a45644cf41db816e247c2c2868f04a645644bc81af0796076a0fdc795044e001420284070812102c47b9311133e094c8ac857512f243f40d7820f0efa1c7c1f3898508e611d429c825d093242cc4cc88dd134a058437490e30522256a001c005080a102435c8003134e1e540fd85a105fe11d40608f1711ba19e412e898485ff21ac448814b06fa406a0fdc003134e1e5448182270d7200142e780270bba247c0fd857f0a0616d4435889102960e14091893b056a08143338a31091107ee3ca8227000a101c205812312b60fac0fd889502960e141c1893b12d646044cc816105fe219c1858aa3018e032406888dd130a3f649ac430b87d6267c8c6915926b206bc46e80c90f5d0bfe9888a311e2d07ee3ca8227000a101c204840b10de23dc4cf91590aea43f40d7820f0efa26148e8853902c226620a5c795000a101c2058709256a018637590b68007130403081fb0296000a135c407081624fc8c0894c84c3101c20586e90dd64d82001c6b9004e177417f826b02460d341a3833b056a000c13083bf0782081c3ba83f485ff1e442038409081616449a788e1123a43dc8ac8575044e243c0d7820f04221df438f877f07ce125c29c8911122a058437482910597048c48542918ce647da135c791000a009c2ee84090816048c15a800307a23bbc13088e10caa43dc11389170b6a1c941354003880a1024205830b0e3e1c9c39287210aea25cc4ce891711f20f4c995812b1e823d4c7ae8003094d052e35c8503000a4cfc2bf80270bba048c15a820508e20a442cb830b1a2a0f4c0a54205800a4cfc39141fb80c21ae42d08129040a07042c18123129e0f7c0fd80c105f6292a102c1290f22001410285b50452089c1ef8fcb116d08160e0879110d221ec1ef92cf037e081432b814b0e9e0f34892897480c3003c03081550596070401385dd05fe160c091894f07be4b3c0df897305420ad46da4337932246044b242ff804e17746f083d9069a0adc6d382bb1b750b2e0e087910d72001401385dd079a048c15a92cf037e25cc47687250b06089c6dd85b5059609ae54b8868801f001401385dd0a06143c99f800f1b4a371c19b8ddf0586048c15a8db880c31ae4260840b00c2142413583c9066e0d0c17f868f1c123724088830b0e4a481c90a430b800a459c8ae822711c10bfe3c88005080e102420591590aea083c3be871f0a720ddc8b38915121a238448e81610dd20e0c11391dc84d71e442038409081609ac6ed8dd917b637746f08591269e23848ac8575044e06bc10782110efa1c7c3bf8539092e2454292891084d71e4435c800504d61a3c1e888e1122e089c39285b510d221ec16b874a84d71e4400284070812102c87b91590aea081c107877d0eea14e417f83cf11c22474135891485ff1e44002897711da25c4135c6e902c2089c8a191dc84c30f441e6890e80c30014204840b04c237bc19e834f1e1e3bf42c8934f079a43dc4874005880a101c205853b000a018429885331ab21ddc104826b10921444289834f06920fd2135c53b00c2356437a857080c309ac03080050a761014205853d0a820bfc110898c860323746ad898485ff0bfc002862f1e2d0bfe83f806084d70184002853b080a102c2268987044305442894061800a14ec290806126d209aa030c0050a7614842f085cf0bba175c47a854d26d2265a002c005044214ec2028407088a025c9098baa800b088400280610a86))) (q (q (ReplayFast.packedGroup 6 0x1c7c204872b133e15f410781b303c2077c1318129120642d405c88dc889b025c49d43998f2a01841f383018fd60c04339866d0c0e261219bc1cd00064d341118399066e000c4bd8113040a1e3490183cf0e4e06cc1f38405081219cc3b988770fc621ec0f0880f206d0e6619b800301be356c33c894911a20c0c4c5435792f6356c4684337879e081439380050d86459a074c73101d1044e1028003080e102c1ab40e981d21024202866308e6169423b802700322dc406240e9840a000c203840908164dc4074898b133621544c981130246254c33991071301044e203840b10aa264c8c089670dd61cac2c083e7000a102435087eb1232219c4498229220e374446b40e9a6e2000c089898901d225fc06f8d5b129e0c0c46a40e987ce0014203840b0932419448b82230366429c4398123129e41fc06888f901d223c419b438989464c721abc6e90dd64ba2089d37102263fc439583e7040a000c20384090816234442a858111a6114437583570fd6219c9b98499220e233a1abc66b0cda233c06f88c2822706e439583e7040a000c0028229093a021443383570dd24af4089435786ae0812089c7eb0cd619b4089897a86af1ce4002808510e6219c114840708160d5c1cc87eb0dc614e40ac87c70192032c1c443998cd619b41c4c48901be09aa1abc005010a219c37587eb0cd619b409184070812102c883894484bb19ac3398952840b048c4ab820505fa2682102c003131a0014204840b040a43dc3988977134e1e4412e859d123a088c85383cf0366219c5248b47102a3fb212ec2050e62269c3c8840b081243dc4bb8005080a070448e8223079e4be452442058cf2260c001898d000a009c2028409133a16041028357134e1e443928123186211cc32a91710712228c43790a704ba247406088d887131e443a883c907a20f3448e8977045e06fc98f4357924a0816001898d133a160433c8983080e102c10285a5123a088c0da835710ce21cc091895720fe0fac068890107321eba1abc00506ad077623e81dc86af16cc24d83e102ba2362102c003131a267433c8983000a17842e7840b0dc2269c2d3835711b2081424d899709463ecc1108563029207421abc3df02b90886202840b1efe13a47db4205880e102c8c089690cf2260c46c849b040a08847db86791306236424d8003131a1afc202840b1c022c8c7bf422183e24492102c67913064ae4434887b10e6126c11480cb0e4a1e44001898d0b021014204820503de11dc32a874b09a205247ba89010ad623c2102c6791306000c4c68405080e102410284d509a63dca102c003131a10140fdce0509a237aa0eec405080e37e42688de683a3101c204840b1bf6380423e8df6830f13a46c381ef1bf5000e001812312ae061c17d88d88397211c8e040e5844e4c12001c0e5000615442cf840b0006101457f40e581ca072c4c982fd03a1072e0e58002833f03d424740e581ca157400184050816167c11040e58006067c0fd80e511f2238436e81b50f2a16140ee820500061014204840b0b3e145c0949237114d08162038409063623bc0e5849911f50776002819f11f223840d78869208a088c2c281b50dba101420588b701720d5c0ee41af8f2a23da072c1fb0006067c00284050816058436e80e5122e087c0d787d110ce081428b812909060622102c0050afe26520d7c003033e07ec0728917043e05844048853040a0e244bf80df129e0fac3d781af036625cc8178a3912ca0c341c192d48713067c226838909070e1470d892e889b067c24c81cb13350e2610f8a92840b16e4001819f01ca0e24226897f019623541658204889b037c6ad8571129d0e2606384070812120c248897e86af04a492d41879fe2000a072c0030dba05840fd86e9000a10142058795044e03946ad8187089a0b2e1be8d12830f089c3ca8161000a1f443ea885310d646642dc8995262223dc2b382cb1222120c3df40e583f6000c11387950dba058400284070812122c094835726221ea4982886b10ce0e241be87d510ae21740da8585114e42e409181870b720f243ce908300f2081c1058ae50a0a1da499a871f0efe40ec24b85211546149407288ce8a430f9c1f5894286af0d5c45d849d039624621abc2270f2a058400281b511ee161443588690faa41140c4818703ba0e14077835689171b74202840b24b50e26435880b10ce22ec16583890f5e032c064891101be242a1c4c1af0372243c51c902f061a37c448642cb87d60b2a1abce1b117d08161138a92833f16640cf41fb8006168c202840b0dba4d02030c40708161ba4030400f8bc2173c2ee85d7080e102c37486eb11ea46044754003800644fc001835702a20014202840b001e269c4cc87950dd2157457285130a2a024c2bf86b911ba08a485585b482672244383400f800607ec3c8800306ae05440bc84c1000a10142058205122a2474483855d15ca144c28a80930afe1ae400788bb1e5e04cc11487cd0b6a209c435841111224df495a420587a2000c0a8855d0b22088c00280270bba101420585150d721d4c32a91f104090d5e2a98d5883f716842ae936a83b71024205855880070e240ed81fb0006122c09180050b221e4411185b510ce2054290899d129e14c40948357223225ca2b8c0c911a90d5e00285910f22088c2da886b11220d5c6f9896486af) (ReplayFast.packedGroup 6 0x6242958383216d02ee0ee81870bc2173c00186e1040a00142038409081607c47e18f9f08fa083c05d85630a36441c2448985040223ba05dc041080e102c7cf847d000a3f0c0e685cf0bba1014204817904ae346c0d0826b1b1a11dc05080f101761f0441f86670d12127a135c40b03e63c147b04257880e102c7cf805d04ae36342388fc70bda03cc44f4257814203bc3db420f83ba101c2f085cf00061b8420581f11f3e32bc0028fc3039a16742bf8187080a102470581ef1b1a11dc050803d0caa09ac0bc81991a3603bc02e87b683e316740ee81870bc2173c00186e1040a134c0f883b109460eb20f8c57f080a101c204847d191e37e40f781f108ee1954107849b093223540ae899a841f11fc2b484a3041e01844cc8795212a095a107c40708161e3462c889b0fd61bac24d849908a205743f3918112cd077610783370b3a0cdc10781870bc2173c00186e1040a1014203840b089a1b0c4cf81dd1eda11f44c28d5b08a719e446e849d13490776361857f080e102420584d509462664883826303ba2612226c5e10b9e000c370840508163e2420484071ee60ec42518205075b0eb433c83b2875b081400183ad07672614244897d0402155c47743ad880e10242058d5b220e0eb446943b18006101c204840b12fe356c33c910711aa0eb624e8d28866f083c0c385e10b9e000c3708405080e102420581c1066e0c047c88f731f1215944bf83998cf23c5a180c1bf040a1b0c1ec822d04a723746558f16841f061c2f085cf00061b841028405080e1024205820f06020cdc1cc86c3123e094c2c48f871ee2128c23e8999220e26121ccc40508163e447c48565122e164c12943378bc2173c00186e101d20814202897912e61b0c2c38f90860317842e780030dc203a41028405080e102420590f721fa25e44b686c31ee5083e2f085cf00061b840748405080e1024205820f1ee6169c87b896d0573356c33c82a1919612744ba420f800603a4102840908161b0c4bc90f70b4d061e2f085cf00061b840748205080a102420581871eee3df436184cd09aa25e41078de921ee267c25189990b4e098e203840b230225ac00281491206095c11382ff070643620c3c5e10b9e000c37084090816098c0c38fad0996083c2ce85e10b9e000c3708409030e098c2058fad0996083c2698dff03e23d540f784071f2e326c0028faf080a11dc32a826b03363c12135c2050006101c204840b0ac64604883826b040a1e3415088eb12ca089c62c90a311250a86102878d01d21bac10088ef03b6120452f8c5884031bac100426b800a240c4b58795044e2c320c3c2630bc2173c00186e1040a0014203840908161b0c36284e31f521344274820f1f2a37ec0c3814925ba240c2b188210a36460412b87a512d621ac818937684c717842e780030dc2098c15084e304d50a8613185e10b9e000c370840908163eb4265826b8b4e083a131c5e10b9e000c37080e9040a00ac00c8409081643dc4bc890f0d86164c7d684d31bfe088c0ab855712e21ba445541878812102c2688186841f1014204840b1ef63eac2688fb083ff1e542d841df880a10242058f7509a23e920b6c407081625c48c0895c81d303a40ef8205041e000c48986c3269a1e34393816d079a2b4c3a781ff104905b60ef81230542242a074c16d03be000c07483df266d03a60e08205041e17842e7800301d21b841d6802b004e1774202840908161b0c2c690a104d6048c19482b91e223bc41d78f6903da11d2100c383242105b62bf8205041e1e3439383e7000600142ce820102da044c042812312f62524339887510de16d42d882270aae114a0b6c57f0b3a0804102820f080e102c36182630dc614e40b688c9001d098e091859d0602098c4a786730cda25fc33c899a86031b0c3c6872707ce001492a42638246101c204840b04c6441c12e847b1289098e0dc822f0afe1c9c33c82630792448a131c7a10d861e340028ad30e9e08a445088a3112221bc40e91550b6243ac1be847f2602233a100c20f040a080436185e10b9e000c07486e10bba10142eb840b04c60f3446488f502920f7c6f24201840a083c3c6872707ce000c002820084d70814107878d0e4e0f9c0018005080e102c8c0826b0403044c4c48987037202144bd820110ea19cc901420190de216440e85b50b6243ac100847d0a59021600280df1ab619e44a488d113160214336909484d7083c10286c3080e102c8c0835f0f1a1c9c131899103720f343a7889b02462054889826a84c7083c10283cd10aa1ba4361878d0e4e2b4c3a782291136235409191bd1ab6253c339897e841f03a40ef891f041e08140308003131e0f9c3ca830104c6267a180c0e903be1a1448f42638b0221544cc82570602219a12bc893044e155c481420f8812102c38f872b240a267a0efc5e10b9e000c07486e1075a0814002802b0042009c2ee84050bae102420581b3066e263c2c78795044616d44338869208a0e6438f872b133e15f410781230572256c241832912d609d41d881df04c604a44818b671b5a095c22643b1880a102c1d983b11d723af42688eba89070cdc0748205044600143ca8003131e163c2da886707321c7c204840b0e56267c2be82070716120c1e483f089070cdc07482050006263c2c78223000a1e542da8869208a0e2c20588670732)) (q (ReplayFast.packedGroup 6 0x1c2a010c0610e6203a41028405081600842d280bb004e25cc46588ed02961e542c082290aae3e1c449897110d61ba406f84e902923822013c0610042009c2ee91f120f902ee0e6806101d2000c4b783dd266d008603087310006008404289890b0a244a042c5810b1e245a010c0610e6208140108085000a1e5444990a7045222ea042c205000600144c481af122500860308731040a000c042814b004202ec0c3898911a2244c47980c703162584119839502c5031e06392de81770084042806101d2128c05d41638f3a0f5c1fa4021810a052c4358891022608143ca8061000600142f0802b0b9e17742eb8019080e102c010414b80c21cc4074800312de25cc47684a30aae25c2042c06101d2021483f88ec810b21ac4488061040a000c00285e10056173c2ee85d70032101c20580850f2a044c010c8f5001e055c8c080210e1204ce1be83d7215d008600188f30d7204cc4758021080a175c205839b024609cc472934511d104ce03083db0e66009c091879d07ea1d9c103916d1621037e4488205000a1c1a042c06101d2021405dd07f03b5021604280bb10d6001442b82050dd214ac101886710ba15b42b7864101be14a428d8133000a009c00c840b267e3ecc747847d018a2cd40508d8a8267000c2b18113a0fe018206fc2050f2a001442b86e90a56056428d889110a2000c202840b1f0a13b42b181290e160df42218233034502ee433885d000a21ac42b82050dd214ac101856f0e52000c202840b11a202ec7bf849d0936262c33c897a817701843a085f126790216002886b040a1ba43ca813280c3021405d85e10b9e000c3708205000a101c205879500c2052c2c681ff10d221ec06f918103421dbc0b1874f0e960e3c2b181128343001410280bb010a052c2c681ff10d6224403087950e0d058e203840b230203a410280030dc61dbc374874f0e9625c408983191d5e158a06fc005040a02ec042814b0b1a07fc435889101d2037c4ae86eb040245544768381024624a44a186b305fa25d206fc005040a02ec042814b0b1a07fc435889110de1e5406f80e902c60fa4375820122aa0df41c08123034221d439281db07a646c20d0c67304ba3b4c47441638816102487b8965024617842e780030dc2018410287950296021400280bb0b1a07fc434887b18b21c94433883b10d62144437887301be00841fd85d7080e102c7ea8275127e19cc06891291bae21d422584490dc61ba437286e712c6155c29c88eb02b2089c3e3856b036e13ac2778eb50bda01043d6414b80c2081400280bb010a102c20480e912f243dc4cf858103fe21ac448814b0bc2173c00186e1080e058c4b59181267626620b1c3830702240c49d83d31a210186102879501be021405d80e9000a1014203840908161b0c36286bd12f2018487b899f0b0207fc435886f10ae077c224816312d60fa41c48999034213442b48f6b090a21d20d0c40b081203a44bc90f701be021405d85e10b9e000c37082051f6a08842d3826303a1058e205840912f243dc4cf800507f6101c8c083191332128c7cc852b1e1610840b187e88227001499f82dd1d2d037e04280bb0bc2173c00186e101d2081400284050812102c06f8f831f6e3ef426584d31f7e07ec089878d034225b487b81ff12fe169c43481ef10f611dc32a8c588343000c2038409081612442479107042208543bf85630afa06640cd819f9522169a089c4070812102c4bc898521ee441c4cf84a31331037e04282050d86261406f8d5b0cf2256c46e830313490216074820500061024205811312de263c87b878d13121c940c3819f010a25ea0cfc409017610140cf8f75033e02ec00282050006263c205840901d225bc87b89890b0607fc43387250f1a044c0c387eb0ce219bc45a83fb0342000c05d85e10b9e1b842048fa6833f000c00282050176263c205840901d225bc87b89890b0607fc3c688670e4a044c0c387eb0ce219bc2f085cf0dc2101c242819f1f36081400188b507f6068636086bb0b9248fa0cfc405080e3daa0c3c3eb240502ee0748205000600142028409081602ec089896f131e43dc3c689890e4a067c4bd81871226169c23a80b707a246220cfc0df010a0fac4a4418789361264468898b07aa057205dc1dd0382134c0d0819f0176061c2f085cf00061b8407482050056006420384090816169c87b890f057225b423e8df902ae155c44c8970838306840cf80bb030e17842e780030dc203a4203840908163e7c23e85a721ee25b433c831b0541068605d82050d86102c20480e912f243dc00185a7033f02ec0ee81870bc2173c00186e1040a009c20284070812102c0d0847d0382067c36184d109d226147048475063645120cfc0bb0bc2173c00186e10382102c0cf8fc4838303a4001840908161a3c9a6830a833f07740c385e10b9e000c37081a108fa03a410284090816067c4b690f7041d067e2038409033d0686203840b0342138c2688f9c8343101c2058f9f09963e8a05dc0bb03e206840e081870bc2173c00186e1040a101c205858d1f463f1423e8399041f0ecc251897e83e3101420484750182094a0d0c0bb01d20814361830112f102ee0ee80e9040a15fc05d86c309a213a44bc81bf07b20684481822b029207440fa89850182114a0d0c061000a101c205822705fe224c43587d510ae) (ReplayFast.packedGroup 6 0x44e00182e5003e431a074c3cf15c5039e3c88a4881a308f40ad40c98f2222e2014c6fb0649005e00b801f20c6386c95f40258982443200bc017004a05740148b62804b005c11a8cb8802f03a411f824506aa0d4c01491410a1205540688cd701ce174401285df0486005c33380c505c20f440648b2681d30e6c06f40e781be236c1cd8cd713460c0c00f40dfa57e007a014c86300510346122823f073a41fc1b38c208053091411f839f07560d4c1aa86db0051032646f854d1235031e11f80250486005c09c401f818e007c0688241048621f48dc82f1019222f2068c0e3003e090412191b920120bc43bc820b07ee08fc2e880250bbe090c00b89df07c2031433380f681931de498340c7803e09041219009003e090c12082f1041609dc8c78b62810b10dc23940839a660afc711402b85760b446a7401f8262239c0418955003e0f841ef89591212087c063808312aa007c1f089590f1a00ac4a0872707be242406f80c9102e21ec86b82c10e99007e0a5893d0262239c04189550706007c49080df048a08fc2e885df04860e6c1aa835319ae391475f80e7058e199c78a4083803e24840a5893d01be09140128241002e1e7c1d4919d1182020c9628909018a02e46a48d6b06c23582041c01f1242467446082410c6225440a5893d048a174401285df002e020c1f0886312b2199c48480c50cae02e46a583611ad1020e11f801f124218c44a8919d0752174401285df0486005c1f0886312b2199c06282c4803f04c4473814b127a057c06f80c900562504459824106fe007c041811307c2218c4ac890901a2048c0748d05025216440424123829624f409888e706fe0344431890907c225640af802b128209041a786db128e04bc2c98dab04fa0212068c863121204c447380c9047e395c1a786db1b3204bc4a34083873e007e13b813111ce037c00f823f002e020c0918b6302ba034446041238106037c1208243057609e474e4113848a08fc12082431c8a3bcc75f81131d49020e0a5893d0262239c1bf823f004a090c00b83df01060d0c09182351671020e09888e701be0f841ef8959010624220a5c38b048a0904099c37506e61ddc36c4131848a090409890b1127904c6909839d02662424015894120fe25643938955046609a44a8879301be032411f85d10bbe090433386570e9a226c40a91a30262387c1b08e548263037c4aa8233073a09a44a88793019200ac4a0907f12b21c9c32b874d113620540988133848a08fc0a483df06a504c6015894112120aec86b412384ee09a45b14113854a0a8c188830f049609248fd40e78dba0f8c83f80288193032406fc02b12820f341e5895920ca2422068c09900f63392064c0c912121ae4122823f10c60f7c4aa835b02aa251c361906512b1032635c8245047e03244ac80d111ce0f841aa835b06fa0e2c094893d02be418c473802b1282039c46040d1819241fc4ac40c9839a00ac4a08245003e009412080170192037c473821f022604a41cf9355127a164429187e1114603444a8863120b6248446080c501320dfc05c807b198d044e35c839f01d3091411f835881bf484c06440d18f1e4dea064c6b9048a08fc4aa86c3128e020c4738151073a0d62041c591043e25540158941048a08fc041892107360d640948523208a031e4348aa08107087c4aa878d00562504122823f04820e140638083127a05dc1c5894b06b2058454d4083805625044aa878d043e031c0af808323e9031e39381b30fa21f4c40a904510f6435c0f082cd0ea1021610f81850a45020e4aa807900f6230411a802b128215343ee402b848a090c1e983bf040e4d5c1e040278c220a5484640078d36001c364402187860efc327928a8033151c57b400f808204c420a40059b5e225c5398e108007000c002919d0109001600282fd060e4ada002c0270042003c00280190192020c068896711ae031c06f802a81070c14064402b932623ec376816522fa048c3e889531012020a00cc00300f22b942b08079019203a406888fb000a2b940018227018e008459e855b1316356c007802b080a006420587110e362d4463e818902ae1f546e8886b21be2692074c0d111f601ec46b40c98192000a010c0030722000c3cf8123004e431436c802081bf000c049856115c903463178002801f02141be800e819318bc49940c78aaa000a042c0030c6a021205dc79f07e60ccc9694085810a22fc09182fb124502160018277024601863179160804f18d400140218dee0de2007c42d000702ec010840b081202ec87b8027001e089c102879500060014030891304c20214924889280c302ec0df80611b7a169498a40bb804e003c11382050f2a05e403080e900060014203840b12de243c05d87310b4a25cc2c0889310d61f5444880c7031204a4321856307ca146c7fe816d0a721bac3bb877d19321c22063c06106fa0f8a013c2050f2a003c03080e900060014013896f214e1cc4435897310ae02ec9a5838318da05b205dc00f01d2057c0b0816c804f102c20490f7040a1e540078003000a048c0108027030e26249938949154603240688356804f08143ca800f02f2000c00284070816429c4358891269606340ac807915ca158c29c86e30e1500860998060801f000c08988f3040a1e54002802100c2356c6e888e1214e21ac448800f0596))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c2bf87810432085c3bd820d0426180c21e81570882069411683e504ee0f3c5d48be902fa1bcc3898347180a09f460f8343225a42921f2c1d7042e10f410681570882069411681610432084c1e78ba917d205f41cd86f2879f16ac0398713077e2f640c18b92877f05fc0c08b9a845b014c072922883af014c07285a903ad00662d5801915f9055e2208157087a058410b820d2479055e21e805302c2487c1ed857f0f021dec2d585a90b5a1b5c1a780730ed611840ab83bf16b1075e54a858515f1014e0b083db0afe1e043bd80530ed6075c26784c3045a10f41a78be8859330fc620847d187908b60eb84cb099e1e041ed877b0afe014c3b58161069e2f7a0ebc78107b61dec2bf80530ed6058490f81d718f2139411641d782c2487c1ed81d70f021dec2bf80530ed608b61a78be683af058407283fb243e4a7421f8ba7193e075c5e28463192a11f421a8c8683af086410685a9016e075c07780fd0b022732029c0e507f6058490f8053045a31e42308c95193e11f421b8c86845b0f6c0b0875f243e014c3bd820d09ca135c5f382c91951014e1ed865d02c21d7c07283fb0f02084c26784c3099608b40298023079e0d4408c83c3056e055c6308bfb058630aa0abc437087a325c650847d1911014e26784cb045a03941fd816107ca10dc0298be517c611f45f040538882085c1068053087a48f40ab43e5899e132c26183db02c21d7c3bd820d17be31ec164d28907e908b61ed81610ebe48d42348461185631841648bbc82c30f6c2bf87810ef616ac2d485ad0eca08b47f08461004612ec1f281611962132c6404161899a05821f5c219041a2af4184810113910f6e07283eb07b62afa1f5c5810b52163c2c68ac6845b03941f283eb045a101c1fdc3fb0b121022116cc9d099a08b2204c5a90b5a163c55c440788fa101c26684c30996324465b8435190108b664a921d0459101e20284d909c608b490e8ca9190e10d463c4405996239dc64843fb8b5216b42c08ab887d70fac64f921d194e08b6273822c87d7133465343e58f021dec2bf80e507b62afc1f0876887b703942d48591110908b61ed822c879f130c26583cf17d10f8e10b820d0e22423c22181a287b72fbc27183cf887a2f7a116c4d917d103961ef80e483f31c74039416189c631e2072c2130afe08340fb81f9079e2b04094877b0b5205842c685810a7a4bf4543822d01ca0df4962422d8f2a218c5c44161842615fc10681f703f20f3c5608c67045a0f6c2c18a1d0b5a2d7c06582290ef64b1410992fd14f20584828820d03ee04a43c0837d259a03941e1876d169606e467c43db8f021dec10985a916f20f345a49069065e0f0a1e7c1f90afe084c11683ce87b315fc04243cf8b5a0f3c2c0858316be126c50e43cf8b5216b41e7849b16d10f3e50b858d144907e62bf820d042607dc90e81f9039a1e043bd85ab0e821dac3b4846908de0d441e783d907b631ea1ecc57f041a084c0fb87810ef61da40fc876b08de0d440e6921d0e8211a433183cf07c60f642d584cb07ca0f6c1df43e58b5216b491c8b5887c7319c1678c0087b71c440a4856287b348742d58c791952300c2fa804308264a2421c8711088620ac62b8c870ac62e9c3de805d02f20a2404043cf8b5e324c63b8c9f180217d402184d70aca165420a43c197fe159460143bf992e159465443b3842e08343888713034d058e6028c7b188a32a40b18c9681cb058407243b18ef608341fc43ad8a32488c28843ab985e0aec60243998d321a6c1c7cc79245630ea06cc0d921e212520e3c343038d0e26376931c8703196c33081e0833b004c00d80b3013206746c4437f808a44da1bac375149e153459043758a8e152452b4373947e2bf42a48a4486cf1e8435643578c5e0d4e19b8a6f0a8229aa19bc543249d0c962cf807283d707ac38b431b80821042188c10b09a61292051c5f50086028a06fc5f109c61d1491d8416818f005c06380df07c2236a06fc2fb003d031e06f801707be1d042e885df018e18cc333430f842e086403b430b8bee199a039c7ed1fbe2bb2037c07300dd0c0e314861f03c10c062c58eea85ff072439e91a7097a0f0a178c79d15b50b8605a865105690b2e1c79130858b1dec3bc821b1fa605ac0f8883d04e90ae68d3846721ed0976354852f0c2e01d486184b9038a0972152d1c915590a8e32781e08007000c8e642a180064962135c0030da9098e001915a84c3000c367425d8006116a12bc0030e69094e00186f8838b000c0e2424b80063f3a0dec0030379092600186f082a7000c0a9423f80063372090c003024108860018ae6841f000c5894173800605ca102c0030c15080e00191a48277000c09d411580060452100c00320ed07fe001873a83f7000c441416f800605ba0f8c0031fe505d60018174805b000c01641e18006179a0efd147262507760ee82bb1fed077671582bf1a7506860d08fe283b7000c41e904b0fbd07461698cb48383000c0459135020106de43c87cd20dd06be16882d31b09068616882d31b2506362f185d10bbe176447f418987fa4b7401e90dc830b061440241878bda227a0c2c843093d05de41f849e82db15e461840e78446039a0b2c22323a5058e2658c0682b717b441b415984661b420a5c03d082100a62f1802882731e7c96d41318f4240b2091c0ad208d) (ReplayFast.packedGroup 6 0x430c0298391004e43d2042c05301be0d1c07584f3010a0d0c17840eb81d6014c2ad802301be0a4c2fc90a509e6184420c8241098215fc369833106860e040f092ab08e6116491a8177045a076463782c7185105de3c0821307860b0a075c0df068e02145e8808508862e4c0298419061e2f7a06fc08500a615fc221855b0832008c3c382190b5216b4149861101be11d4618923500364a9a06fc61104aa15fc075847320ba427434482a702ee037c5ef830f172505de5d7830f1901037e2d585ad2186037c5cf8ba1174a062c5d1901508fa208c182817681bf17cc2d585ad21860c3c6398c7700ba0a1c06f430f850e350a153cc0b24ce2e545fd8c0117fe2f4480a847d01e61a9a075c7870ef616a42d680af08ba11a434a8bc8810b014c2ad8419004615fc3c3877b0b5216b428484f5010a0a4c34a847308f22f24942408584821e043c282930c22417407583808047008c2218439010a014c279850908320394260857f041a084c198834303ee0bc411b830f17be305463c8c61187631cc5cf8c77007e4aac20181d90d46018c845827d026e31d43e492350ff204143d18c2b06ca0a9c18b430f80a613045a98043221a20ac3e7830f06f64aac8ef437b982609f45ce430f97a609f45c942f180a61064260857f17a22fec601929f021608b6020921a8047014c20c808501ca13042bf85ab0b5208b47c0810700462f445fd8c050082207c41587cf06864a7c09b4023845a16ac02984190afe16a47c08023020e144c91580850f02084c36e834307860bc4161cc6105ba0b0c63f926d18550bc602984c116a6010c41587cf05e204dc5ee82dd05862fb49368bd485e3014c26085f5221615fc106821303ee0bc413c8c1285e316a41e583d1156d08b61a48084835b1474818418b80a613045ca8b9f175e17cc8854085810a1dec106834107ed058618282f913e903ae19786b6810b0584042857f00a614640d684430f0a085c28b922b06f61c6c3c382190ef6083417882f70206062c11686630c66277c075418b84ee4584331933304ee03ac18282f913ea162c4e040eb93c203ac4f1858b137d03ae2d582fb01e603ac5668a8f15aa2e340c5422d8afe014c28c871b0736014c2bf878104590bc63c2821702c2014c2bf851724560dec25085190e3614ec042837d04321dec2d5820d0b5206b4221855d061e198c08189df07120bc450a8b80871316a42d68a2285e316a4178430f86fa086410685a90b5a2d84081917505e31ba41788853111a1e5438542f18712466452e422d8bee2f241788666835b03940b080530982329c63b8c01183617cc13c910a81bf03cc1c3408580a615fc06f8085192210dc0d6408581be014c042841900a615fc0d68c72810b037c029857f081a02143a28c8d035b10241ec4085810a17cc02984c11d42209c43c840d01be0eac2bf81ad045a145c2888439061d08b62bf922b187a2f5c1ec922307f611e20d6c5f32485037e04283ab00a613042bf841f02c206b411685f301be0c3c5ef85171d4248ac1e0869b17ad0c3e029857f08860c3c23c8473009602bc94385df028a00b206fc3ff00a615fc1d68697082e18246118c150086037a20bc5f3046e014c26083c11d4231fc36588810b9218ec31e840b98ea48d461543c18be648ea116c08502c232f42bf8473088e0b1c61a41ad875602140b08053098208b42fa83c1184a2fbc03181ad08862ebc653827d23c10f0604283ab02c208b42fa80530982010c20a882107fe08dc2bf874518462fb430481ad09ea32b434c8479254611ca116cc810e8a31fa0d6c0e5010a05841ff823700a613042bf83ad0d2e08b40d68745184a32043048ea11042172431d863d186908b665e8749068231ba042c3ab0ef61e042bf876501ca014c2d585a918162fc46048bd10bd608b411c874507d6102c5ff808508021f9441483d917fa105c5fd84ff0a0e300c1e08c050a3a2e0220bc0530982103a205cc09246a0b045f94409887211e41d683fb8bb64a1a1d5c0e502520eac6058bf1181217ac11c83eb080e0fec5ff923517e610245fe83ff0c121f9441482cd202a2ecc2318bfa8813014c2bf843926cd0fee605840704723024223808507f5101e34c869b03af075c60140858afe18240428bfc87f710041f58c0b0bd61724440888887d718ec31e8bff246a2fca1d5c3ab0bde17cc65e43ab87560b4c65e43ab87560f961698c22875700fc09480530afe10648cf9367075648ac221827d175a2e7c5cc869b01bd0f6e2d585a9187e417c64a43cf8b5616a4624905f19590eae02984c10afe145c915910b049a320463f8c3b0fe61d1434d87aa845b1a5c34c92231805075e9158bf482c7106464041618832014a0abc109189503963bd820d067e0fda029c77b041a0fe402981d702c21c4c14b8293066205841ed857f0f0e1e043bd85ab04260d0c1d08a390ed6158c039916f0755014e0b083db04ee014c072866302c61c4c81f860f20fe055c2d5935282c71dec10683db02c20f3c072c3db0afe1e043bd83e10ed5014e116816102ae014c90f83db01ca15fc3c0877b0b560f9438a83470e260cc41a183490ed641fc0398be902c631ac0ec846907d50f961f2827702ae05841ed857f08f211cc94386d717910f960b083db0ef608341e7c75f07e908b61ed877b0cc61e1c34a415782c2)) (q (ReplayFast.packedGroup 6 0xc4c93e8ba706860cc45ce8b99014f0f2c3518316810301f4067826f014e130404040a781ca008c1898781042e1dec2d5820d0b5201cc0d283a102920d041a480190b4e302c13e87670cc619948528c24810301f413780e502aa02041a0834918e20b3c6054081819e0aac3c085ab0426020453f817f17de1b741a18331170a2f741e183cd1699020606782ab01ca008c1898781042616a42d6808104e2055c6058bd117f649f436e8343066205fc95583fd06f607045468bf907862fd45378a8511fa3d1402d87c90f961e448a68a67075e17b43d180cd0f6a06e43a5844b07f6029c45241578a86008c18987810426055c93e86dd06860cc454683a307860f34533408180460c4c27b850b1962302c5f7810b0a3a00d40bf813524ba1f2c3da808082ab01f413785410a9a106415580e500460c4c0aa8271075a302c93e8331180607045fa81cb0f910eb63bd820d02ae0d0c1fb43a398c231a45ee85f51795055e6408bef0a2a17d47a2922b02ad05563c085ab04260d04197834902aa31c41e18a330796298a155c217041a4de2137c6b900fa033c01183130f021dec2d482ab068209bc1d0814902a2169c3b3846b0cc61994222860f0c6d09be03e82ab065e04a413780cf01ca008c18985ab1fbe01cc28683a309162fd45fd80371b9e409441088470a8247021d1c5ab019e0e6c1438a4085570aac35c80cf042e16ac10681a5087d0b6e1d18bf48557008c18985ab019e085c10684fb034a01cc27b80e505560b6c1d1cbd117f605fc6d842db819e0aac011831309f616ac10b820d034a01cc27b8fdf05b605fc1d142db819e16ac10b820d034a3f7c16d83a3854e2f7a16dc5f30b563f7c084828720150aae01183130b56085c10684fb034a01cc27b8fdf245612840728bf5054e0e3a137c0cf00460c4c10b85ab041a16a42df86970d361a641d681a5077e3f7c039817f04de12fc27b81071e8a0e62137cc430656116a067c0e50f02084c1c883a3019e0b6c2df8697080e1a6c34c861f075a0efc0bf8489080a310c60e8245065648041378303003a0aac19444058b5616a491584bf16da303a1dfc5ab0b524a0a1d6c023062613ec1978c42819f03940118313080a033c1d68349181612441df40cf880a0e94072817f0e2618bc60583bf019e329a202c0e5080a1c4c605440580460c4c202834907621246236846b179e0b7c65e440589820e940118313075a05fc26492c308da4b04011831308da117c10c820d0b5a1c4c2028c9d194e03f491743ad8e262fba16dc70101ca008c189862f09220eb426384e108da122c16d8bb105be498a16dc02305b60c4a245c0230626300c27d8bd0875b0e94072848b1802125c1d68bd102fe033e20c80ce892f008c236831289171c0424544918d7203941d88b6b17f6122e01a85f30d92221c3fb828704990f66634922b18710efe1538c808763008c18992c3076232045f784c509f632c21d8d2c300460c4c26e84c717be13ec63c42db89f611ac65682df178901f6106821705b604a40d18b9b01ca2fdc03e83bf0426086410b820d0de610f462781290712317c27482a680fb00d410c8217041a084c1d88c4f00fa1ee43e6843d0de607e462b810b099204d20fcc02306261dec2d5878524fa13dc0fc407d806a008c1898081251a017403e8c5501de0f621d8c023062617d45e58c5724fa48ac62f8db1186d0b6e0728bf7173600d401183130432085c2d5820d04262f6416d86f30a0a0ec42b18179087a313c21c8c5109160a1c8eb448b8f6a1fc41438810891300d48d643b180460c4c5ec84fb18ae00d43808711087a317c627869916e50b6e011831301ca2fdc10b877b0b5608343c2853b03560ec4039871d24623134011831305b60b745dd847118b90ec629d8023062603945fb8b9b0b5616b4260850d189e443413e90e51821039607283b081bf039406f4483975e2e9c2688b9e8903008c189820d042616a42d3904d03e90bc63bd820d05e111fe65d81e088f7008c235831288b708343bd83f688b3196c34a4453973e40945d74451a456309a226c3fd07fe31ca224c5ab0b522e6482f8ba6887f4a6403944279876043460a441780460c4c28187148813008c18985030a1631ea087c0690219020601a805b04fa0202086c2932415032e5c786990046499c1bd805d0a9e1294213807d0e06043408780cb093608a483585b687f7016c03e80ef18010f8e9158c4a87b311b45dd438980460e2418943c1936a15044dd43ad972a2ecc0118313043208342d6850d08be10dc60080fd17fe2ff407792088757008c2388312803316ac58080188713140c1f142ab85560f121bdcc030a3a499a178c34d07e90b0e62782170f0a0ddc61d802724d6316a06fc77b041a037a153c28722190a0e80a8821020a0424141402380460ec2141c69b25ce17c480a9227104e0e0c8ec427184e2010401b8b9284e32f7c0198b9e8383300c8f28bd08317060c14191aa81d716ac2d680ea82ef060402091fe828b0a048f040eb8c1e10ca06fc34b07e9021682f8c8680a720f4016402381be02142d580230482014c2bf877b0b52106407585191f02184436f86d3003a0a4c8528381205a09c2075c05308320214011857f069205140a883ad0baa16ac2d690c30f0e08641068293088a18140e090f281bf02142d585ad0046) (ReplayFast.packedGroup 6 0x211c3e792ad23d22e6419e8b928103002c01f80811722032c6a18b9e8197002c0aa803e8103002c0118313010211b45cf409b807e0094142800b087a2e7c040cd43007d01f60058baf174e120c34c81368017020403e8025007e0a2401183131a86026c282850117be32040be800a8137009401f82891a86026c63b803f004a0a246a1809b00fa32042f980fd00460c4c07780cb08e22ef207ec3871686017493040cb804a00fc1448d43013600d403e8c810be609343fa87bb0102008c1898c7f019610e416e8c7318c201748eb91d503e60e1c0bc8bdf1402038c85d40cb98fe2ef40dc8476813710f4040c025007e0a2401183130102350c63d846d08d6032a040c785004a0df43bd807d0e3a085c10681ab007e0a242d5818300e63f7c88681630017009401f82890982443401183130be646bc244800b00ba402c93084370a1a2f8203ec025007e0a2403e809b0102350c63d40818102008c189850f01fa00941be80230626085c2d585a90eba1c442d38a910ac503f601f8025051201f4040809b00460c4c9188d4318c20b7463f409b80460c4c235846d087a032a040c07d007e008c189808108da11ac04d80cb996a0b7c5e3409b804a0df41c44081804a00fc1448d4300fa00941be838918f501f6040803f004a008c189927d051200d46a1807d08da10dc235809b2006403c55d82df1919026e012803f051200d43dc87b50f9a1fc458c8bed23d232b203ecc7900fa2f7c3dc87cd23d10206012837d041a008c189877b24620fd203ed003201e498201fc02506fa039401183130f02085c2d5820d04261e145ca803f035630140c1807d17a2122c040850f246201cc5fc8799067a0f0c94784c517f610dc3178bfd180214745ba408181ca01f45e8803f172a3014012837d042e08340d5802306261dec2d587850e3a302c0398fdf080e1c142868b6b17f501f601f80e5172a30140118313025201f4040927d24560b6c605408181ca2e54012803f180a060c03e92c317f600cc0948c030382042c5e5818b0f9216fc1bd92ae80fb03945ca8033007e3014012818306fa085c10681ab00460c4c2d581f9180613248f487c90f961e9442387b510b6400c065837b1816142c538403f81ca2e54012837d00460c4c10c8217041a16b401f807d025205f40d18081086a11b422f8bfd176603f45ff922f180102063808bfb0e22302c2038b2280fb00fc38080e5172a122c388843d18162fec20384d116d500fe0728b95004a0df40118313042e16a421c8bfd07fe017401f8bd109161414920843d02f22fec600807d18160cf45fa823d022202042f68c090eba067a040c03700460c4c0e58bb308e230240c3841301c620843d1809b217501f601b8023062616a426885f11162072c4138bb310f207bc9398b36807f03945ca802506fa008c18982170b560834094817d03460e242b18c0b0a0213c45fd8cd9180500960728081007e009421e8bfa804b00fc03e871b004a03940408bb3172a00fc03e80230626083410985a904de10e45fe805d02f609c42f685f11812302c1a1827d8eba4a6a0bdc0e501022e5401f807d004a2ecc21c8bfd00ba09bc5e883fd00622e3c0118313043208342d684c10a0613c46058c030be2101c458810b17962c8c410882b104e311c0bd88470f9e21e45f98311094e404459b9235036a1c943c68bff180203f4050852501de23343d1408185a20202138d08f02f2072c1138be4839703bc44f4081804a01f401f8081039609c45d89221054d09c6011831309f64a240cd9241178a2f3c38084d10d322daa0e5c025007e072c23d82d11779072e0e5843d1779072e16f843d18fd06e691a82cd1855055623d8154810300941688b90804b02045d2803f010201f4072802480f736c45fa40259802008c189846d18ee17d438d826f039606e45f2822702f201ec012908e84df008c9328312844f008c1898bcb193e49f49158ca71b6231020e5c43900ba32120dcc5f5050e0e1a040c08102ae2e8c0728bff00460c4c2368157061e31d20abc02308ce0c4a040c023062611b4072808117f60b4c1d58c7e810300fc21c80e501022e545d085f5008611f42098d43019b208c41f915f01470c1424f408181ca01f401f928101e61c6c21c853b00460c4c2d585ad061e2ff402e847d1416284423886e90f2a1c2c6048895030e21bc11385b4807f00fc0408c7b01ca30140518bc700460c4c16f846b1969028e040849718f502065d480e5180a1034222841f24be09f46a1403f80fa020401f8baf019a1c4c10b85ab041a2cb4039403f819a03945ca82170b5608340518b93034a138401f80730fda18bc53e81570d361a64224415781ca2e542f986c9110e1fdc183824c81471ae40668023062613ec5d38699098e028c09b80e5172a008c189846d08d62e440aac2df175904de0728b95173e010c22940a380460c4c27d8ba70d321ae40728b950f021dec2d585a90fda0d040a485a70e821d9c051846b173d03360728b9500460c4c26080cd0be610645cf804323222084413810510f2033c27d8ba70d322cdc1a0832f173a2e641e6927a819f03945ca84c10d7210645cf80431726145425084490d3636c42a68452819b13040118313175e143c2858b93173e09c40728b9500460c4c5d7927d174e042c8c88821105604143e781370046))) (q (q (ReplayFast.packedGroup 6 0x2c8c0db81d3113901ee01285f1008213a420a882710f220ac3e78821020a1ae4005843b003200e4065815b00f6009c1af92e707b648d404fc4511859026e0118313197a119464e406b80d600940208411103e4054269803f00fb008c1898cb724fa32a2035c06b0016026c968882b0f9e20843d2807d004a0104094800b00460c4c605927d1806134c0e08179013e110c602409f801610ec5fe85ab148206b414a8bf0813701ac41587cf00fa009402080230626026c605927d0e221c4c6018c0523d22fda04dc00b025217f414c803f01360d3436b86db0901026e3bd809a80d7002c968806a80f7306491a8c0c80d701f403580cf004a17c441083fd0016101c0758c0907d601ec14a8bf10472027a03dc00b0886009403e840716461c042f886b9104e21e441587cf0b5600e46028c03148248ac0bc807a81d7009403e840716461c0408287a50032002c01183130b5616b423285f717fe11f493c8bf10482009c14a8611214a0d7c577838125ce110c2a0831d188901ae035800a819f00fc065c0250be21ae4413887910561f3c6448039190e48ac61e869b1b62153459140818532427200cc019007e328203ecd43004900e601284e9008204a42068023062616a42509011166e145493a40198072006428e8c9f007200640128023062649f427d922b194e31045f2869b1b6215145914039801610ec64240198072006400587870432324c03e923505ea00ea03ec0250072006401183131926306c2328157206232945e187a51042391a01dc069052a43ba01cc53b0ef616ac3c285ad007600e4535854916ae1b6c991403b8b5616b429d8217041a2d94040854701962d5a00cc023062616ac2d48487090a00ec00c8073064a16840778791019e01f488e886710e6205407e8a7f14f61c9407582170b561e141bb830d0632468c53140fd8446085c2d587850b5215345bf81b511e22cfc1bb830d0632468c5a640ef970a1534540407d8b5616a43c8911d10ce21cc03e8a7f14f61c941c580eba4de296a03ec2230b5616a42a68b7f036a0e2c4788b3e8033002c04b80930a7616ac03e80eb00320c147ee40eb804a103401183130762131493e8c9e80fb00940058179042e0834260815117ca069c1658227004e17d403e8347180100ee29d800b0ef61e14077803b01d6008c18985a90dae218c2d3403b804a1034011831307621314961927d00762f9a077c4c100161dec3c286db01d71c741c8802700fb00946538c1b0be240c4815840e8073008c1898217041a1e142d4855f14120e942d38149034d0096012800b0072110c63d406b80d603aa01cc0390a761dec03e809b8f0a4c8a01cc0390a76002c10b820d087631cc04d80cb82a2147a04dcc7700460c4c3c3877b0b56020424c847d051a44ec63a40818b5616b41a9403998ee002c21d8c73089a01f41d88c810732008c18985ab010211f463a923508ca30ac63f823b0c7a17ac04d803900e61fb41c886c9004e220460a809f8c12172204dc07d076214ec640800b0ef61e14627871d0e0a286a01cc07d1902008c1898c730762020423e8c7508ca31fc2f58157177a48d4615809f0c7a08ec00585ab032e2f7c04980390f8631cc226807d19020e6428e8421084633b41c740818a76002c3bd85ab0f0a16b45ab85430a8229a48998a1a80fb002c0118313042e16ac10685ad24fa009463c807d177a055c63a8081019610ec63980ef0a7614740d3850f18ee11f45ab809b0a8e2d92077c02501dd032e012800b082e31ec040819717be4b0c1a38bfb02f2008c189927d18f2042c94987c9108e10ec63992ad066230ea040c02500fa2ef40ab8c75001616ac2d68081082e31ec07e843b019631cc63b847d066d03f63898081804a0204077c03f18f502060128c4f00460c4c2d5808100e6143c5ef81810197009403e8bbd02ae31d4011831324fa31e400585ab0b5a10ec639927118ed0206012807d177a002c01183130b521b6c36b84710b4e31fc0f98c6125a20b745fd407d81021b6c03e80810812008c189850f24fa009463c800b087631cc28e80cb06862f7c05b85ab041a084c0fa8c6103aa033e519854d1585032e040840900460c4c93e802518f216b4005843b18e614742d5807d18ee06342878bdf016e313c0c08b7514d61b4c30d847d070231d41788c7f246a363a03ec023062649f40128c790102143c5ef810b0072140c260807d0806085c1068179034e04d41a387c917f6211c11b87a300b210242608023062649f40128c79001610ec63992ad00c6109a040c023062649f40128c790016085c2d58785007e31ec0408bdf087631cc01d8073067a065c1618377100a009c41981ad1829026e01183130b521b5c5be403b8ef608340118313246200ea040c025007e31ec011831324fa31e400585ab02524b0c21d8c730a3a020438983b3189e06045384081804a00fc63d85ab00460c4c09480b7042e083410985a900e60204293827d18fd0206012803f18f604a410b85ab041a01cc0d382df068e2fea03ec0a1013e102a01fc44300150096220800b80460c4c0058025173e032c2368b90804b002c04d8ba9004a0df410b820d0356008c189877b0b561e14206803f175e1c74382807300fa13ec067403f807e010c0058025010209ec5cb809b1752008c189927d174e13148c888211056) (ReplayFast.packedGroup 6 0xf4011831308ca03940068bfd180a122c5ff84110a3a028423e88210f4a20b421285c1089d010e021803985a2001e0048025000e00e45d89225007e2f1a01cc009003200940058157087600e45f18be108fa010c6a180cd16a5010e004800b25a22f4201cc00b0072066402180e50019010e00580390332065c011831308e213ec01281d1098a350c1428c568073008c18985a9098207bc23885a7007e039400681d1004a10342d58fdf0dae0ec2006c009004a122c2628c04800f001c005843b00460c4c0ab800d007213ec0128043008a1e1c8869191104204140358c8704f2305c1208069004e00ec1af8c5b00a630f2035c00d004a010c8c88821020a1e94011831302ae00e427d800b00d6325403d8c19035a110c64b407b80460c4c27d8157192a002c0228787048201a4013803b06be316c61f80538232014a035c00d004a010c8c888210f4a008c189801924f201ac23883e480d70064012800d0086464423e8823107e055c01c800b0f0e086401d82f50016008c18981ef008a0064012871701c6457c24f4039804a17d4004801900162f8c21d803917c100360048025001600342f685f100d62f440408bec80d7002c0358299213a49da035c023062611c4604400d801610ec0ab8045001200640128787001a009c01d835f00d62ff45ff8bd10916103c23e8821020a20b462d8d1717ea2fcc08c80ad049501ae0058295209d0036005843b00d600340728bfc80d703945f8400d82ae002c9688019004a2ffc207902b24f1001e00480250016008c18982170f0a2ec427d8bc5001a2ecc1a2843b17760d4419c8bbf179e0ddc5dc85f1004e2ed41b0884d000e1474380927f178d003600c80250016008c18985f5001a2f342328bc108762efc01cd10b1d4211f4066400d804a103432a82c701de2eda004c0230626002491a846502ae003461992a517990036006800902ae008c1898465246a2fcc60482cd1765003601c803f004a00342698041001210444108847021608b40ab800b08760cec03581d517722f1c9568bbe80d700e41a68347007e0034085802509a631ac0bb8c4c807300240ab84470072026a004c039001610ec0358c9d1922002404e406b807e009400684d3001610ec0208411104220ac3d288470f9e01ac64b8c8323d206b49568c531832043c61f406b804a0104006810b09a6104441587cf10420414116800b087601ac8f4800918a20d0c1988c65014e30f2004c025001a134c02084111042211c41687a50032147423e8009062101ae012800d09a601042088821020a1e9401f85f9001610ec00c8219191249e460f8241004e184401d835f18b63114355833b00060744602400d8072002c21d8025008200642068023062601ac2f68f9310421e94416807b010a49f46438c9508fa49e431d8009089e307404f800d004e110c621836b00fa315c9618760810b01ec012804100d63e4c4108039193a32c404283e280f700e4223815700f6026e61a82bf179d01ee0ab923500460c4c93e8c2d057e2f12035c03900460c4c035809b00f649f42328cac80d700e4012800b00d632c49158c4b010a208440f809d888632da042c109003200e4005843b192211f43d28105105a49e40048c25010a0c52035c00b08760064011831324fa321c656847d00d620843d2882d0012027404f8c42801317142e1800880d7008c189875d0bf249f40358277004a01040948b530822300c260834d0901027e084800b0876321c00c87a5020a49e418a8c1d010b0d7c013407b80460c4c04d927d192900e603d80250be201042748415104e21e441587cf0d72002c221803880f701ec01285f1008213a420a8823107e208441687a5001610ec03582770032008c189809d01960f3c61e84650bee0f6c04282c924f2027c60782430c9618440f0869716461c0485286890145032e01285f1008213a420a882710f220ac3e78821020a1a6c6d8810910c20c5c59186cb23fa1534073409d905a1e94005843b0032008c18985ab0b520914186905f079e321c23285f707b6021493c809f183a192c0138611063a078203dc0250be201042748415104220b4005843b0b5616a403d809d019608ec31e80cf010a055c90c4085803216ac2d483db1a2e0b2423e8084819f00942f8804109d2105441388791042041403583fd0d3636c408492b316461b2c2e4878d04b61cba065c07b004a17c402084e9082a209c43c882b0f9e2084082802301961a6c6d8810910c20c5c365821f2291032e04e80250be201042748415104e21e4410882d0f4a002c21d8019013e48d41ed863b019e1b2c2e18443019611f4004c44f001210a2067c09d0e8e0f6432a82d300d609dc012840d01d648d423b904f03ad027601285f1008213a420a882710f220ac3e78821108e01ac005807902161a648088b37179606dc1888b23043e1d0c44e407b85be0b3403d809d026a1d0c06780fc826b00942f8804109d21054413887900161b2c968840681fb02dc32a8025081a1d1c1ec80eb01df48d423b40eb97e60ccc613409d847200942f8804109d21054413887910561f3c410810500d61a6c6d88109256621841b183170d96087c1f48259039e435c0c4809d103101ee166800b088601ea067c0250be20104274841510561f3c4108847104e01ac005807902161a648088bcb0622)) (q (ReplayFast.packedGroup 6 0x42bc105918a80db0b441678d7700da35c421e846b033a16bc6be406d8056192c2fb866705a20b3c00582e50bea2d4c410882b0ff21ef40368cc9050e03cc975800100ba016c6b98d490872183c39682eb033a060c6b58293007e4172036c2d1059e10ec6b980591fce352202cc611004e0a5482e8397215d00ae15d82cf0056002c02c867b0c66438c86a9009107a0844105806d08de3b340ae830f19f9057600b87df023204ec8b54059859e00ac15d846f1d9a27e415d82cf005611a476885f516a620843d2815d19fa0a1c079819f25d610c4308805900ba3b3c21c8ed503063afc149920120ba4b4c7f7415d85760b3c21d8ecf24f23a7401382950c2204e482e403ba6c6184c010c26b0965002e0b0815d02c206d401d823507ee1c640db92ed00160af416b8e3325160e6c5e4400b836a06dc976803b02c208d41fb87190356339473382c11c460b8494580ad056239745e482770526386402d8ce501c6274c72f80210d160cbc0558d9b1cb200cc21b800b1cb506de01d8161046a0fdc38c9063073632ca0d6c05b006e066603f87b30f7a1fe4415825f0b7621fa0b0c1b70c5e1e8407a8695036e18bc07a87a10c3618cc0d581b5002e0664041866308de0e0423884690372021405380a3035a27e415e8cdf1c6238d4079874902c2278a0d6ce231cca397471c8e611cd2138c8bb8ff523f1066689182070c9606640d6916e835706d401d829b039e0af416b81ab046a418c0ae83f70e322f2465990da839f00ec14d81b5035608d4831815d07ee1c646598bc925da399c945886c835700ec14d81b522c206ac89192ed0106082c08a916c8383397423e8e5a8107020c15e82d51a5906e672c82bd1c4906de01d839b22c106d601d839b0369067e15d82cf13f233f4079819e836b00ec0da81b722e24d7c94585d30b9a193c01f88710c6d06de01d81b505a60aec1678ed913f206dc11a815d20c60fdc2e5871920b906de15d82d3059e3b648b081ab224a33f43318471050e03cc4f18ed70b2226fa0dac2d105a60b3c0158d7f22da192c2fb80b3056606b492b839b20c645820d6c5f7002e186c3d08691037106ae0229161224644941199032820308d4080419f85a60aec1678ed913f233f474e803500b601fc3d987bd0f4a20ac5a98ecd08c210dc76892791d9d0666308801722da192c2fb801b01660acc0f083230e6e0f0a01dc48d0075065e6ba8d7308fa35da01dc03b033e065c0cc829d0c5a18cc311907907e242bc103925725da02b438b82b1002206aa0ccc197033e00ec047862d0c6641e4857871724ae4bb20cbc19f007606b40cc82d305a218b43199079215e495c6bf8717009e350c7a1403b891a07040d68e23057e34cc1608e67036a06640cb86330c6a03d40ef91b120f20fc41f990af040e082c3ba847108de11a43fe8e5f1cca15ec72c8e5d146a0e0c01d8ce501e600dc0c18e630872396c23e800b05fa27a201dc03b088610ec70c8e63036e396a0e0c2bb035a0b4c76c802b033211bc6a18ecc835b12340cf8633033e09dc16a82bd059e06b469682d71c66065c8d8907907e20fcc857820704161dd43bc879f08e211a40ef8e2b0ffa38c42bd8e29146a0e0c0e08cdf030605f40798e2f1b2a10e48a28a0109ea389c716847d0397159450641c1887600ec2218e271c2a38bc0dbc545054906b6246819f036e18c40cf81b7035a192c159916d016603d400b861d0bee1a4c0dcc05303c106de0d6864b215e0c2a0d6c1ad036b12340cf41ad891a1bfc05682b12516174c83c83f10e2e1f7c1038011053a06ae010831904e9067e66b9160832f065c16782bd05ae0b547108e5522e234c20ced0cd235106660cb828504fe0a2c70c803b19c9065e72282bb05a60b4475f8f1522e235aa0c6c0c7031a03120cad3431f7506360f89026831710f427e853283131d5404d400d84c200320c3c67508b105ee12b857a827b05f41458430825b082c884412b827a053408940d184a628f202fc72b044615344ca886710ba40ec20081b50ade21a4822881510d6202c1f3879516de4aec1db83b50d3e0284096812b01a24704806884f00be201c8c38c5a82e7427c325847682c712a4257415b80e201b40114041808210544108105004e0d7c1b58c5b1dfd055e0ab815b1c16138c6f6415b899613346fa41579612384a0aac73307ae1da20a8c611004e1a4c0ff81e10df600920a4c54d0f2a37cc80291f4826f0e340b941358bee07ec771409da5a6027404282a2823f047c09a818302fe366209acce30302334a08fcb2519e1001e003836680df001c0374119800e0dfa08ac0070339043e00381da8217001c88b40e1800e0382084c007241903f600392a881df001c8cd40eb800e1c32072c0070329037e0038676819f001c8b240cd800e401a065c007204102a600380a8814f001c35640a3800e1a9204fc0071fa1027600390868137001c96b4085800e1aba040c00716b901f6003811480f7001c08f406b800e44e2029c007224d010e0038dca807f001c400403d800e404a01cc00703f9009600387888047001c10d401983661c9c8a5400d84921c72005c47d00ba211424f400987720c6494b40078016009400c8007087600e400480e517fa056c5ff9235059a2fca004c0390086002406f8c08801300fc01c800b0012001c21d80250032) (ReplayFast.packedGroup 6 0x1ddc083801d1cb245cc7318a3d0bda01ac86087df013207340bc813b001d01ae2218e63087602b4022867b0496005c1748027008605bc07c8093229e0d5c91981c080d300c401580471cce0b0471180ad008a002c00b806900d601c606b80f9010e4c3417b802d03861dfc03e406b805601a401880471cce0b0471180ad0fbe11042218e591cc617b4035829b20f101ae01887df039a0114015800b20f245e4117821102260464035810702f2003e6cd84df001d01a6018802b008e399c1608e23015a397c34580450016005c03482e905d600b421d8443004e010c8b98e5b1cc6458c0b780f9229e01ec9198e6103824ac202cc0ad0ca241ec15c845c808f00ac72f803100160b9400b85f70876396c2348e5d038200dc70c80290cf601048df90e302a242ca020c83d052a01a400b80430422082c0ae4037a4f220d441787b110820d941828307093d00a62fb8031008a002c00b8611026a01a4013829501fa00dc06b91bf21d2000c33380bd039e00a201bc069013246c488d83950b9609ca018c03120ce002a018c02b00620b5497680371a6a10f469f8d3b08d616bc6a04037805600c416a8d3b25da17dc041864b0016005c0208cc101e600dc023867b0d26186c0f086970146029c0428d451a7a34bc2f884d1022222c44108827020a21e48c183cd0d95011e01b802b00620b5400582e5008e34ac02d82810331011e01592ed0bee020c325866700160bac3088135033a0a4c857404180564bb42fb803105aa020c325800b002e10ec2218d3722e6010433d86930c66186c090815103c242341748069056e021437d8013022a3abc04c4041805600c416a8d3f1a764bb42fb80830c96002c33380590082208440f8d1f008e028469582e5002e0d9487087fb0a3614744198d3d24f2046c69c826300e20802050c02b25da17dc041864b0cce00c416a8277223641942d790930b3e3502020c02b00620b5469592ed0bee020c325866700160b943d287f924f20d9469c82770081018e2ff82a1033e199a018c02b1a66397c07880311c324bb400582e500c6339402d8281035a42a472c87b3086e11843d28e5b03824942031c02b25da020c325800b0062048472f8e1922ae34cc1728017087611042218e5b1cb2398c031860901420d9487087fb106620a4071814b060614fc8ba41218bee005c33d8ffb0d26065c7f440a1860e09dc0158d3301e24bb42fb800b0062455c041864b0cce283c0e08041a0f611940aa40318056010467281210056397c699803101da4bb4041864b0bee005c30881e10016396c8b9805d014201fc3d987bd0f4a20b441580e30b8216ec96e8e5908c239740e091e681c7396c21584290a3601c40e040a18056396c02e83ff1a6600c407692ed0106192c2fb80170c22078400582eb04ee0c1c1458e4506de038c04280a7019a38e47308071047a044472e81c10142127c42087a6824300ac72f92ed0106002c17582e90872398c09087fd0b5e1194732412180564bb4041864b0bee005c30881e100160bac86181ab021f10e43498633014e2d6a071c5f70e321a4c8524041852a10ec013802b25da020c32585f7002e18440f0800b05d6110c0158d331cbe03c400591731cb6020c9768e6322c601c40e089db060e0102038c0b51fc241ec232806d839240e417f4041941e282c28e80071cc100ae0058017059e0aec16982d1005635fc76c807101ae010475582f704f20194036820080fb04841e1406d81ae02b496c806d1e8611044e98cba80db3aac07182e50bea051c7208d0e8083002c03882d3059e0aec0158ed905a235fc0208f430882410a020c041232e343c7ac85f505d6035c03687fd092a10e47b284670b5e3d9a036c0e300da4bfc7a5406d815a10e47b2807501c6005c05f8431005a060c0bf8f151bc60a4c08d8b5a808317d417580d7015a011403480f9049601f403d8de31ebe01b4269828500823c52038c2d3059e0aec0158ed905a235fc005810f1eb201c4755827905ca17d40a38d0f00b603cc9754147887644447a5410f802e02b417482eb0086465c6a180719e8611b47b38f59087a16bc7b24043808a0a5403487df00860262036c4d32219010e115810e806b02b402181e900e201f2015c00b002e00ac325806d0cf600d485985f70d26051c7fd81978422014c30d81e0828f1a4c2fb80ad216619ec32580170c2205440ff81e1007a014c37d89d3037e0314008863304e50476115814681fb0ba405690b30c96005c0228069005a070c1e18327023a0784085826701f2031407e8098806b002c0368035030b3fec1059122806b002c036802b059e0b44349867b0bee192c00b861103c2028c6c085f3014e35e40428d61030a350c6b8846b08c235f46ba84cd088247e4664884f006a478a0c2c2d1059e1a4c2fb864b002e18440f080a71af202146b08111014636046bb8689060a0a1c664802702a210ec1af907b032e061495941b7802e06da0e7c0f50e2612ca0dbd18b05ee199407a82010d9a12ca0dac1610f3a0ea407a917a8357199c39681e10f3a29da036c02b0c96002c00b806d216617dc33384710e6606ac0aa86350c4603d40f0819f0f3a1da20d5c64b0bee199c399800b002e0ba41758611000606740cf829306420d520aac1610f3a45ec6458154833f1d64051419da0ba00fc857416187e2)))) (q (q (q (ReplayFast.packedGroup 6 0x32ca018c02b002e014c0058031102601041cf803b01ea1e848bd404187e20fcc10591208077415c009832d073e03d45e482f722f60adc108804a80630584196839f01ea0bdc179917b0422012c8b7402b802e413c005401d95d62b6454c80c9160d005e00b801d20f100866ea8d0d02fe3cc200ec2970015005e319863500160a5c246805301ea0fc410582f703be42bc015820907e61ddc1bc87750f16081c10e92d11a22093c01880171026007402c83c50caa026417d830901e62cc45549351162d005e688800b25a20a5c319848d215e0fc410e820707e61e2c3ba80530c6a03d410582f704121ddc1bc81df049e00c40158047004201a400b8099008200ea00bc63501ea0bdc31192d10bfa32ec00b8083010201dc21b8172806300ac05b80c50e2e0f140188a0500da026407982fb06122cc45548b1714aa06cc2c8854d165500c605b802b0caa11c422b807f006201d204cc07b05fa26b41c189e481070abc00b4081841e0c7c158407f805601ec17e80310cae27d203ec1b302c901ee4e78a03145203244f8407585f62cc45548301165101c64e78a0301ce28a2015c02b00e20bec59883d1155101c64e783d1145101b668782c119f901ae6db817d1d8101a668782d919910196026901c80c73a7415f8d4880b333f415f8cc880a7002c2fe828f21320e2c09c8cd72149012e3ba83c2808f180492b40438c2a1d5a020c2d901da343a01dc0f31aed008601082d705aa35ba00ec01d057a0b546a64037830605f470740359e3e3cd46ea84e5045900ce08481e080630c2417e89c113ea328c4f7402b86120bf44e083d113e900866b582d91e2900766b582bf1d7d005e00b825108fd003e70183808017002c00e8185003a002c0988031003a002c33d883d001e005c308869307020214051802106b6012c8a281e903ca056c0a0802c804319ec87189d300a642ca00ec00b00620074010846300560b940198e191cba397c01b84371cb500ce23782e505ae387c7438ff9006e10dc73f4021803a0084007802b00160b9401982d719ca396470c805b05024bd405540339cea33d470f8281035a03cc7464021803a003c015800b05ca00846728e591c32397c014c0f3050206b2010c03108e2002c00e80290caa00ac15e8021036e084410582ed006607dc01a85f7036a495a01acb8322f60f443ce8afa806706dc0149309002e054c8a2402981ae06da00ec00b003a003c821401d803a00c4015803b05ae3a34014846d1d3210f40214029801e0074015803b05ae33d40058031057a38cc17480290e2e00d46d480331d1a03cc73a804700820c1c0008e95087239fc02e92eb00fe16ec3d987bd0f4a20ac214841108fa139474384671d31011e746849322e6119c21c8e99008716bc74a40418e2e00d46d480f3002e283c0208e7f08fa3a1c83d8467037e3ff41178022808301d421c90c3037a3a5408e817f137100ee014801d001e00c4015800b002e339472f8e6701e60b043458e2305d21c5c01a8d9b0076106c20c846308da28642498e6509ce136c50784cf1cd2398c0e0825d1cc100ee015800f19ca002c018801d1cce0b0471182e9006a366c0568e5f01e639642f6813d1c8a0a4c1b7822f1fd602043cf8bc9056d00a600e800f006200ac00580110096013c0618029057a0b5c7468e3319ea36a473a80f30c2200ec18380011d2a10e473f805d25d617c402091730bd23a6c02c86a9213d010674684931d0e11f44ed89c705260f448578a12800305fc40f9059000100ee4e783d1079628a450190af021a4212014cce51cbe39646cd8e6701e617b443f813d10423914082861105260434139903f1c720d7c9738e68803b00c4005801d107a00a41748041018a00d401d40418062012c014803b8c96002c1748031003a005c2fb8611026a495c031819d05260d72014c0310016007441e846f001e00ac4fc82f5037211a4108820b00520314089847103ee050c08d857700820af47148cdf1c6200ec716404199ca39747328e61007703cc2658565142d00a60058031219e00ac23781b9001e012c01482bd19be03cc0258d95018611c471881d9139e12644e3402988d2388c6cd802908e23992014ce5d09ca0c6c410882d1a2e45dc0e08e61218614bc2d78e62803b005c03280f50c8a00ea007c0310056002c1728017008a003c15e82d7005219ec41e824b003a010480490c11ff61c5c108820b00863a3470f843b0c6639fc04c803702763a1c23381f68087196c09040418cf620f4022824b002e010406b90e301f2024c03d843b22e601640218e8d0d2a39fc74384430eee11f474a8a3d06ad010e33d883d008a092c00b810b02de009a020c67b107a005c0208e3305d2010a020c67b008100a601880450016005c014930900e200c400580292612455c00782d7057a00ac1728021008e3a3470f806904ee10ec31686231cfe438401b851b1d0e194483d845d08ce01b484f403788fa00da034c03100164c243ef907922f208bc108839d0231011e005803100524c2402287df08e206dc10581bb0225008600b8e3305e6019407a86450d060082014c00b029e00a2010c02126c500a6018800b002e00a405682e905d6010a014c00f05ae0af401580291c65003e01880450056002c00b8e5f008e399c1608e23015a01a433d86950c66092c220843b0886) (ReplayFast.packedGroup 6 0xbe41b980e6826f080c129817081cf249c49c80e71209044e67b887081ab00a40898093046a416c0cb90d101aa034c0a6812c8227053c060842d0052416c6898cb317924a2c82793010eee065c08980450876110c391819d2389044e216802920b6344c659904f17924a2c09f93010eea002c4e98141051605140768183066a0f1c00e40eda09e01d409f806d0302110c39140c38a0a11ca014c02921f502465988165155100a600580290682024204acee10f2a2a22048c0290016053c19a834b046a4c043bb809513a64dd414e809f04420dda01bc10b05b200da014d0fb005202441d39375017e02f411f4029873600a201ac515000a189a014d101012a00a414e937526021ddc11a89d3017e02f409b809e80534dd4980878b1a2608d413480b7233a002c1a685fd051e013419983d307be04cc014853b13a6040c01a80d504061954234847108de172c0768077094206d429d824700160f240db81b9033e222c6f98383112a223c06188590ffe466417182e7154e15445524035805214ec00585fd07a6470c147833302660f7c026937526021dd43c58d13046a09a405b919d01ea274c51681030406041c0938623087a044c0f0865308ce115401a81b5837e06f400583c904464a840da936f112a21bc4ca9023170e00e20dfc00b079206b44ee82fd02ca2cca0dec00b07924a840da8383038106d657a8165168100d60db81b9033e0e0c454803505821a2c01c8ec6833f2a7c17e8ab28053002c2fe83d323860a3c199813307be01341a6937526021e2c689823504d202dc8ce89d3145a040c06a8203024e188c0cf846908e211bc28c8077005206ec17e83748053002c1e481b5005206f40df81ad05fa052c5798a56837f002c1e492a1037e070677082fd14a506fe5798383167506f60db81b1037100a66858ea7085e00a478d41b995560bf40d641b187062ad4557867d1561067e8ce823504d2344c9ba804d001617f41e983df066628b44e992cb0206080c0938623238602dc0d8819f03760bf40dc8143149a22a20dcc1bb05fa002c1e481b91636295c59984990302078a0ddd01f095a0a320dcc00b07be0f4c2a685470a8206ac31382fd095a29420cfcd13033d06c611a82691a264dd4026800b0bfa0f4c1ef8333145a274c0818203024e470c0d881b7028600dc0c08183058233520dbc1ab05fa28ba0d8c62326ea344c11a8269033f067c0d882350206080c06a81b9207a1114231846d00ee06da0dcc4ad096a169c0dbc1b7146a00e43458036836f3ba41608fc8836b291c51a8fb8813f184404f414d829a0812053c0a3014e1452075c123015a231c0754021823e0b4c01b8020835f048c9af80ea80db050409f817d00e900e656585910b062b12012c025007201b2011d16d0062034c01141ad95922d545c580c9165d06ae51b8a6514aa032454541798c9e05e20cfcec505823cc20cec0bd1479046e08d82bb05a2354a09fc13f1d920aec72a413f85a604fa0ccc717015a0f5415840e183ce038208cc04503ce04620a9d1632389007600e815305fa195c56e415f828a2c145838aeb15b22b8454c8af10f1a0f9c0d9872702be1bac10f8290832f007c17e82f91261054e00583c9003a0bf40a9418580160f240c282fb151e272c51d4185a45a26aa08ec11d05760b446a84179877a0aca0b9c17314060bec58b417386120bf44f3415ba1f2056a0b7d32f06120bf44fa416195ba45fc56b415da6360c2417e89ac82b727f417d8b0e82ab002c1e4815500f60bec5988aa901ce2c5a0aac00b07920c2417e89c113ea039c4f34153959e2b740738a8e82a32aa45948b2f262e295203fc30905fa01fc11189c082972a9459092a1163d051e00881e702b505169928a42828741cc16080208283281c1699328810729041828082827b330415f8cde827719ec172801f0cb21e6c32f875501420092095c12b060a0c1c4dc4139860a0c1c736413585ca007c01282f701421854139412b93560c2452141219c9a392423e8e4a823b464c712411b9a6e0afc713411781e203cc66082bb1985005e1d08016822b191c036c73703c10026004806c822712c425b85628223029c28b410d9d960b0479c4037806e336c0c08d1c8217349c65f8181199900ee515914d007504161418cca81fb03e416c802081f3349c66340ed945a049a071c1f32329030e06180e309ca139c79040e39e3a13a479b40c3822e37342718dd2808f386c02340ab8156030c839817f057e331a061cec5057e35b2055cd23057e36ca050c6fd0df6078204cc28d0612020e51083c0810333cc15d8d0280ef095c0e2857a80eb12ac1c9406d856e176c1944069835e4bea031ca831a3e0b646d4405b96f62af453a931716ed01668b782f280a745d40ee40518fde34fc15f8e2e80973b1415d8e508083393415d8ec2807728ac92289d080630eec059926c80570b9400f875b0cba199405381e0802f082c10a812b0345002e00b800b005600c482b80130076204c15a82b10c9e010466b9123065a4b82020d16120c22f2201dc00b002e00c482b805100264b44015805500a645b401d8cd7068e012c02c80630502016c0348d811ae234946bb85f1008101a6005801700aa0afc0768edb163a3b32025c2bd05aa351c6ae8cc31aaa354469085f100b601062748144807745842469063073e)) (q (ReplayFast.packedGroup 6 0xbec4d5402d81ea0024827801d001600b41f6811900ae20f49298069025601e40a0872302fe01d203ccbc9115e002a034c00b01ea00b41f7869480af002c01683ef01ea002400e869522c100b607a8009209e0074005802d107a494c01f8021026204aa01fc865023100b6004801d004721c48b040098c6a002200fc03f02460bca00cd2d1069606a2004c39b01ea007c319801d018e008c0048019052a0bdc10580db08760fe40478443012e1ddc51e80991fc9006600c8023001203dc00f829d05d21f5c319801d00160f4c83d802d086e10f47ff8fe503522c548ba804f869e1c140d0402da5e203da00cc023001203dc00583d320f600640458fe4803318b4011800901ee002c319801d0fae007c14e82650c22333c06380990306298438285470342189c1a786d303c20ab400c8437083a05d40c5401980c60074063806900ae00b408381768013006404b801922061e74119800b003a03d400f883d24a6400401180c7053a06a4096909b0346184413282c505ea059c027862d107a494c1e98008803303d400f801d0016006414a8441232a038c17983d5225d017e00e800b0792017c18480948033007c011829d04ca1844005801d01ea20f492990010c660f7c1e983e1018a0054027862d0032454c004814100da27cc07989b1093226e2004c83d05d24b1c83d80090bb611cc8f783588033008c14e800b003a03d400f883d24a618cc0108a610032433c0a0872313e603cc8e38065893226c200cc01f2002008c00583d30c5a007407a883d07be031400a83e104ca184492980b702460ba496380090bb60d6435c86e1053e007c5308633003a002c1e4879500ca02640b18369146a01e41848229146e2a2c00c8a6480cb41ec14f801f0c660074249819500f2126c1848a6c8047002c00e801f25a20a3c03280f505ee082c1fc879d01b60bcc14f834b025a037410a930f22ae18cc1ef833307a6083c83d812700fa008c045c43d08ed01f600e800b079201e418481bb146e2a2c53280b900f901e64de89a9136226bc4dc8499103501961ef8064803f18d400f829b052a4b4431980790fae025c03dc01d03be002c0ae838302b61a1c1ef809900e501e600e8633003e0a6c14a92d1001601140cc813f012e002c00e80450332077c968815d08860e0c391815b0d0e026200fc01d0c66007c17783a92426057403c807b199e1f5c0c1807280f701e4319801d003e484c0ae83a905de002c1a580230a7601ca03cc633003a007c909815d0c560ea41778621001601e414e807b004206bc036407ba4a60cd400d92d304e901e600e879f018e002c1a690d3144e01cc057853b0e3a2ba43c186530491007e1cd801f001601ec1198079053a03dc043808b0322037c0ac83bb013d022e84d8f2d013d021e119903520e2027a03cc63300f6002c1a58079035101ee00f801d0c66002c0ae807b199e1f5c0c1807680f718cc00e815d003e002c1a5802300f314ec03bc3df00e7007400583d307c2055416c8076803f0e6c05b801d0c66077c00f853b00e6440c3ce8077803a05bc00583c907be0f4c0aa81730cae01ec17d809103662aa2039c01d0c66077c00f800b02ba01cc147807700da494c0f6843d015e030c500407780160f4c8e14073803e14ec00e863300160a741a6804d07be0ccc1e983e103320554099816f0582195c0ad878d00f60e0c97b8225021a33ec44a874501e6447a00fc01d0c66002c039815d046606a481a90710696007a039c01d001601cc147802124a602b40a0813f03061c8a039c01d00160a74039804d033101ce00e863300160a741a58333028604cc1c1815a80bf26dc95089a88093028c0884037a02e473a014c9fb1386017c4fb4023806e03f200fc09f053900760058029003a007c01180350bee08d4216879f0e1e0424333875501364c0c01f403599661d6c01a4023803a419c00e802325a203dc024801f001605e411a842d0f3e026c01f864d2605012600f801d00522f240248231012603ec06b80728093007c0148bc901ea007401192d10876110c07b8fe50092035c17b861102a64232024c01d1dca0402011c01d01fd007e0a7862f003a4d1c089801d005203fc22185f70092008c028810101a6416c045861b0876110434886930016196c03b82f9003e0dd41c08341014d01de52080d111c6153449a4023803a27140058235004501ce118801d001603ec77280f7067e0d2c0964035806a32ca00ec01d073a035200ec14f003900d60c4905c803b00a401a823501aa0e7c07a80d900160f8465983d323860f7c1c58343209e02dc1e489f300ee007418382f9162e06b40d58b31155206cc3ca85910a9a439a00ec01d00e614ec8e28419263101de05b800b079201dc18382f902a101de00583c9028a057c17e868b0d1a2b5c5478add043e328a039c373003900d631780c10069009608a802506da0f1a01ac11316e211a406a838b00160d04195834307a61a4434985f70caa00a405b80bf017a11c423781870c36040c03c843b010e110c28c803500e60dcc06882f9003d00d628c800b079200d417c801f03c201dc0038005029500d607381e1000e00d40028afd02922b7a081c61b046a00a400583c9145a274c08181370a76053400f82f901cd05360f08203000e049a09bc235020600a400583c90a32111481e8137003e) (ReplayFast.packedGroup 6 0x574004834b0bee031c1e480b708e20d34026846907be0f4c1f0807303ce05ec0b7853b0a961e349b3807f00b5001e00480470007179400392d10036000c319844300a218bc02b806320120042003c5e5003618cc007800721aa402406e8074800f003c1c58633001e006c001800900160cfc0ee81170c5e00744f08021003e10f408e8439023614ec348908106820f7c1e983431f9a41542f8804f000e104c41087a50046158c260919f0b2e15fc0144023887a007428d8551206236b4030401f8c3618bc005833f0036000c00486910d2617dc00e80c700a2015c00890cf21aa402403e80dd0086042429b810f03c1004600e80210a9a2782007c6330036000c0048693003a031c1fc820904164354010862f0c36278400881dd022e46ec00780248023002434983f9041618cc00d90d50042008c21c843d0a76007431789e10c3608bc104821d00061a4432a800b07920d2c82b83d307c20d34199801121de04cc0138007019a158c260919f0b2e15fc01482fb060a007c0b04029803a002c1e48025249a1bac3748028804b0e141c189d68047006c004869307f2082c86a801d0c5e2784001802303ba045c8dd805114420e141c18a1f13ad008e00d80090d260fe410590d5003a18bc4f08003001601541a5844501560ccc3ec8385070604cc56682fb13ad007e83a80f101e633446628105197d006e004800b003e006c01883ed019602c41e9926c803f006c004864b0d221a4c2fb801d018e09a4104820b1ff618440f08085003e02841bb401f8036002c004864b0c660f4c036401b8012002c1e991148033047c168810b01f1004e08e8b45221a04f2002c33f0031000e0048691003a002c0018005107a11bc92984690c66006c2f284390c6611c4349801f0d2217dc063802d0046435480482690422085406e817b115a010c09d8025007a0424009873e803f1834308801e805b192c09181e114ee01242b1401f803e033a002c5e50016007400480030c6611a405b8691004218bc21c89e1091e0014094925303da198c1e98a010aa200b418282f9070a2c2c4f6402d803a002c1e49331005a0bec5688a8f0936078a002c00300160074004863300ce10f421c861b0c5e008482784710d221a4c01183f906fa013c00380a3000a158c0308a77168a055c7488755025e0a1c1ef81851539008e23880c704120e04009c005019a158a002c0070146145a001c0090d220074063800b08d218cc002883d092611bc0018445007e196c01140038c361a4434985f70006082c134801320123fbc08783710065000e30d86910bee000c0878ffa803f048c804401b80d209a4820801f028e22b2002c00b003a002423486910d26186c002823307f2011400d9253031e02a2022c43b008a02240c9848f01c1006e11981a5236608540b487fd08662962002c61b00121a4400e800b000a11bc00d4067808a40a401f4005801211bc31980090d221a4c00e804f000e028c053800500c31ad418282f913d5013e30d8027801200740638380803711c4063925303da0d3c5008511000e0e02009c0310c96048c03781e1026a29dc829400da0e60aec08f4009803a002c004800d0026044c8b092131792009c07b80790036110c21c843d0aba2c5466791730bf603cc70b828b05021f5c23b847901ca066c91983430ae60ba46d6401b801a0e7400d802700263f940898009003a00349098f290016013c3eb401b8016044c004800d003a484c5e48013004e03dc03c80f522c2031c1ce823307f206a40d391a1011a059c0b5801a804f044c004800d003a484c5e480f504664584005883d24a6008c221839d00c2068c03382f6804720f4929823300460e5403e81a5008a009c99682f280fb08541b782f680f302cc98540638876458c0134061888604b2011c18d008a06a2009c00d00120074005833f0bfa4b4482b834b025a004c2f2916124260f4c852910e801b01841cf800c803722b4131400d80160024011806100f2044c00d801d0fae00342218ccf051610e458a917301e6385a006c0610f3e0fe410580090226002c011807900361f5c00e812b018e3f940c181810a92333c03185fb0c0a18a430f800d0cfe0bda03cc79f067e415c1fc83d30176004c1059099221d018603e837d0036018400e800900f2044c21e8f29025614ec07b80f5001611dc23c80b50afe03bc371924c80fb006c030801d001201e42218ccf02262c540798023087245cc79487d70272385a03cc0610036002400e8fe5022604ac2a68f2880db0adc7f486110d61018607a80230012002c2fe905707a6004c0988bc9214a4db202bc01d0105008e004801d22c218bc011402d803a27544df80c913b1008600e8057060a0be44d6401b805a0e7c030802d0012413c00e800b0f3e0fe410580690256006c929803f004201b407583d325b1006e004801d001600b4030879f07f201a4095820b003602b498480ed04da0cd4969402180120074005802d00c21e7c1fc80690256413c929803f004101a6105879f018e189430c867b21aa3fec04e81eb002222b2030c02d00120074030402d8012007400580f5004600b41f6806905e6051c03ac38b115900b6005801d01ea008c41e9253001200b4221904f00d20bd4036820b04d204aa034c0090046002c0988bc9115d008e00e800901ea008a02bc01d1476))) (q (q (ReplayFast.packedGroup 4 0xc00e801900a2026438285470a6a14dc82a8627086e13e423a4001801217dc00180f500420bd410583f90f3a199c3248211003a031c238817b0016007407a82f501b6494c001800904160fe43ce85f708de11c405b86670bb6433c32a83c907be0f4c0628015005e0ca41ac800114c245d401d8309044a2e2c5a780392159000600480031e3213042fb86670c9218e400e80010a7610e4279805f001a010400f82bb221a3b0200fcce31ca6393c0908e4b01e6072a006c01f02fa003415d912b00d500366cf8da11b2e368c6ce800d1b29007e00f82bb225633fa00fcceb19be33846748cef19ce003620080a5047647ca000c001001a28d472982bb1d8d0006011801f146a020401280011b4d009615d912b1dbd00067458e7301e6000200fc11f0576007a011c00300be4b8c08f817d05763402010c003001217dc00583e124ad00461cd800b003a00242fb8003001e18d40ef815d000e0a7400891bb0706056c1ef807301321c140e390548023006c005801d001217dc001800f07be01cc008809908de0cd401b8444801f003c92b4011800600740ae811f057641cc008801f8302060c66a400f87ae4452003c003003a002c19f828f0696001c311863501ea0bcc0ae807b001e02ac00dc53b0023000c03b800a801f002c00e800303be) (ReplayFast.packedGroup 3 0x5c17a400580020e9c002829d0036021a002c0010016006c0024001800600242fb800b0c6a03d4008800105260bcc02c83d724ad000600890010c6a03d4311800704ee000c00e800b053a095401090cf05ea082c1fc878b0eee1e7400091bb07be0f4c006834f20aa014c09480090bee000c33386490caa007400583c90e0a014421e81dd08ea045c2bf850500e201940048655003a222c0d889ff13ee087c074400d800600242fb86670c9203d417a8215002600640068a60802746ec00485f70006199c3248439087a077408d811d08ea43fc00985031e31004e08e835920aa04942f880131a3201748f0400da376)) (q (ReplayFast.packedGroup 2 0xd48b0879f07f2082c17a83e1230900060018009003a002c00080050c6a0a549879157088217dc06380f505e601643119257022a0aa41ee8763005646540b640058002025c31a8003003a0574000829b001600242fb800f052a4b440ef807b088615340254001800600242fb8001000a440c3bc879d24ae) (ReplayFast.packedGroup 0 0x2c0048003000200d41cf802100020074001800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29547 : (runProg 6 (evenMask 217) (s29547,get4 s29547 0) p29547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h48 h86 h88 h90 h96 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4841,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6208 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),(R Z7152 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3842,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z976 24),Z5046,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1983,Z6568,Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z7264,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4116,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1189 24),Z5301,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2173,Z6788,Z2173,Z2173⟩,⟨Z3071,Z7588,Z3071,Z3071⟩⟩,⟨⟨Z581,Z4640,Z581,Z581⟩,⟨Z1403,Z5856,Z1403,Z1403⟩,⟨(R u48 Z2349 48),Z6991,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3255 127),(R Z7749 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4892,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,Z6280,Z1782,Z1782⟩,⟨(R u116 Z2682 116),Z7190,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1025 22),Z5090,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2083,(R Z6636 u104 104),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z7305,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4194,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),Z5492,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2193,Z6886,Z2193,Z2193⟩,⟨(R u63 Z3125 63),Z7651,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z611,Z4724,Z611,Z611⟩,⟨(R u90 Z1434 90),Z5996,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u102 Z2392 102),Z7045,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7790,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4931,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6424 u104 104),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2717 49),Z7225,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3990,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z5178,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2136,Z6714,Z2136,Z2136⟩,⟨Z2976,Z7424,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z491 90),Z4322,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1326 90),Z5646,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u48 Z2248 48),Z6913,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3177,Z7693,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4753,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1495 u95 95),Z6072,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2514 49),Z7097,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,Z7833,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,Z4995,Z941,Z941⟩,⟨(R u102 Z1956 102),Z6496,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2791 102),Z7242,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z349,Z4052,Z349,Z349⟩,⟨(R u22 Z1096 22),Z5244,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2152,Z6751,Z2152,Z2152⟩,⟨Z3012,Z7451,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z519 15),Z4444,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,Z5823,Z1343,Z1343⟩,⟨(R u100 Z2288 100),Z6960,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3222,Z7722,Z3222,Z3222⟩⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨(R u96 (R u90 Z1539 90) 96),Z6136,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u113 Z2537 113),Z7124,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4876,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6228,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z7159,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3854,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z984,Z5054,Z984,Z984⟩,⟨(R Z2001 u47 47),Z6584,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z7273 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5312,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2178,Z6812,Z2178,Z2178⟩,⟨Z3094,Z7604,Z3094,Z3094⟩⟩,⟨⟨Z588,Z4656,Z588,Z588⟩,⟨(R (R Z1416 u26 26) u32 32),Z5868,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2355,(R Z7020 u104 104),Z2355,Z2355⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7758,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4902,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1788 u36 36),Z6308,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7194,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5099,Z1063,Z1063⟩,⟨Z2110,Z6656,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z7342,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4208,Z459,Z459⟩,⟨Z1287,Z5500,Z1287,Z1287⟩,⟨(R Z2210 u47 47),Z6899,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3136 63),(R Z7671 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z615,Z4733,Z615,Z615⟩,⟨(R u96 Z1438 96),Z6012,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7051,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z7803,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z876 22),Z4953,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1885,Z6444,Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z7229,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4003,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1084 22),Z5190,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2140,Z6720,Z2140,Z2140⟩,⟨(R Z2989 u26 26),Z7432,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4344,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1330 90),Z5688,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u48 Z2255 48),Z6921,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3196,Z7699,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4761,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7103,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z7844,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z951,Z5029,Z951,Z951⟩,⟨(R u102 Z1960 102),Z6512,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,Z7247,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z359 24),Z4064,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨Z2156,Z6755,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z7479,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4464,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,Z5831,Z1366,Z1366⟩,⟨Z2312,Z6969,Z2312,Z2312⟩,⟨Z3226,Z7729,Z3226,Z3226⟩⟩,⟨⟨Z708,Z4805,Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6152,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z7129,Z2541,Z2541⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4881,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6248,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7166,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1004,Z5060,Z1004,Z1004⟩,⟨(R Z2025 u104 104),Z6600,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 Z2886 116),Z7279,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1248,Z5441,Z1248,Z1248⟩,⟨Z2183,(R Z6841 u104 104),Z2183,Z2183⟩,⟨(R u116 Z3111 116),Z7629,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z595,Z4676,Z595,Z595⟩,⟨(R u90 Z1424 90),Z5956,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2364 48),Z7030,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7765,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4914,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1800 100),Z6336,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 Z2691 116),Z7198,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z5120,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2119,Z6672,Z2119,Z2119⟩,⟨(R u113 Z2955 113),Z7357,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,Z4242,Z481,Z481⟩,⟨(R u90 Z1318 90),Z5507,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2236,Z6905,Z2236,Z2236⟩,⟨(R u127 Z3153 127),Z7680,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4743,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1454,Z6032,Z1454,Z1454⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7067,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3328,Z7814,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z905 90),Z4960,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1896 u38 38),Z6460,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z7233,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5214,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2144,Z6730,Z2144,Z2144⟩,⟨Z2997,Z7436,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z501 90),Z4358,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1334 90),Z5700,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u100 Z2270 100),Z6936,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3201,Z7707,Z3201,Z3201⟩⟩,⟨⟨Z679,Z4766,Z679,Z679⟩,⟨(R u22 Z1520 22),Z6104,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2529 113),Z7113,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z966,Z5036,Z966,Z966⟩,⟨(R u102 Z1970 102),Z6532,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2823 63),Z7252,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u24 Z369 24),Z4094,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5289,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2163,Z6759,Z2163,Z2163⟩,⟨(R u127 Z3045 127),Z7485,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1376,Z5840,Z1376,Z1376⟩,⟨(R Z2319 u47 47),Z6982,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3240 63),Z7737,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z716,Z4810,Z716,Z716⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6172,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2549 49),Z7133,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4886,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6264,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u116 Z2678 116),Z7177,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨(R u116 Z1012 116),Z5070,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u48 Z2038 48),Z6616,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2920 49),Z7288,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),Z5452,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2188,(R Z6864 u104 104),Z2188,Z2188⟩,⟨(R u116 Z3115 116),Z7646,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z606,Z4692,Z606,Z606⟩,⟨Z1430,Z5980,Z1430,Z1430⟩,⟨Z2380,Z7041,Z2380,Z2380⟩,⟨(R u127 Z3291 127),(R Z7776 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4920,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6408,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2700,Z7216,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z261 22),Z3978,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨Z2130,Z6696,Z2130,Z2130⟩,⟨Z2965,Z7413,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u26 26),Z4250,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1322 90),Z5629,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2241,Z6909,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z7687,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4748,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,Z6052,Z1478,Z1478⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7077,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3355,(R Z7823 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z925,Z4965,Z925,Z925⟩,⟨(R u102 Z1907 102),Z6476,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2781,Z7238,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5219,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2148,Z6742,Z2148,Z2148⟩,⟨Z3005,Z7442,Z3005,Z3005⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨(R u90 Z1338 90),Z5818,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2278,Z6941,Z2278,Z2278⟩,⟨Z3214,(R Z7716 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z690,Z4772,Z690,Z690⟩,⟨(R u90 Z1532 90),Z6124,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2533 113),Z7119,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R u24 Z971 24),Z5041,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6548,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2840 127),Z7257,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z390,Z4104,Z390,Z390⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5293,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2168,Z6777,Z2168,Z2168⟩,⟨(R u127 Z3056 127),Z7572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R Z1392 u95 95),Z5846,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2344,Z6986,Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z7743,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,Z4830,Z721,Z721⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6192,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7144,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4846,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z7153 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3847,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z978,Z5048,Z978,Z978⟩,⟨Z1984,Z6572,Z1984,Z1984⟩,⟨(R u127 Z2850 127),Z7266,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4120,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),Z5306,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2174,Z6789,Z2174,Z2174⟩,⟨Z3083,Z7591,Z3083,Z3083⟩⟩,⟨⟨Z585,Z4644,Z585,Z585⟩,⟨Z1404,Z5860,Z1404,Z1404⟩,⟨(R u48 Z2351 48),Z6996,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3257 127),(R Z7753 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4896,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1783,Z6288,Z1783,Z1783⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7191,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1031 22),Z5094,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2084,(R Z6640 u104 104),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z7331,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4196,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1274,Z5493,Z1274,Z1274⟩,⟨Z2198,Z6889,Z2198,Z2198⟩,⟨(R u63 Z3126 63),Z7655,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z612,Z4726,Z612,Z612⟩,⟨(R u90 Z1435 90),Z6000,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2393,Z7047,Z2393,Z2393⟩,⟨Z3317,Z7793,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4934,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6428,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u49 Z2719 49),Z7226,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3992,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u22 Z1081 22),Z5181,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2137,Z6716,Z2137,Z2137⟩,⟨Z2977,(R Z7427 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z492,Z4324,Z492,Z492⟩,⟨(R u90 Z1327 90),Z5650,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u48 Z2249 48),Z6915,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3188,Z7695,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z4755,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1496 u95 95),(R Z6076 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2515 49),Z7098,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z7836,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z948,Z4996,Z948,Z948⟩,⟨(R u102 Z1957 102),Z6497,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2793 102),Z7243,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z353,Z4054,Z353,Z353⟩,⟨(R u22 Z1101 22),Z5245,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2153,Z6752,Z2153,Z2153⟩,⟨Z3018,(R Z7469 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4448,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1355,Z5825,Z1355,Z1355⟩,⟨(R Z2291 u112 112),Z6961,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3223,Z7723,Z3223,Z3223⟩⟩,⟨⟨Z697,Z4783,Z697,Z697⟩,⟨(R u96 Z1542 96),Z6140,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2538 113),Z7126,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4877,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6232,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7162,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u100 Z180 100),Z3855,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z987 24),Z5055,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2002 u47 47),Z6588,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u24 Z2875 24),(R Z7274 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1201 24),Z5431,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2179,Z6824,Z2179,Z2179⟩,⟨(R Z3096 u52 52),(R Z7612 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z590,Z4664,Z590,Z590⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5872,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2358,Z7022,Z2358,Z2358⟩,⟨Z3264,Z7759,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4903,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),Z6312,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2688 116),(R Z7195 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,Z5100,Z1064,Z1064⟩,⟨Z2112,Z6660,Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z7351,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z4224,Z460,Z460⟩,⟨(R u90 Z1315 90),Z5501,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2212 u47 47),Z6901,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3140 63),Z7673,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z616,Z4734,Z616,Z616⟩,⟨(R u96 Z1439 96),Z6016,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7056,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z7804,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z877 22),Z4954,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1886,Z6448,Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z7230,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4004,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1085 22),Z5191,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2141,Z6721,Z2141,Z2141⟩,⟨(R Z2990 u26 26),Z7433,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z498,Z4346,Z498,Z498⟩,⟨(R u90 Z1331 90),Z5692,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2258,Z6930,Z2258,Z2258⟩,⟨Z3198,Z7703,Z3198,Z3198⟩⟩,⟨⟨Z669,Z4762,Z669,Z669⟩,⟨(R u22 Z1508 22),Z6093,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3413,Z7845,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,Z5030,Z960,Z960⟩,⟨(R u102 Z1967 102),Z6516,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z7248,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z363 24),Z4072,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1168,Z5255,Z1168,Z1168⟩,⟨Z2157,Z6756,Z2157,Z2157⟩,⟨(R u63 Z3025 63),Z7481,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4468,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1369,Z5835,Z1369,Z1369⟩,⟨Z2313,Z6971,Z2313,Z2313⟩,⟨Z3227,(R Z7734 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z711,Z4806,Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7130 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4882,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6252,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z7169,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3861,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u116 Z1005 116),Z5061,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2027 u104 104),(R Z6604 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 Z2896 116),Z7283,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z429,Z4164,Z429,Z429⟩,⟨(R Z1257 u26 26),Z5442,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2184,Z6842,Z2184,Z2184⟩,⟨(R u116 Z3112 116),Z7638,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z599,Z4684,Z599,Z599⟩,⟨(R u96 Z1425 96),Z5960,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2367,Z7036,Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z7768,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4915,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1817,Z6344,Z1817,Z1817⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7200,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3915,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z5124,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,Z6676,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7361,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u26 26),Z4244,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1319 90),Z5508,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2237,Z6906,Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z7681,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4744,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1456,Z6036,Z1456,Z1456⟩,⟨(R u48 (R Z2476 u47 47) 48),Z7070,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3351,(R Z7818 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u86 86),Z4961,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1899 102),Z6464,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2750,Z7234,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5215,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2145,Z6731,Z2145,Z2145⟩,⟨(R u90 Z3001 90),(R Z7437 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4360,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1335 90),Z5701,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2272,Z6937,Z2272,Z2272⟩,⟨Z3203,Z7708,Z3203,Z3203⟩⟩,⟨⟨Z682,Z4767,Z682,Z682⟩,⟨(R u96 (R u90 Z1527 90) 96),Z6108,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u113 Z2530 113),Z7114,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,Z5037,Z967,Z967⟩,⟨(R (R u102 Z1971 102) u104 104),Z6536,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2826 63),Z7253,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4096,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5290,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2165,Z6760,Z2165,Z2165⟩,⟨(R u127 Z3049 127),Z7567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1388 u95 95),Z5841,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,Z6983,Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7740,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z717,Z4811,Z717,Z717⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6176,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2550 49),Z7135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4887,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6268 u104 104),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z7181 u104 104),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u116 Z1016 116),Z5071,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u48 Z2039 48),Z6625,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2921 49),Z7292,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4182,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),Z5486,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z6873,Z2189,Z2189⟩,⟨(R u116 Z3117 116),Z7647,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z607,Z4700,Z607,Z607⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5984,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R u102 Z2382 102),Z7042,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3292 127),(R Z7781 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4922,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6412,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2706 49),Z7217,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3980,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5173,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2131,Z6700,Z2131,Z2131⟩,⟨Z2966,Z7417,Z2966,Z2966⟩⟩,⟨⟨Z486,Z4252,Z486,Z486⟩,⟨(R u90 Z1323 90),Z5633,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2242,(R Z6910 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z7688,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4749,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z6056,Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z7078,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7825 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨Z1911,Z6480,Z1911,Z1911⟩,⟨(R u102 Z2782 102),Z7239,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1093 22),Z5220,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2149,Z6746,Z2149,Z2149⟩,⟨(R u90 Z3007 90),Z7443,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4368,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1339 90),Z5820,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u100 Z2282 100),Z6944,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3218,Z7718,Z3218,Z3218⟩⟩,⟨⟨Z692,Z4776,Z692,Z692⟩,⟨(R u90 Z1533 90),Z6125,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2534 113),Z7120,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z972,Z5042,Z972,Z972⟩,⟨Z1977,Z6552,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z7259,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4112,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5295,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2169,Z6781,Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z7577,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,Z4624,Z576,Z576⟩,⟨(R Z1393 u95 95),Z5850,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2345,Z6987,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7744,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,Z4833,Z722,Z722⟩,⟨Z1659,Z6196,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7146,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4847,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6216,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R Z7157 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3848,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z981 24),Z5049,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1989,(R Z6576 u104 104),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z7267,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4122,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5310,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2175,Z6791,Z2175,Z2175⟩,⟨Z3087,Z7592,Z3087,Z3087⟩⟩,⟨⟨Z586,Z4648,Z586,Z586⟩,⟨Z1414,Z5862,Z1414,Z1414⟩,⟨(R u48 Z2352 48),Z6999,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3258 127),Z7754,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4897,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),Z6292,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2684 116),Z7192,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1032 22),Z5095,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2107,(R Z6648 u104 104),Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z7332,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4204,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1277,Z5494,Z1277,Z1277⟩,⟨Z2203,Z6890,Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z7662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z613,Z4728,Z613,Z613⟩,⟨(R u90 Z1436 90),(R Z6004 u104 104),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u102 Z2394 102),Z7048,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3318,(R Z7797 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4935,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6432,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2727 113),Z7227,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4000,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1082 22),Z5184,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2138,Z6718,Z2138,Z2138⟩,⟨Z2979,Z7429,Z2979,Z2979⟩⟩,⟨⟨(R u90 Z495 90),Z4340,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1328 90),Z5651,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2252,Z6916,Z2252,Z2252⟩,⟨Z3194,Z7696,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4756,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u95 95),Z6080,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2518 49),Z7101,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,Z7839,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z949,Z4999,Z949,Z949⟩,⟨(R u102 Z1958 102),Z6500,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),Z7244,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨Z1129,Z5246,Z1129,Z1129⟩,⟨Z2154,Z6753,Z2154,Z2154⟩,⟨(R u63 Z3019 63),(R Z7472 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1356,Z5826,Z1356,Z1356⟩,⟨Z2300,Z6962,Z2300,Z2300⟩,⟨Z3224,Z7725,Z3224,Z3224⟩⟩,⟨⟨Z702,Z4800,Z702,Z702⟩,⟨(R u90 Z1545 90),(R Z6144 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2539 113),Z7127,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4878,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7163,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u100 Z182 100),Z3858,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z999,Z5056,Z999,Z999⟩,⟨Z2016,Z6596,Z2016,Z2016⟩,⟨(R u24 Z2879 24),(R Z7276 u104 104),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1235,Z5436,Z1235,Z1235⟩,⟨Z2180,Z6827,Z2180,Z2180⟩,⟨(R u116 Z3105 116),Z7622,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z591,Z4668,Z591,Z591⟩,⟨(R u90 Z1422 90),Z5874,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u48 Z2360 48),Z7026,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3265 63),Z7761,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4904,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1796 100),Z6328,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7196,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,Z5101,Z1065,Z1065⟩,⟨Z2113,Z6668,Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R Z7355 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨(R u90 Z1316 90),Z5502,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2214 u47 47),Z6902,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3151 127),Z7677,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z617,Z4736,Z617,Z617⟩,⟨Z1447,Z6024,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7058,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7807,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z888 u26 26),Z4958,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),Z6452,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7231 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4017,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1086 22),Z5209,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2142,Z6726,Z2142,Z2142⟩,⟨Z2992,Z7434,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z499 90),Z4348,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1332 90),Z5696,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u48 Z2261 48),Z6934,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3199,Z7704,Z3199,Z3199⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R u22 Z1509 22),Z6096,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),Z7108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z964,Z5033,Z964,Z964⟩,⟨(R u102 Z1968 102),Z6520,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),(R Z7250 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4076,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1171,Z5256,Z1171,Z1171⟩,⟨Z2158,(R Z6757 u104 104),Z2158,Z2158⟩,⟨(R u63 Z3037 63),Z7482,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4484,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1371,Z5836,Z1371,Z1371⟩,⟨(R Z2317 u47 47),Z6977,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3236 63),Z7735,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z714,Z4807,Z714,Z714⟩,⟨(R u96 Z1644 96),Z6164,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2547 49),Z7131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4883,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z6256,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z7173,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3863,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u116 Z1006 116),Z5066,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2028 u104 104),Z6608,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7285,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),Z5446,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2186,Z6846,Z2186,Z2186⟩,⟨Z3113,Z7641,Z3113,Z3113⟩⟩,⟨⟨Z601,Z4686,Z601,Z601⟩,⟨(R u96 Z1426 96),Z5964,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2373 u38 38),Z7038,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7770,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4916,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u100 Z1846 100),Z6348,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7201,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3946,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z5126,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2122,Z6684,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z7387,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4246,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),Z5593,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2238,Z6907,Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z7683,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4745,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7071,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3352,(R Z7819 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z4963,Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z6468 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2753,Z7236,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5216,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2146,Z6733,Z2146,Z2146⟩,⟨Z3002,Z7439,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z504 90),Z4362,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1336 90),Z5705,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u100 Z2276 100),(R Z6939 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3212,Z7711,Z3212,Z3212⟩⟩,⟨⟨Z688,Z4769,Z688,Z688⟩,⟨(R u96 Z1529 96),Z6112,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2531 113),Z7116,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z5039,Z969,Z969⟩,⟨(R (R u102 Z1972 102) u104 104),Z6540,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2834 127),Z7255,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,Z4098,Z375,Z375⟩,⟨(R (R Z1179 u88 88) u95 95),Z5291,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2166,Z6762,Z2166,Z2166⟩,⟨(R u127 Z3050 127),Z7568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1389 u95 95),Z5842,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2342,Z6984,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z7741 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,Z4812,Z718,Z718⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6184,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2551 49),Z7136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z4888,Z758,Z758⟩,⟨(R u100 Z1753 100),Z6272,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2680 116),Z7183,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1017 u88 88),Z5072,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u48 Z2050 48),Z6628,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2926 49),Z7296,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),Z5487,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2191,Z6876,Z2191,Z2191⟩,⟨Z3120,Z7648,Z3120,Z3120⟩⟩,⟨⟨Z608,Z4704,Z608,Z608⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5988,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u102 Z2383 102),Z7043,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7783,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4925,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6416,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u49 Z2707 49),Z7218,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3982,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5175,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2133,Z6712,Z2133,Z2133⟩,⟨Z2968,Z7422,Z2968,Z2968⟩⟩,⟨⟨(R u90 Z488 90),Z4318,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1324 90),Z5640,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 Z2243 48),Z6911,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3166 127),Z7691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4750,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z6064,Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z7080,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7826 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z935,Z4986,Z935,Z935⟩,⟨Z1923,Z6488,Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z7240,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),Z5221,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2150,Z6747,Z2150,Z2150⟩,⟨(R u90 Z3010 90),Z7448,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4424,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1340 90),Z5821,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u100 Z2283 100),Z6945,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3220,Z7719,Z3220,Z3220⟩⟩,⟨⟨Z693,Z4777,Z693,Z693⟩,⟨Z1536,Z6128,Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z7122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z5044,Z973,Z973⟩,⟨Z1978,Z6556,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z7260,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4113,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5296,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2170,Z6782,Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z7583,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨Z1394,Z5854,Z1394,Z1394⟩,⟨Z2347,Z6988,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7747,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,Z4835,Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7147,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z4848,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),Z7158,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3849,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z982 24),Z5050,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1990,Z6580,Z1990,Z1990⟩,⟨Z2855,Z7270,Z2855,Z2855⟩⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5311,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2177,Z6809,Z2177,Z2177⟩,⟨(R Z3092 u52 52),Z7596,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z587,Z4652,Z587,Z587⟩,⟨(R (R Z1415 u26 26) u32 32),Z5867,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2354,Z7010,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7755,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4901,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1787 u36 36),Z6300,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7193,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨Z218,Z3880,Z218,Z218⟩,⟨Z1037,Z5096,Z1037,Z1037⟩,⟨Z2108,(R Z6652 u104 104),Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z7338,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z4206,Z455,Z455⟩,⟨Z1280,Z5497,Z1280,Z1280⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7668 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z614,Z4732,Z614,Z614⟩,⟨(R u96 Z1437 96),Z6008,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2397 u112 112),Z7049,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3321,(R Z7802 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4936,Z864,Z864⟩,⟨Z1871,Z6436,Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z7228,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z4001,Z300,Z300⟩,⟨(R u22 Z1083 22),Z5186,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2139,Z6719,Z2139,Z2139⟩,⟨Z2986,Z7430,Z2986,Z2986⟩⟩,⟨⟨Z496,Z4342,Z496,Z496⟩,⟨(R u90 Z1329 90),Z5684,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u48 Z2254 48),Z6917,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3195,Z7697,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4760,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1499 u95 95),Z6084,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2520 49),Z7102,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3403,Z7842,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z950,Z5000,Z950,Z950⟩,⟨(R u102 Z1959 102),(R Z6508 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2801 u86 86),Z7246,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u24 Z356 24),Z4062,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1130 24),Z5251,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2155,Z6754,Z2155,Z2155⟩,⟨(R u63 Z3023 63),Z7474,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4460,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,Z5830,Z1364,Z1364⟩,⟨Z2302,Z6965,Z2302,Z2302⟩,⟨Z3225,Z7728,Z3225,Z3225⟩⟩,⟨⟨Z705,Z4801,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6148,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z7128,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4880,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6244,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7165,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3859,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u116 Z1000 116),Z5058,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z2024 u104 104),Z6597,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u52 52),Z7278,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1247,Z5440,Z1247,Z1247⟩,⟨Z2181,Z6837,Z2181,Z2181⟩,⟨(R u116 Z3106 116),Z7623,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z594,Z4672,Z594,Z594⟩,⟨(R u90 Z1423 90),Z5886,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 Z2361 48),Z7029,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3266 63),Z7762,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u96 (R u79 Z787 79) 96),Z4906,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u100 Z1799 100),Z6332,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7197,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1069,Z5115,Z1069,Z1069⟩,⟨Z2115,Z6669,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z7356,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R u90 Z1317 90),Z5506,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,Z6904,Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7678,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4739,Z618,Z618⟩,⟨Z1452,Z6028,Z1452,Z1452⟩,⟨(R u48 Z2465 48),Z7062,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3327,Z7811,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z904 90),Z4959,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1894 u38 38),Z6456,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z7232,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5210,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2143,Z6729,Z2143,Z2143⟩,⟨Z2994,Z7435,Z2994,Z2994⟩⟩,⟨⟨Z500,Z4352,Z500,Z500⟩,⟨(R u90 Z1333 90),Z5699,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2266 u36 36),Z6935,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3200,Z7706,Z3200,Z3200⟩⟩,⟨⟨Z676,Z4765,Z676,Z676⟩,⟨Z1510,Z6100,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z7112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z965,Z5034,Z965,Z965⟩,⟨(R u102 Z1969 102),Z6528,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2820 63),Z7251,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨Z1174,Z5286,Z1174,Z1174⟩,⟨Z2159,Z6758,Z2159,Z2159⟩,⟨Z3042,Z7484,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z550 79),Z4488,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,Z5838,Z1375,Z1375⟩,⟨(R Z2318 u47 47),Z6980,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),Z7736,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4808,Z715,Z715⟩,⟨(R u96 Z1645 96),Z6168,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2548 49),Z7132,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z4884,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),Z6260,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),Z7176,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3866,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u116 Z1011 116),Z5067,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2029,Z6612,Z2029,Z2029⟩,⟨Z2912,Z7286,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),Z5451,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2187,Z6847,Z2187,Z2187⟩,⟨(R u116 Z3114 116),(R Z7645 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z605,Z4688,Z605,Z605⟩,⟨(R u96 Z1427 96),Z5968,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2379 102),Z7040,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7775,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4918,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6404,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2695 116),Z7215,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨(R Z1074 u86 86),Z5137,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2125,Z6688,Z2125,Z2125⟩,⟨Z2961,Z7391,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u26 26),Z4248,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1321 90),Z5595,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2240,Z6908,Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z7684,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4746,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1471,Z6044,Z1471,Z1471⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7072,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3353,(R Z7822 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z922,Z4964,Z922,Z922⟩,⟨(R u102 Z1906 102),Z6472,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u22 Z2768 22),Z7237,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5217,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2147,Z6738,Z2147,Z2147⟩,⟨(R u90 Z3004 90),Z7440,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z507,Z4364,Z507,Z507⟩,⟨(R u90 Z1337 90),Z5817,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u100 Z2277 100),Z6940,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3213,(R Z7712 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z689,Z4771,Z689,Z689⟩,⟨(R u96 Z1530 96),Z6120,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2532 113),Z7117,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z970,Z5040,Z970,Z970⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6544 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2837 127),Z7256,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z380,Z4100,Z380,Z380⟩,⟨(R (R Z1180 u88 88) u95 95),Z5292,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2167,(R Z6772 u104 104),Z2167,Z2167⟩,⟨(R u127 Z3051 127),Z7569,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4508,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1390 u95 95),Z5844,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2343,(R Z6985 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z7742,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4826,Z720,Z720⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6188,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7139,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4891,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7186,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,Z5089,Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6632 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),Z7302,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),Z5489,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2192,Z6884,Z2192,Z2192⟩,⟨Z3124,Z7650,Z3124,Z3124⟩⟩,⟨⟨Z610,Z4708,Z610,Z610⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5992,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u102 Z2391 102),Z7044,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7786,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4930,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1859 100),Z6420,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2712 49),Z7221,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3984,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5177,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2135,Z6713,Z2135,Z2135⟩,⟨Z2971,Z7423,Z2971,Z2971⟩⟩,⟨⟨Z489,Z4320,Z489,Z489⟩,⟨(R u90 Z1325 90),Z5641,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2245,Z6912,Z2245,Z2245⟩,⟨Z3175,Z7692,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4751,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1494 u95 95),Z6068,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2511 49),Z7095,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3370,(R Z7829 u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z940,Z4988,Z940,Z940⟩,⟨(R u102 Z1955 102),Z6492,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2790,(R Z7241 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z4050,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1095 22),Z5240,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2151,Z6749,Z2151,Z2151⟩,⟨(R u90 Z3011 90),Z7449,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,Z5822,Z1341,Z1341⟩,⟨Z2284,Z6959,Z2284,Z2284⟩,⟨Z3221,Z7721,Z3221,Z3221⟩⟩,⟨⟨Z694,Z4781,Z694,Z694⟩,⟨(R u96 (R u90 Z1538 90) 96),Z6132,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u113 Z2536 113),Z7123,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3454⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z975 24),Z5045,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1980,Z6564,Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z7263,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4114,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1188 24),Z5297,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2171,Z6783,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z7586,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,Z4632,Z580,Z580⟩,⟨Z1402,Z5855,Z1402,Z1402⟩,⟨Z2348,Z6990,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7748 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4837,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z7151,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29547 ok29547)

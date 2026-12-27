import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s25928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 9150539909450900865052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995624981) (lf 1004421475300212774) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194343) (lf 134151559610406) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187977) (lf 3178861) (lf 1187977) (lf 1187977)) (node (lf 11142328850567594819598) (lf 138550143057966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711885013) (lf 990899682979577924) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040563618513108) (lf 127557442535506) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 68723570745373) (lf 131955757547606) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555800609) (lf 111059801817096) (lf 53332555800609) (lf 53332555800609)) (lf 68727329366077)) (node (node (lf 120957017759898) (lf 8855139796094808195088) (lf 120957017759898) (lf 120957017759898)) (node (lf 1941707) (lf 1062926485121916940) (lf 1941707) (lf 1941707)) (node (lf 16577781959) (lf 491540) (lf 16577781959) (lf 16577781959)) (lf 3187075))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 15570616456) (lf 7084369473998944649260) (lf 15570616456) (lf 15570616456)) (node (lf 134704738771155) (lf 1564732) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177961) (lf 8117540263416377835562) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 123157516910646) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 1004421477716131914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9150697582724241866934) (lf 990899676335603768) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 13087752250) (lf 5838659603) (lf 5838659603)) (node (lf 140750441922720) (lf 8265105228598277226574) (lf 140750441922720) (lf 140750441922720)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (lf 1153060609204256988)) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 122608834625556) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712081641) (lf 134148203708436) (lf 16712081641) (lf 16712081641)) (lf 3260685))) (node (node (node (lf 2483200005) (lf 3227987) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715851) (lf 117659287601196) (lf 129204361715851) (lf 129204361715851)) (node (lf 48934106488855) (lf 15570821224) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 14764703800) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 9298239979323086733370) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839366271999406669852) (lf 1062968266563772504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775456473) (lf 1044943972181000252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14496743560) (lf 14631329882) (lf 14496743560) (lf 14496743560)) (node (lf 15369674949) (lf 882810539452432392) (lf 15369674949) (lf 15369674949)) (node (lf 8929278100447367282850) (lf 8117333081340843999244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056431)) (node (node (lf 6510092321) (lf 7084333436405832597532) (lf 6510092321) (lf 6510092321)) (node (lf 1843345) (lf 1004400584444756004) (lf 1843345) (lf 1843345)) (node (lf 1941613) (lf 11006345252) (lf 1941613) (lf 1941613)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 7600878309163263246382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 134155384815672) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 120959433146436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 9298276011418640646208) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353237) (lf 990866690986377224) (lf 16980353237) (lf 16980353237)) (node (lf 8255135803) (lf 8560262136579375169606) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519692063694914) (lf 765688908842614796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443613413) (lf 1044912086343712780) (lf 16443613413) (lf 16443613413)) (lf 8658034753)) (node (node (lf 1368227) (lf 7822284264148849655836) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 990882084351082532) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104396091565) (lf 8707745998485074772004) (lf 139104396091565) (lf 139104396091565)) (lf 3162411)))) (node (node (node (node (lf 90119) (lf 3522875) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 9298167905236374257692) (lf 15503581351) (lf 15503581351)) (node (lf 51133264076869) (lf 1062940778773078054) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040943791) (lf 7969876236634862157862) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9150593962542034059310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 1062957277017636932) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896951) (lf 127557845188696) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 963877534318641198) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 131956025983066) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 129751499767816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 114852675792889672658288700)) (node (node (lf 270363) (lf 94567664025616) (lf 270363) (lf 270363)) (node (lf 15906463885) (lf 90166329114644) (lf 15906463885) (lf 15906463885)) (node (lf 1908841) (lf 14496235540) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 102266124582956) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237829) (lf 13288333382) (lf 121510599237829) (lf 121510599237829)) (node (lf 1990771) (lf 107764085456946) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 3506553) (lf 9731940491) (lf 9731940491)) (node (lf 1458340) (lf 8855364996966898057270) (lf 1458340) (lf 1458340)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 990907372917112888) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237127) (lf 1080966176089964602) (lf 1237127) (lf 1237127)) (node (lf 614467) (lf 9298140914424935563348) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9003056017858387312648) (lf 1990885) (lf 1990885)) (lf 1056863)) (node (node (lf 1826971) (lf 138548129792016) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 118753631862804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7315742795) (lf 1044942872669356052) (lf 7315742795) (lf 7315742795)) (lf 3440913))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 136350985551916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415315) (lf 16376127604) (lf 135804250415315) (lf 135804250415315)) (node (lf 16309182643) (lf 13153894460) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 119859854393379) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220062870) (lf 119859653066816) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185305) (lf 1062970465587003452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1946378251) (lf 16107724912) (lf 1946378251) (lf 1946378251)) (node (lf 12027736550504854511682) (lf 909801897895477256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258181) (lf 108861046964236) (lf 7047258181) (lf 7047258181)) (lf 2023647)) (node (node (lf 15100813469) (lf 9150368772665060474908) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 1004410480049553444) (lf 1728595) (lf 1728595)) (node (lf 62129722662957) (lf 115459727441956) (lf 62129722662957) (lf 62129722662957)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 8855274920576303972398) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 122609640030268) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549875) (lf 115462009143366) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784712) (lf 878304193461829676) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126004372998078618) (lf 123159127523406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344028) (lf 7748371176069194350600) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16980598971)) (node (node (lf 33537050976269) (lf 1117009268907638868) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385788735498) (lf 122604942229516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443547813) (lf 8117513225325939146764) (lf 16443547813) (lf 16443547813)) (lf 17249050873)) (node (node (lf 1315075282931302404) (lf 113260167282716) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8929206034056162730178) (lf 1062939679261450276) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 15906676909) (lf 8117513238520078680100) (lf 15906676909) (lf 15906676909)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 6862972516317008347180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 11409285162) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 107763548586026) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 32439284424723) (lf 102266795671606) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 909835982755938374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 129757136912476) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 12215148598) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564847) (lf 136354475212896) (lf 1564847) (lf 1564847)) (node (lf 15101272225) (lf 7969795155348894924808) (lf 15101272225) (lf 15101272225)) (lf 141304224719085)) (node (node (lf 221199) (lf 9150368766067990708240) (lf 221199) (lf 221199)) (node (lf 1941725) (lf 1564692) (lf 1941725) (lf 1941725)) (node (lf 1621357445551800420) (lf 16375513108) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 105564659515436) (lf 102816082665643) (lf 102816082665643)) (node (lf 990910679573217476) (lf 14094426194) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986896947) (lf 127555295051826) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (node (lf 1999012) (lf 7822284280641524072506) (lf 1999012) (lf 1999012)) (node (lf 68725718605909) (lf 1004423677276291154) (lf 68725718605909) (lf 68725718605909)) (node (lf 66527500640313) (lf 1098999263142838328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 9150666047623862812768) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1062926485121302540) (lf 1990887) (lf 1990887)) (lf 974959)) (node (node (lf 1564815) (lf 8265096187314162008080) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 129749620613140) (lf 16040714439) (lf 16040714439)) (node (lf 16846266603) (lf 1098993765584617492) (lf 16846266603) (lf 16846266603)) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 8265096202707324796972) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164807) (lf 122607492366386) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867109) (lf 14496235580) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 981891930814890000) (lf 9731956875) (lf 9731956875)) (node (lf 171531867463734) (lf 138551351017536) (lf 171531867463734) (lf 171531867463734)) (node (lf 16980353243) (lf 6051162634893771505672) (lf 16980353243) (lf 16980353243)) (node (lf 1121531563521933528) (lf 7969939303522319876164) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6107389979) (lf 16912449603) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 1062924286098661384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 120955675049996) (lf 7315693605) (lf 7315693605)) (lf 9445859000902036996286)) (node (node (lf 12953329809) (lf 7896026204447548293148) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222141603906) (lf 909832139095752740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13429788193594314407980) (lf 129753378816036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 9298023799943902789678) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1549304248956297300) (lf 1004411581708681284) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16980582645) (lf 115462277578826) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 963864889196724268) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738222026781) (lf 117661971955796) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 8707601867903835865096) (lf 778327) (lf 778327)) (lf 16846250171)) (node (node (lf 85835946946058649289785356) (lf 1117010368419266646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15772377291) (lf 945832893065191436) (lf 15772377291) (lf 15772377291)) (node (lf 7047274535) (lf 9003074034455920082956) (lf 7047274535) (lf 7047274535)) (lf 17249018097)) (node (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206034056095482002) (lf 14966636582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584211023) (lf 8707908128071660404772) (lf 7584211023) (lf 7584211023)) (lf 3522863)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 8264925065921484406828) (lf 15637717129) (lf 15637717129)) (node (lf 64327672045589) (lf 1099000916034355242) (lf 64327672045589) (lf 64327672045589)) (node (lf 1657395039200706664) (lf 127554758180906) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 3178869) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 7896071254737473241142) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 134156257230956) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 954870335600754742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 138555109113976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 9002902895471056437256) (lf 942181) (lf 942181)) (lf 1153060609606975724)) (node (node (lf 1319067) (lf 7822284257551779889168) (lf 1319067) (lf 1319067)) (node (lf 15906414733) (lf 107764957872148) (lf 15906414733) (lf 15906414733)) (node (lf 16712016103) (lf 129749620293652) (lf 16712016103) (lf 16712016103)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 8855301941074556616748) (lf 129205167038635) (lf 129205167038635)) (node (lf 1098999269854716100) (lf 14967046232) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16577896691) (lf 13153894456) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3359103) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767837) (lf 1099000918718709842) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445145505848) (lf 990899676335603772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942537) (lf 14228676692) (lf 14563942537) (lf 14563942537)) (node (lf 1459212463387459588) (lf 738665112055087112) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925315) (lf 8707601870102859120652) (lf 1925315) (lf 1925315)) (lf 2105583)) (node (node (lf 4362346525) (lf 8043555121041219354652) (lf 4362346525) (lf 4362346525)) (node (lf 1974479) (lf 1004393987374891044) (lf 1974479) (lf 1974479)) (node (lf 16846250187) (lf 93469494558756) (lf 16846250187) (lf 16846250187)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 9150593961442522431532) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191327264458147414166) (lf 1099000916571226162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250681428) (lf 16375513148) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232299) (lf 8855446067257749012544) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218709) (lf 8707493781512778776584) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615707) (lf 9002983993249698086980) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 860277698176778252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906709733) (lf 76969840934924) (lf 15906709733) (lf 15906709733)) (lf 8658067553)) (node (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 120410953392339) (lf 945846088077295652) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980484331) (lf 1062939679261130788) (lf 16980484331) (lf 16980484331)) (lf 3211559))) (node (node (node (lf 145136608681990) (lf 3178857) (lf 145136608681990) (lf 145136608681990)) (node (lf 1433647) (lf 119858445107246) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 1004418178778546244) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664461525) (lf 129755928952906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 1008913530458210348) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 136353669906516) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 7748398197666958622728) (lf 1827031) (lf 1827031)) (lf 68727732019293)) (node (node (lf 85837127663780156267462668) (lf 1117015865977405536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120410416439435) (lf 990868890211549196) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 1098968476816801812) (lf 15638257863) (lf 15638257863)) (lf 17248952513)) (node (node (lf 1876133) (lf 7822347314543632957468) (lf 1876133) (lf 1876133)) (node (lf 64327403610195) (lf 1004410480183771174) (lf 64327403610195) (lf 64327403610195)) (node (lf 7449927759) (lf 11140562982) (lf 7449927759) (lf 7449927759)) (lf 3309875))))) (node (node (node (node (node (lf 90117) (lf 3326265) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 9298113862040845713436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158341) (lf 990883183862710310) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194319) (lf 990883183661088806) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7896134300734210031662) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950553) (lf 990899676537126980) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 129756465823826) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 136353804124246) (lf 532543) (lf 532543)) (node (lf 12987084341976450695256) (lf 115457848393736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 68727329235005)) (node (node (lf 990879889489084556) (lf 6420241635954756255760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663117) (lf 1062972117002059788) (lf 1663117) (lf 1663117)) (node (lf 16577781927) (lf 13153894420) (lf 16577781927) (lf 16577781927)) (lf 3219847))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 15570600072) (lf 100067101294636) (lf 15570600072) (lf 15570600072)) (node (lf 121510330785989) (lf 13154902084) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248952557) (lf 8707854088174666743850) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 131953610063926) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 990902975072010314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 1098986069003108408) (lf 2039929) (lf 2039929))) (node (node (lf 3691175943) (lf 954865386523361338) (lf 3691175943) (lf 3691175943)) (node (lf 1597507) (lf 9298122896727891165262) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1056891)) (node (node (lf 1269911) (lf 123154966773776) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 111057050353684) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465828) (lf 945863679390810132) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 119858310889516) (lf 129205167022219) (lf 129205167022219)) (node (lf 103367511432038939215151126) (lf 15571083368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 15570108472) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 3506559) (lf 1140973579) (lf 1140973579)) (node (lf 855784546461073558) (lf 113262583201856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839492374438441861148) (lf 1099000919121363032) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 990902974870536252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 118757994446984) (lf 15033983072) (lf 118757994446984) (lf 118757994446984)) (node (lf 1026937276495052932) (lf 882780300131205128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 9395699724) (lf 1876069) (lf 1876069)) (lf 2056415)) (node (node (lf 1319069) (lf 95667980976156) (lf 1319069) (lf 1319069)) (node (lf 1974417) (lf 122606552809508) (lf 1974417) (lf 1974417)) (node (lf 68727060930667) (lf 107763145932836) (lf 68727060930667) (lf 68727060930667)) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 8855256906177794457646) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332287348821) (lf 107764957872188) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320661) (lf 127556503011396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832803997) (lf 1062924286098046984) (lf 14832803997) (lf 14832803997)) (node (lf 16980599027) (lf 9002984000946279481426) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 981901280086278228) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 12818939916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676933) (lf 1062926485121630220) (lf 15906676933) (lf 15906676933)) (lf 8657969249)) (node (node (lf 1400995) (lf 8855301932278463594524) (lf 1400995) (lf 1400995)) (node (lf 133604958691475) (lf 1044940127917113380) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175177901) (lf 9002893903664964468772) (lf 16175177901) (lf 16175177901)) (lf 3244331)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 12282290311) (lf 9298239962830412316700) (lf 12282290311) (lf 12282290311)) (node (lf 64327672078421) (lf 1062972118746890278) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040911055) (lf 97867943788586) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 9150666020136072118318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 1062957271447494724) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 129756868477016) (lf 7986798647) (lf 7986798647))) (node (node (lf 945853788618670227) (lf 981891932828155950) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1581247) (lf 136354072559706) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450662432) (lf 134149546344456) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 114852675792889672121417788)) (node (node (lf 270359) (lf 8264916043329066860560) (lf 270359) (lf 270359)) (node (lf 1810629) (lf 122606552645652) (lf 1810629) (lf 1810629)) (node (lf 66528037642343) (lf 14764703764) (lf 66528037642343) (lf 66528037642343)) (lf 3293443))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 7822257251347178405932) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007239381) (lf 14966898758) (lf 134705007239381) (lf 134705007239381)) (node (lf 8255348851) (lf 115460666966066) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 16376021156) (lf 8855401025763917086774) (lf 16376021156) (lf 16376021156)) (node (lf 53332555817045) (lf 1099000918181838922) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 1062964968028782648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 1135009371618508858) (lf 1499287) (lf 1499287)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 738667307118788620) (lf 1876163) (lf 1876163)) (lf 1007735)) (node (node (lf 1237135) (lf 8265069165716397735952) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 122610042732564) (lf 13893198023) (lf 13893198023)) (node (lf 7315742763) (lf 1098986069003108372) (lf 7315742763) (lf 7315742763)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 138550008840236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748119) (lf 16375513183) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 13288128572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 10939924496) (lf 5301723147) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1062977062656868447) (lf 14832853205) (lf 14832853205)) (node (lf 9445854497302812360920) (lf 1062977062656868412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512300269574) (lf 1004418174752014344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258149) (lf 111060070252556) (lf 7047258149) (lf 7047258149)) (lf 2023615)) (node (node (lf 1319057) (lf 6863008536317934354460) (lf 1319057) (lf 1319057)) (node (lf 50033618231379) (lf 891817740586237988) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727060930605) (lf 118758262374436) (lf 68727060930605) (lf 68727060930605)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449987498068) (lf 120952655151164) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16443662549) (lf 120959567364166) (lf 16443662549) (lf 16443662549))) (node (node (lf 1224996691971768328) (lf 11544059948) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126004372998013082) (lf 131955220676686) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 7969732104954111623176) (lf 1826911) (lf 1826911)) (lf 16846315739)) (node (node (lf 51129237020685) (lf 981902377450422358) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698537163) (lf 882810539720867852) (lf 14698537163) (lf 14698537163)) (node (lf 15369543845) (lf 8707809035685718540300) (lf 15369543845) (lf 15369543845)) (lf 17249050865)) (node (node (lf 1315106069726666786) (lf 116558702215196) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8043744303020015894674) (lf 1062972118612672548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484269) (lf 9002956954059747770404) (lf 16980484269) (lf 16980484269)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 7084333445201925619756) (lf 11208532105) (lf 11208532105)) (node (lf 64327403610133) (lf 882810541734133802) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662171752) (lf 111062083518506) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 63225878437907) (lf 7896044233139708969014) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 134155183489116) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 12214362166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191840) (lf 8117369107938839773192) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304224719069)) (node (node (lf 188431) (lf 100065222246416) (lf 188431) (lf 188431)) (node (lf 1810573) (lf 778260) (lf 1810573) (lf 1810573)) (node (lf 1621361843598311524) (lf 4026990612) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 96218878664843) (lf 7600923344060025405484) (lf 96218878664843) (lf 96218878664843)) (node (lf 1098999269854716114) (lf 14966997074) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8255332435) (lf 129754318340146) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1062964968028889170) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950943320) (lf 1062977062656868408) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 963875884313002048) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 122606687084582) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (lf 115457138689183988937637950)) (node (node (lf 8191210140627507527822) (lf 9150593946049359642640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165199) (lf 129757338238996) (lf 13893165199) (lf 13893165199)) (node (lf 15906726059) (lf 1098997064119549972) (lf 15906726059) (lf 15906726059)) (lf 3195157))) (node (node (node (lf 882795696314450053) (lf 3391835) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 24741897609229) (lf 9298113870836938735660) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211661586583) (lf 1004411580500721714) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 14764703804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 11745239183) (lf 11745239183)) (node (lf 171531867521081) (lf 8855365002464456196160) (lf 171531867521081) (lf 171531867521081)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315186392) (lf 8117513256112264724548) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 1099000913752653832) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 2105473)) (node (node (lf 15100813457) (lf 7084387479601361141788) (lf 15100813457) (lf 15100813457)) (node (lf 102157552558725185994768402) (lf 909817291058266148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429788191944845590572) (lf 134151425392676) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 129753983303820) (lf 113261375242286) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709622509781) (lf 909834883244310596) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641205973) (lf 118760812511306) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 981879287706239020) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 119860995244116) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 9002749773083725561864) (lf 778319) (lf 778319)) (lf 16846119099)) (node (node (lf 85837127537679366701088780) (lf 1135024764781297750) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698504331) (lf 945832893937762316) (lf 14698504331) (lf 14698504331)) (node (lf 6912794663) (lf 11006148628) (lf 6912794663) (lf 6912794663)) (lf 17249018081)) (node (node (lf 1417381) (lf 131951865233436) (lf 1417381) (lf 1417381)) (node (lf 1744981) (lf 1004400584578973734) (lf 1744981) (lf 1744981)) (node (lf 7584210991) (lf 9003056033251550101540) (lf 7584210991) (lf 7584210991)) (lf 3162419)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 11141415048) (lf 9150368781461153497132) (lf 11141415048) (lf 11141415048)) (node (lf 64327135043605) (lf 12819251250) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 129753781469226) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 113261912113206) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 1099000917913403462) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 7969876243231931924530) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243039678521843716) (lf 981891933365026870) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12953567392) (lf 8043735292514105196622) (lf 12953567392) (lf 12953567392)) (node (lf 827459) (lf 8117477194329896861704) (lf 827459) (lf 827459)) (lf 1153060609606975708)) (node (node (lf 1319063) (lf 8265006115321614434320) (lf 1319063) (lf 1319063)) (node (lf 15906611341) (lf 107758515421204) (lf 15906611341) (lf 15906611341)) (node (lf 136905372803301) (lf 134148203675668) (lf 136905372803301) (lf 136905372803301)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498123) (lf 9150449846254446313516) (lf 129204227498123) (lf 129204227498123)) (node (lf 1761367) (lf 14765514844) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 13556596792) (lf 16846332147) (lf 16846332147))) (node (node (lf 11610988677) (lf 3383707) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 131953878499386) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 990910671653404760) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955257345633878072) (lf 1098986069003108412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10738647176) (lf 14362001443) (lf 10738647176) (lf 10738647176)) (node (lf 1459221259480481796) (lf 12818907144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (lf 2105567)) (node (node (lf 6509830173) (lf 8264916049926136627228) (lf 6509830173) (lf 6509830173)) (node (lf 1695889) (lf 860280998322323492) (lf 1695889) (lf 1695889)) (node (lf 16846250155) (lf 8117333094534983532580) (lf 16846250155) (lf 16846250155)) (lf 3326229))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 9298167914032467279916) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061571222) (lf 122608834625592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724918087124272316500) (lf 111063828348996) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665770) (lf 9150593972437638709312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 738665108095533064) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 9003002007648207601732) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 1004392886252634124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 990868890009927692) (lf 16443580645) (lf 16443580645)) (lf 8658067521)) (node (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 133605092925651) (lf 1004418176631062564) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104127639725) (lf 990882084149493796) (lf 139104127639725) (lf 139104127639725)) (lf 3227943))) (node (node (node (lf 145136608681988) (lf 3211625) (lf 145136608681988) (lf 145136608681988)) (node (lf 11142112669538808283150) (lf 123156980039726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101272279) (lf 972885284470063172) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 134153975529546) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570224147) (lf 1135001675037114412) (lf 5570224147) (lf 5570224147)) (node (lf 35738221912093) (lf 138552693194836) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 9127264264) (lf 1827023) (lf 1827023)) (lf 68727732019261)) (node (node (lf 85837127663781805736230924) (lf 1117024662070427760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058124478159274122) (lf 1004423672578670604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 11140382740) (lf 15638257831) (lf 15638257831)) (lf 17248821441)) (node (node (lf 1368103) (lf 8265069172313467502620) (lf 1368103) (lf 1368103)) (node (lf 48933972369429) (lf 1004411579695415334) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449927727) (lf 118758396592166) (lf 7449927727) (lf 7449927727)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 8265123215508996046876) (lf 12282355879) (lf 12282355879)) (node (lf 46734814781461) (lf 1004423674323501094) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 990883183661121574) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 3260781) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 8043708253324154880046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1117015867454570708) (lf 1044942878508122180) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8121147479) (lf 134154512400466) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 138552827412566) (lf 516155) (lf 516155)) (node (lf 12986944728738600517664) (lf 120955406614536) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 68726792364093)) (node (node (lf 120956816408716) (lf 6715389541134645952528) (lf 120956816408716) (lf 120956816408716)) (node (lf 15906463941) (lf 1099000914021089292) (lf 15906463941) (lf 15906463941)) (node (lf 15503777959) (lf 13556596756) (lf 15503777959) (lf 15503777959)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8264961094718503436332) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 13154115652) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248952553) (lf 11945836594) (lf 17248952553) (lf 17248952553))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 138550679928886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1044946171204460618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440295481) (lf 990900775847247928) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 963872585778118714) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 8265123242996786741326) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8707854069482969071624) (lf 1892581) (lf 1892581)) (lf 1056887)) (node (node (lf 1269903) (lf 131951059927056) (lf 1269903) (lf 1269903)) (node (lf 12322848423038629232654) (lf 115455096930324) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1925227) (lf 972885277557686292) (lf 1925227) (lf 1925227)) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3293523) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215052822) (lf 15839256684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 15838576696) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220161190) (lf 116561118134336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890978005) (lf 1044956066809110620) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283609) (lf 1044946171204288572) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14496825480) (lf 16107044899) (lf 14496825480) (lf 14496825480)) (node (lf 1630279) (lf 891817738707189768) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9395732492) (lf 7315726437) (lf 7315726437)) (lf 2056383)) (node (node (lf 10805813393) (lf 7600842270470639566876) (lf 10805813393) (lf 10805813393)) (node (lf 16175079569) (lf 882810541331480612) (lf 16175079569) (lf 16175079569)) (node (lf 62129722712109) (lf 108862657576996) (lf 62129722712109) (lf 62129722712109)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 102266258800686) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 107758515421244) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114419) (lf 129755526299716) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224988445433233416) (lf 1134996726765027356) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855786745484361882) (lf 117661569302606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053717661) (lf 90169080578056) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 9003002015344788996178) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1008922877850550356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 9396019212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676901) (lf 7748524300655548481548) (lf 15906676901) (lf 15906676901)) (lf 8657969217)) (node (node (lf 1466531) (lf 9150449837458353291292) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 1044925280483532836) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980484325) (lf 8117459195324550135844) (lf 16980484325) (lf 16980484325)) (lf 3309867)))) (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 9298275991627431346204) (lf 15503646887) (lf 15503646887)) (node (lf 51133264076821) (lf 1099000915765919782) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 11408965674) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 9298276001523035996206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398212635) (lf 1098986074036666436) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 134154915053656) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 837769597188259894) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 7305712368694143107080) (lf 15101305049) (lf 15101305049)) (lf 139105067245805)) (node (node (lf 270351) (lf 9150359758868735950864) (lf 270351) (lf 270351)) (node (lf 1941701) (lf 91265840758804) (lf 1941701) (lf 1941701)) (node (lf 66528037642341) (lf 15570108436) (lf 66528037642341) (lf 66528037642341)) (lf 3318163))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150422824656682041388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704738771141) (lf 13557555274) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679251) (lf 118759201898546) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3187075) (lf 10537246859) (lf 10537246859)) (node (lf 1999026) (lf 9150666024534118629430) (lf 1999026) (lf 1999026)) (node (lf 68725987057755) (lf 1004421478253002834) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 1062968266563715128) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 12885426211) (lf 1761431) (lf 1761431)) (node (lf 1614019) (lf 9150666042126304673878) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9395404812) (lf 1876131) (lf 1876131)) (lf 1007727)) (node (node (lf 1564823) (lf 8855364976076177129488) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 120952655151124) (lf 16040714443) (lf 16040714443)) (node (lf 7181262891) (lf 972892974139195412) (lf 7181262891) (lf 7181262891)) (lf 3490065))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 7822347323339725979692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415303) (lf 16376389748) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 13556596796) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 13087408144) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023607) (lf 131954281152576) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 1099008066416705644) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 1099005860212703292) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 16912449571) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 990866691188293640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852630117) (lf 115458116829196) (lf 7852630117) (lf 7852630117)) (lf 1958111)) (node (node (lf 1581217) (lf 7084369465202851627036) (lf 1581217) (lf 1581217)) (node (lf 50033618214931) (lf 891802892548751396) (lf 50033618214931) (lf 50033618214931)) (node (lf 13429788193594314408036) (lf 120957285662756) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 95119165653132) (lf 8855301942174068244526) (lf 95119165653132) (lf 95119165653132)) (node (lf 1549291054346977364) (lf 122610311200828) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104933028069) (lf 127556637229126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 13087637548) (lf 9731956873) (lf 9731956873)) (node (lf 9224227823600260169882) (lf 136353267253326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 8117306057544056471560) (lf 794719) (lf 794719)) (lf 16846315707)) (node (node (lf 51131384569877) (lf 981902379597906006) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772278987) (lf 882782499154460684) (lf 15772278987) (lf 15772278987)) (node (lf 1892455) (lf 9002956940865608237068) (lf 1892455) (lf 1892455)) (lf 17249050849)) (node (node (lf 10773348923200854310916) (lf 117658213859356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929188018558074372242) (lf 1099000915631702052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 8117540260117842952228) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 15637733541) (lf 95669054717996) (lf 15637733541) (lf 15637733541)) (node (lf 64327672045637) (lf 882798991828877354) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395039200723052) (lf 115460130095146) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 9297996782744185028662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 129757942218856) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678521843730) (lf 13087719478) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 8560090965708674318344) (lf 843877) (lf 843877)) (lf 139104664527069)) (node (node (lf 778263) (lf 102264245534736) (lf 778263) (lf 778263)) (node (lf 1941645) (lf 1826836) (lf 1941645) (lf 1941645)) (node (lf 136905372803303) (lf 107756703383572) (lf 136905372803303) (lf 136905372803303)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 7822284272944942678060) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098997070630109380) (lf 14497079384) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7718199347) (lf 134152364916786) (lf 7718199347) (lf 7718199347))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 31339772796967) (lf 9150449853951027707962) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1062972121699680338) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950812216) (lf 1099008059235991608) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 13826023502) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 860264503768612872) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 7748371178268217606156) (lf 1892515) (lf 1892515)) (lf 2105595)) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 134155384815636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 1098999263142838292) (lf 16040943819) (lf 16040943819)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 8265123224305089069100) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804116066455) (lf 1004418177570586674) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300565) (lf 15570108476) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 9150512907644345892928) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 7748263089678137262088) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410180968664) (lf 9002956971651933814852) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10537361547) (lf 954876383787122766) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 76972189450252) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 129751768203276) (lf 7852564517) (lf 7852564517)) (lf 8658067577)) (node (node (lf 15101075617) (lf 102265050841116) (lf 15101075617) (lf 15101075617)) (node (lf 102158438002440724053245970) (lf 1004413778584485924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314358828) (lf 7305712384087305895972) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3326245))) (node (node (node (lf 1188959098322862084) (lf 3309923) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062944631225090188) (lf 116559910174766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 945863686705791044) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114405) (lf 120959835799626) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 981891932693938220) (lf 1543675923) (lf 1543675923)) (node (lf 33539064438813) (lf 123159530176596) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 8117315064743311228936) (lf 1843423) (lf 1843423)) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736280084) (lf 1008926176385433690) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772246155) (lf 1004418175020449804) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 882795691481792532) (lf 16040927463) (lf 16040927463)) (lf 17249018049)) (node (node (lf 11611185285) (lf 136349911810076) (lf 11611185285) (lf 11611185285)) (node (lf 51133264076883) (lf 122606687027238) (lf 51133264076883) (lf 51133264076883)) (node (lf 7449960527) (lf 9003074047650059616292) (lf 7449960527) (lf 7449960527)) (lf 3195187)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 15570616484) (lf 9297942734051098345516) (lf 15570616484) (lf 15570616484)) (node (lf 121510599237843) (lf 1564728) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194345) (lf 134151828045866) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855771) (lf 945866978798223434) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577781943) (lf 120952453562424) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 8265096221399022469198) (lf 140750441922720) (lf 140750441922720)) (node (lf 876647) (lf 8117513223126915891208) (lf 876647) (lf 876647)) (lf 1153060609606910172)) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 1062970471896088716) (lf 122608700391444) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175145189) (lf 107756703416340) (lf 16175145189) (lf 16175145189)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 9298023798844391161900) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 14764728412) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 14093533240) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611119757) (lf 3408255) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123407757334) (lf 136351925076026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004423677678944344) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775554793) (lf 909835981346619452) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118757994446984) (lf 14362894422) (lf 118757994446984) (lf 118757994446984)) (node (lf 11953940565910645915652) (lf 9127583752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 7748380185467472363532) (lf 1990851) (lf 1990851)) (lf 2105535)) (node (node (lf 4362346513) (lf 9150359765465805717532) (lf 4362346513) (lf 4362346513)) (node (lf 16175079631) (lf 12819136548) (lf 16175079631) (lf 16175079631)) (node (lf 15772246187) (lf 97867541135396) (lf 15772246187) (lf 15772246187)) (lf 3391773))) (node (node (node (lf 4764917767) (lf 3342685) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 6863008546213539004462) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061472918) (lf 120952655151160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781798484) (lf 115461874925636) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 954852741669879836) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665754) (lf 9298167925027583557696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 9126969352) (lf 15101304989) (lf 15101304989)) (node (lf 8255332411) (lf 8707908145663846449220) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 1008919579315667022) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1004393985764278284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 1062926485121597452) (lf 15638241477) (lf 15638241477)) (lf 8658034801)) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 118211795902611) (lf 972867685841567780) (lf 118211795902611) (lf 118211795902611)) (node (lf 15906726061) (lf 7748515306650433257508) (lf 15906726061) (lf 15906726061)) (lf 3309863))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594852390) (lf 131953073193006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16711885015) (lf 972885278027612228) (lf 16711885015) (lf 16711885015)) (node (lf 16980549845) (lf 118761349382226) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422773267) (lf 878301994572759086) (lf 3422773267) (lf 3422773267)) (node (lf 68723839311917) (lf 119861129461846) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 9127297032) (lf 1843297) (lf 1843297)) (lf 70926889492573)) (node (node (lf 87971467575436) (lf 6420169578360718196752) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663173) (lf 1044912086343999500) (lf 1663173) (lf 1663173)) (node (lf 16040911047) (lf 11408850964) (lf 16040911047) (lf 16040911047)) (lf 9482761497348356702400)) (node (node (lf 56628540137479) (lf 8043735265026314502172) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995625029) (lf 1004413778718703654) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449731119) (lf 120957419880486) (lf 7449731119) (lf 7449731119)) (lf 3178809))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 11745419399) (lf 9298140883638609985564) (lf 11745419399) (lf 11745419399)) (node (lf 64327135158293) (lf 1044926379995160614) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040943823) (lf 1044926379994873894) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3309933) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 9150512897748741242926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 1044942872669577284) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 120960775323736) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 954870335063883822) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 123159932829786) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 127552476479496) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 114852675792889672658419804)) (node (node (lf 120957017759884) (lf 7084324422609508073488) (lf 120957017759884) (lf 120957017759884)) (node (lf 13624713357) (lf 105014366601236) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266164902) (lf 14093533204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 7084387488397454164012) (lf 32438747504683) (lf 32438747504683)) (node (lf 134704470319301) (lf 14966882372) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731837160) (lf 11945869362) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997285959254020) (lf 3473785) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16443138213) (lf 7896134305132256542774) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440164409) (lf 1062960569982206008) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1237139) (lf 981886984287633466) (lf 1237139) (lf 1237139)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9003001974662858768392) (lf 1925349) (lf 1925349)) (lf 1056879)) (node (node (lf 1564827) (lf 136349106503696) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 122609640030228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255283307) (lf 990899676335603732) (lf 8255283307) (lf 8255283307)) (lf 3375377))) (node (node (node (lf 9463472261) (lf 3342675) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810658) (lf 131952938975276) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441748167) (lf 15838576735) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315699) (lf 16375513144) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 116561319460899) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161174) (lf 117660629778496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305051) (lf 1062970465587028060) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 1098993765584617532) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 1004411577682149384) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349)) (lf 2023663)) (node (node (lf 12953329821) (lf 8855220867485170778140) (lf 12953329821) (lf 12953329821)) (node (lf 131956429406352) (lf 882795693293994020) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727060930661) (lf 111061680865316) (lf 68727060930661) (lf 68727060930661)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 7600896323561772761134) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769431) (lf 111057050353724) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664576213) (lf 134153572876356) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1224996691971784716) (lf 819749701120606252) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078634) (lf 119860592590926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353181) (lf 7305649318299359805448) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 8707854113463434182744) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1080980471888609364) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 76972189777932) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443547845) (lf 9002920912068589207564) (lf 16443547845) (lf 16443547845)) (lf 8657838145)) (node (node (lf 1351717) (lf 9298023790048298139676) (lf 1351717) (lf 1351717)) (node (lf 120410953375891) (lf 1062954526426628132) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104127590573) (lf 9002902910864219226148) (lf 139104127590573) (lf 139104127590573)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 6715398563727063498796) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610181) (lf 12819185706) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040714415) (lf 11408998442) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7084387493895012302902) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1099000917779185732) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130803) (lf 127558113624156) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509573) (lf 12214255651) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564855) (lf 131956428636256) (lf 1564855) (lf 1564855)) (node (lf 17248821465) (lf 7748434226463977652232) (lf 17248821465) (lf 17248821465)) (lf 139105067245789)) (node (node (lf 221207) (lf 95667175669776) (lf 221207) (lf 221207)) (node (lf 1613965) (lf 122606686879764) (lf 1613965) (lf 1613965)) (node (lf 13282196226605860044900) (lf 15838576660) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9297996777246626889772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134705007206597) (lf 13556768842) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 120958225186866) (lf 7852679219) (lf 7852679219))) (node (node (lf 11610988683) (lf 3219847) (lf 11610988683) (lf 11610988683)) (node (lf 16376021156) (lf 105565599039546) (lf 16376021156) (lf 16376021156)) (node (lf 53332555816989) (lf 990907373118521426) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 1062970465587003448) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 9298167939321234718810) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 76969572204556) (lf 1925351) (lf 1925351)) (lf 1007711)) (node (node (lf 1826967) (lf 9150512881256066826256) (lf 1826967) (lf 1826967)) (node (lf 13893197967) (lf 127550328922132) (lf 13893197967) (lf 13893197967)) (node (lf 16040960235) (lf 990907372917112852) (lf 16040960235) (lf 16040960235)) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8265069181109560524844) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 122607492333618) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867123) (lf 14093533244) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 5301985295) (lf 5301985295)) (node (lf 171528109367350) (lf 136352327729216) (lf 171528109367350) (lf 171528109367350)) (node (lf 121510733455517) (lf 630578715964833800) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284696) (lf 7969885260326791331908) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3959644179) (lf 16912769148) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504384708614) (lf 1044909887320743944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 118756651761676) (lf 7315693637) (lf 7315693637)) (lf 1958079)) (node (node (lf 1843361) (lf 100066027552796) (lf 1843361) (lf 1843361)) (node (lf 63228026183699) (lf 1004411579561197604) (lf 63228026183699) (lf 63228026183699)) (node (lf 13429734148749317144620) (lf 127554355527716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 129753983303844) (lf 9150449847353957941294) (lf 129753983303844) (lf 129753983303844)) (node (lf 1549304248486510676) (lf 891820484734795844) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 139104933028053) (lf 129755660517446) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731940489) (lf 954857689941966892) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026797) (lf 138552290541646) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 8560027915313891016712) (lf 778331) (lf 778331)) (lf 16846250203)) (node (node (lf 51131384569869) (lf 1080981569252753494) (lf 51131384569869) (lf 51131384569869)) (node (lf 13893197963) (lf 909804096918732812) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 8707854071681992327180) (lf 7047274567) (lf 7047274567)) (lf 17249050817)) (node (node (lf 1315106069256880132) (lf 119857237147676) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 12819152934) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1957999) (lf 8707854084876131860516) (lf 1957999) (lf 1957999)) (lf 3506479)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 7600842279266732589100) (lf 15637733513) (lf 15637733513)) (node (lf 51132995510293) (lf 1062942977796333610) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657395039200723048) (lf 120957688315946) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 3391859) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 105565330604086) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139035) (lf 1044943972181205062) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880279) (lf 134155988795496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243039678052057092) (lf 927848737836482614) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11806492703664705601568) (lf 138554572243056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 8117459179931387346952) (lf 876645) (lf 876645)) (lf 9445872513900345131228)) (node (node (lf 86441664369572614215221262) (lf 105562780467216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832672909) (lf 6375833620) (lf 14832672909) (lf 14832672909)) (node (lf 16175145191) (lf 120952453529620) (lf 16175145191) (lf 16175145191)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 8265006130714777223212) (lf 102815948431499) (lf 102815948431499)) (node (lf 1098999269653364932) (lf 14496292952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395719213236274) (lf 491576) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796951) (lf 9298023806540972556346) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057749) (lf 1098993770618060882) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643491687329514818043960) (lf 945863679390810172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563860617) (lf 14228414548) (lf 14563860617) (lf 14563860617)) (node (lf 1459221260487139394) (lf 74773166194696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990891) (lf 8117306059743079727116) (lf 1990891) (lf 1990891)) (lf 2105591)) (node (node (lf 2214830097) (lf 7822194192156302082076) (lf 2214830097) (lf 2214830097)) (node (lf 1843407) (lf 747687704472633380) (lf 1843407) (lf 1843407)) (node (lf 16040943787) (lf 91270471270436) (lf 16040943787) (lf 16040943787)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 33538124898317) (lf 9298140892434703007788) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798002144061571270) (lf 1062972119552196658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187077582389332) (lf 15838576700) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 837759151358033948) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 9298113881832055013440) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 8117197971152999383048) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 8560262135479863541828) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 963883580894396494) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 122604941901836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778560549) (lf 134149814779916) (lf 6778560549) (lf 6778560549)) (lf 8658067569)) (node (node (lf 303139) (lf 7822257242551085383708) (lf 303139) (lf 303139)) (node (lf 102158438020455122562727954) (lf 945860936114782244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104396091627) (lf 8560090981101837107236) (lf 139104396091627) (lf 139104396091627)) (lf 3162407))) (node (node (node (lf 145136138895364) (lf 3342691) (lf 145136138895364) (lf 145136138895364)) (node (lf 129753983254668) (lf 117659421818926) (lf 129753983254668) (lf 129753983254668)) (node (lf 14564384981) (lf 945863680263340100) (lf 14564384981) (lf 14564384981)) (node (lf 16712114389) (lf 127556905664586) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422724115) (lf 1008900885470511148) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860077) (lf 131955623329876) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 93467615510536) (lf 1827035) (lf 1827035)) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 1080987068958376032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 1004421473555382284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 945846087204503572) (lf 16577798375) (lf 16577798375)) (lf 17248952545)) (node (node (lf 1351813) (lf 138548935098396) (lf 1351813) (lf 1351813)) (node (lf 48933972369477) (lf 882796792805621798) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449960495) (lf 11140530214) (lf 7449960495) (lf 7449960495)) (lf 3277107)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 127554490237064) (lf 6863008545114027376684) (lf 127554490237064) (lf 127554490237064)) (node (lf 119311307530437) (lf 1826872) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347177) (lf 7969885246033140170794) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 3342709) (lf 1155085) (lf 1155085)) (node (lf 16308986035) (lf 119858981978166) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 972888576562495562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 972885277557686328) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 140750441922720) (lf 9298113889528636407886) (lf 140750441922720) (lf 140750441922720)) (node (lf 942183) (lf 8707809033486695284744) (lf 942183) (lf 942183)) (lf 1139548161054703836)) (node (node (lf 1564833) (lf 116557896908816) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 108858027065364) (lf 1695823) (lf 1695823)) (node (lf 16712016101) (lf 115454224334868) (lf 16712016101) (lf 16712016101)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3162451) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 116559775957036) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426915254343) (lf 14967079004) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 14496235576) (lf 16443662515) (lf 16443662515))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492374438441861204) (lf 1044953867785855064) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905775554777) (lf 990900775847247932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14496825494) (lf 14631067738) (lf 14496825494) (lf 14496825494)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 93467883945996) (lf 1990819) (lf 1990819)) (lf 2056439)) (node (node (lf 6509830161) (lf 9297933718055750565916) (lf 6509830161) (lf 6509830161)) (node (lf 1974497) (lf 11006631972) (lf 1974497) (lf 1974497)) (node (lf 9224444023324234301610) (lf 11006312484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 100067235512366) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 129749620613176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250566740) (lf 118760409858116) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7600842263877932630150) (lf 963859940924637212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 9298239982621621616704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 945830694041583624) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 9003074065242245660740) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627467) (lf 963886879429279828) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 860280996711710732) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 990868890009960460) (lf 15638241445) (lf 15638241445)) (lf 8658034785)) (node (node (lf 1351843) (lf 105563585773596) (lf 1351843) (lf 1351843)) (node (lf 133605361361107) (lf 1004421475165995044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980517101) (lf 8560172045895129923620) (lf 16980517101) (lf 16980517101)) (lf 3326247))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594852366) (lf 136351119769646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101272277) (lf 1004421477313478724) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 120960372670546) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570453523) (lf 11677319203) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 123159664394326) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313305) (lf 107761266884616) (lf 70925010313305) (lf 70925010313305)) (lf 68727329366109)) (node (node (lf 990879889489084556) (lf 85771570872336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1810635) (lf 1062954524816015372) (lf 1810635) (lf 1810635)) (node (lf 16040911015) (lf 458772) (lf 16040911015) (lf 16040911015)) (lf 3162371)) (node (node (lf 10847144912193109418018) (lf 8265096193911231774748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327672045651) (lf 1004418176765280294) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194347) (lf 129753513033766) (lf 16175194347) (lf 16175194347)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p25928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13e422f445d89f2117222dc4f908b50b0e18782c2858f0c3c16342a583ca0a92126c1e304990d66197835886ab0cbc1aa4357865e0d5a1f7c33307dd115e27c845688b313e422c431b86160c6a289c4f50a25129e27b84a6894713dc25144a189ee1282252c4f709490d76197835c8b070ccc2c14fa783c63e9a7f8c1c71f093cde27c8f369e830c3c7a04fef80860cf27f6c7bb06793fae77f813e8ff722943fd4fe98c0a189a7f3c15702f93f9632d8fe3867a3f86411889c9fbf03dc4f24fdd838e0c7a7edc7b911390d76038858506b93f6606c80d5005d0cf6192833c9faf0c3c34a812b058d3f5627687670a0d36966c58e5302d235421fccda507f2104c2078da29b5b0bc47e84da59b5a101c2018da49b5b36b420d8ed087db0ccc1f64fd385f63f4625c8ab49f9f052c0ba4ed3880e3b4a0c5c75f09e23f341e5885110a622ec45a886110921a240c584428f8720643e14ab583822ad27e6c1510dc20f2c2484fcb8dd20b9a7b5cf6b02e5142e276850a8687012c1a14fc989f213d42424fc78c0217fc2a04fc5861e04ac1614fc390ca228e45288a29dcb13b40dd84b90a0d3b6e6da8edb080a3b927e0c7370e7e1c5a4f2c3250086045c3dd833c87db19241f649db86660cb421a49bd945a27944ed82ef13793b1e0aa80ab02f93aee3b585e10e3136866d08ec7080a3aea7dfce671b22101474243ed82120fb255ac4ed0ece141c7b38ef8945b2ad451d82f114590ba618682e890ef06640d1813a8fcf16ac0428523045a21dc40587e69f7b06840d7813a9f773edc0e181a303013ee60af82ea8b0713dc27c83e88aff160c2bf8750852b077414a4fb7838604ea55ac2f505f62ad27dac2631a653ece37482e89bd3105c2028de8830f1dac0c34fb186660fb27d7c56f00b6164c03b887d0f33217c3cc4fad82560b227d5c32f0af20d6218ec30b039a0c720e2c0c70501060e0e284e703050bae18682ea9f530c3437482ea8307055c0c14fa78b7a026c125428b86220a2a7d2c30b038e0c6a7d1cd3f1a8a09646aa4fa18a92164a7cfc2871f3b1834304854088df10f42374339864a0ce27cdc1db010a08ba7ccc54906793e5e792879c9f2b1cfc39a86d29f271d5c3844f91825a116a78bc3290b5a3c5c7c64f8f807e0cfa7c6c1db011208ba19fc54f067d208e42f88229f1706640d181428fd303e402084071e721f8e79781168f73217c3dc47db864a05ac79e8f610f7720943d5c80b0f751a262348506828f06fc3b184ed0be60c2406382d510c2219c45d88910f8a1fa445c87ab111e3e1c14080e701d2185430b82250ae2016404280330b56151411787e50fc6217c450878b10e21f6c00885230406047c34481970e66051c36b82ea9f131dec0ea831e9f0f17cc18480c704fd3e163b7831e862f1d6418181c105fa0c5a7c1c5f30b9618527c0c75b06293dfe27687630a113df6192854f06753c8e2a68f229dbf3db43b487508fe722b43f94145828a15542a88ede828b37842a68de2828305040cd81449ef704241f84f798f2a20727b2c3031ec93dde01c833a9eeb20347b9c8bb0fd13dc643187bd916a1ef27b7c12d02853db637286e30a810c86185877506413dae0c880e69ed313b40e08f650a123d9e40a886990d621a27b2c1c106313d8e18686f1030f17fc3a84185830a06640c34f4f8a463d3c2e94f61883603dc08c41ef8a9607ba7afc57300be0d3a7aec7cd0f2b22bc3ca46d58dd21d42368c6d50e6e1b427adc76b0e2d3d6644187ce9eaf075c0f74f558dfe174a7a9c78110353d46295852506b13d3e44088ad10dd3d3637f84190cb907c60eb803d03e13d2e2d485ce9e93073409f4f47838604fa7a2c81f1107228444147018e0219727a1c8810b9d1e263c4889b0cb907c613081f09e831a7c09a82c6905f20bc456881a9e7f20bc45687ca9e7b154c021841b067d3cee20380f902313ce62aa81f09e6f1a7c09a845a9e6b06ec0cb85070f8a22ec4304f33865618b407c83d69e630464797c7d10f6f222c3db4f2d8d7a1b0c3a84f2b833a066c145874705913ca6302828a9e3f023c05f45d58b461b0436487508ba3175428b85d09e3b16a42e948798fe622b444c47d78b2621e43eb47df8fbe3c72144c31105111c8627d860f07691c7e38f87350e413c6e037802e800f001c0018f1a9e2304ac09d47df871e3c7a3c8c7910fbd20b642f882c8fc33c443f04f279132209e456882e8f031e044134879915a21e2792c8ad0fc13c8e38085d29e4304b40d948038f22200a421c789108521ee2c987838f0621ea78fc039006a360a78ec033006a34b23fbc7890fed20a63c188289e3716a41b24f199066228442047d98fb222bc3fa4f1786ca1e343f24f158ba63c4e4178f11915a2202787c7570c2d20de45787d8850b0c44142478d8f1a20da786c8ad0fad1ff63eb88ad0ff93c2e19683429e1322843f14f0781d63c164338f0391221eaa780c133025e00ba77fc129024e00ba18fc30b063d3bf6373815909453bee06380e89df30c0c18b4ef79a7e098470d4ef59a66374412d8db89de709846ab46578a8e1aac32b4ef1833a06940c141ed83ae07b2036c06900da06ca777c32508220ce2695ceef1de200cc01b8d2a9de33bbc66d803d199d3bbe01a803b00823342776c26304b234fa775c25904be36e2774c1c10629) (q (ReplayFast.packedGroup 6 0x4ac09f50a183824042818c249048a16f481842a1846e0a8284fc84b10c942764298862a1373be40bb87c11029426606480e6a0d7413c19e5069a0d608c418f8199033a41a2150c2a1005d1e1e3fb8786a0cb052c832509782a60554017506585f241927c2c1d11f0942162f980c710c2219c7b98f03111e3e1c84280e6a12b1cdc39f871ca1271e9444450918eda1ba438e508f8d2e1d42846c5fd074d422e37682e92113190c3a841c7838e1de418f50878bfa09fa842c25b0c293fd67fa839ca1071e343e35081807e029a83fc5bb049941f637882eaa0f71cfc22d50798dce132438e5077818e17cc3d75075846240cc0d28fa8a0e70bfc3ad8ef88bf70be42fd5071818e039a837c4bb0eb21422836c76f063941ae11887350e720bac0d29032a0d340cc833c74105d5419636d82dea0c716cc12350618ace3c2a790c4f91e41417e3ad8ef90e16226c4074f6f88f63dba82ec6e720b705648125005a00a185282cc0b902fd415e052904aa0ab155c829c045066e41467ab904f8faa2092826cf050a15412e063822701ce3e1c824cf730f4d411e04080f1839603c4822c1ab0275410e0e78512a0833c04164503f819e0ea281ec4bb0d15404e37984a68d1706ec0528ff32026219c0c88f0301cd17ee36d814b060a12ec3ac81bb09da218443188050f7a226c16f82dd02ea05dc38587090fce02142d5862f01ee173c4408f250fe61f2411682950d1617ec43840f18102072c078503b82560b1a806c5f1201940e606390379df2406407350358dda056c15182eca06708c4144503182c612923dfc1770f7e039a817c2a1058540b61b584a09f3f3e7c284502ba0323be2814c1590949409e0a684b50db2124a812c36b0949408e2a8826103e23d642e950138376404a801c1c302fd230e1b7809c911b1b6c46185f3044e22347b98805200609fa810c36b203f058c37984a48c331d1c22e46138c321c9c309501d8372406e3b28ef8a0331eb440a50178ece3be280ac5e50cf21c5a809cff31ee33dc40bb50118ece3be4807cf670a11403606483a6a017223c30b50099fc2197a803c817112940167fe850aa007064416f5001829a1b641e584909fff14247fec86911253fee30282889ff3183c1444ff7839e3f9623f85129f9b17f41404fb587f23efa3dfcf030f7d3eb642188209f3f1c2c7ccc89b10c53e0e7f98f819e0a03a2031c06100c606ca7bbc78b0f8d3c1e7838ff29ed3065c43a47af81ce18543d788949ec3154c7f24f55815a00ba7a6c0c901d13ce66e185531ba53cd62018d8299ef334c684825b19ed3cae30282869e2f202443647e78e1215343854147861a051a0edc1db0fcd3bbe2768f3483171a140c54ee9861e3eb2462c3111f3d1a263af868891871d5c7c148c18a9a3d3245fc54d1ea922f61818f68917713bc7e648b580723e620c3c6e5030d22ce0448f16915f097c7da41c586120712456c3031f011fa60eb87e8867f0c9419f48a5864a3dda3edc0430fb522860cf8f2a9123010479c41ef83ae07ba435c0431ec107a60eb81e886330c0c18c427f861209fa117c1db045d08b60ed822c86d30ca41b4485f837a3bea284c4ed0a110d261938348869f0c9c1a742bd860e0af2101c1d9040507fe0ec81fe84030764100428186120a0213dc30904f50d961948364857f0c1c15f42db860a0b6a13ec30904f907ae0eb81ea90ab0c0c774431586060c5219dc325067520660218eee866f0c9419b43d586560f521a5c32706950d36193834c86a30c9c1a843d186560f421e9c32b07a5124e2778492874f13cc1d347c590321f1240bc819102d202640c88088fe320643f847af90321eba0cbc86b032d1f0643587c0907b21ac41e480b90d621523d6c86b0f59004640580108fab202c3ea47a590161e923cdc80b0f351e2e42f878a8f47217c3d1484590be2112447c891111d1fb644887ec909722944254637916a18da44dc8b51165214e45a8852900f22d44034871917621c23c7c8bb0f1d214645d8850907722ec41d480591762012445c88b1135216e445885a909f222c42748019116200242cc8a110b120ce45088328f3f22843cf484d915e21323ffc8af0ffd1f2645687c88eff22b43bf483f915a20fa399c8c10e6522e64628732912f22f4399487591861cca439c8bf0e6521c645c87328c6f225c31b452390e6148a437c8710a451f2643785228f8f21d429141978f8e065a3e2c7c9032d1e3e3e2819680231e3c008478b8f1600423c3c78700211e163c280108eff1dfc0084ff587560dea16ec30505b90b7e18282de892313bc248444389e2110a222c4f108890e9627983a4875313cc1d4436386520d8a1b3c32906cd0d86194836087af0cac1eb450789da141a281c4ed0a05141627685049fab07047ea4fcb861a3f2a1a1c32d06853e4627c8f909f670c347d941838166060a7f9c1bf1efd3d963b38f649f1b16b47c64f7b8c923dea79ec3251e7907c62a881f09ea3019c7a84f5f864e3d7a794c3111e513bf626a8efc850f0c44143428d86220a321dac4fb076909160f182448493078c124424783c6091a24fc4f7093d0dee198837a858b0c3c16242c9861e0b22165c30f05950fa619983e885db0c3417642e7861a0b9a172c30d05c908460f082108497078c12543f186660fc21f5c33307d50d6e197835a88bf) (ReplayFast.packedGroup 6 0x1142ab8bd70fa6208c2ab804506752f5e0f6824f04a245146074bd18b56174a455c81711552f2e3b086b51156205c18c4bc58ec20c62517c2ff145d2eee2938b998a6e1a023c8c48907ad1c063c888248a8715e48b4426b8a8609ac5de451b8efe1ec2135cb9904d6146c8ab8c23172230c4610870122e222725ccc2a7189109ae1538c49184609ac6224b8784ca4512135c51b16c6455c1354b598086106c07c8a2d822e1edc4108f3c84d73074610826b0c9a0c3439e874b06162e446188043083618b407c918504321b3462086ab145a196c7ed81188a37146c2a98c228a37150c8ab830d061e2e64624863f054a0a9c0798bd7170e101402185490a9e146428d8b3503b20c34187863f054a007c1538be316b22f9c61a8bbb022e1ec441f83d508760e245e880890efe017c89e8bca97332f141538c8c8a87455c0f390530a8632142ab85550aa22dac63a8c8d191218fc61a8c631732304c0208cb704a2449c3e987b9022e0fcc20083fb190231ec38a86c70d01414e5c88c2322ae414c2028c30996f03cc65b517190463cf2380c4070c5a1c0287ac6ab0cb530d618683110b6645d245fc5ab117d2fbe043848906cd2d160f58b419eb2173a59acb45071e463c5a08b35230e152c0f687cb0fa61f3c41387a311062fbc5a08b45166a461c8c7854b16c60df41c58c2d18763c742d490f497df31141c68b4496832d1419a918717de45c45a08c34a2e32fbc1279171230e094c6074b45966a308c8c3918f0a960cec41287d5166a461c0f7918e966b461c022803d166a30d45a28c22986b2fbc1279171230e2d7c12a9198968b461c0228bef16830e641c3917f23312cd65f7918f230e00dc5a2803d008a00c42a5830f06222cd4032821103d614943e6878316c6464c61a8c22966b461c01b803d008a2d041c78b34a327308c1cc8c44986b15142c98c1d0d621aac61a91931891463e8c78c40a30f2fbc8c38bbca3332fbc127917118463114607839904a62d8a8cbc63d1f6146562ad9193885a3c2a8c8c0f9022d463e5f7821723094146828833aa31b1b1c2d14cb781f20c341879157054a18fc65b518b9ef20cf28c4c27704da16cc1265171861a0c3c188824722e209128c3c213230b06b40cf813a990b32142a5854917893216642855717c5460e0228f570f9a1e0c7d0518180b601da8bac08f049916463c18590968b45d418783110ada15bc1088065168945fe3a2830d0e9e0c3c188824f22fe14bc2df8211003a09128bfc30d0622093c12a8247181d45f62978210a2f720943ea81eea2f316f404d824ca2ef16b41b251618a8e45828a1c0f7228545863179160a2eb0c3c18891738b0a01c410851718a5e0074108516f8aa207b47ac8f1ca1eb021c87a80a6a2db155c022915ea2b7021c8ad516b8ade0d228b4c44722cf019c1ad5165811216b41b35163810e029a8b0c6a90826196a8afc1ed0fa64576411833aa2b71f4c3d180a6a2b318f43405157861a0c3c8aac1090c920a928a2c30d062245122b5c0510ad63c2a8a9c0511e154546186831120c5453e31780f7229e0b348a6514f852a1fe43dc8116a29b045c7ed865aa297424c0535149810a029a8a3c55d1e1545160478244a287045c79781eea283010408b8f2f1ead3e862b78fa0a27f111c89ec57906b544ee2b3842d068544e60f6865b226f222c3e851358ace0d0a899c55d068544c62f98614a25f0c1436d8870a25b1d9481bc1bd206d413e0228337209e07b2895c1e303c20a1a894c779063942263b885a10c4d191e32390888e171b6c3854233805e3f641195127808207a2892c289051608d41048540a247073c09685130e6e1172890c77f223f1ec408b508d819e423288ec7370e8e189a88dc1cd0635446601b855500ee3d767ae8f56a22f016401c80771ef20ce278dc1b321ee3c6a88ac1630de6128a7ccc7591f31444e3b986cea223406418c510f82960b7636d82dca21b136c3b685eb0e39442e3ac84ad0a1142660e48512864306fc84c41d183a20c82884c5570679441e780802f05320b1a882ceff0275440e25a84b316553dc67b88506a2031a1c15e50ff9a8609846df49b99372295c25789be937312b425d89b8a1fb372c74582611a9d43ee09a845e9de7374c7798e98a1f31a1435a50f7820e040c0d950f5896a0d9a879c30d02ae06ca878c47f1e15230e06b88c2a1df37046a282531c1d43b616f90e91df143ae16f90e9900e203a873c08f21c942b6856833aa1cb16cc1244f759eea09fa80bc1c1202d4176268905ca1c706f47c387651ee6203418c50e1819206dc86fd06f21bb3c1407350db808e02fa86cc3d908b5435e02c8202a193183c86442cb850a06ac16550d5817a05f2869c13508b94346096845c9f33141c7cc8708a19f03240638a869f3f1d647cf50cd9fb20a2a865c33306621282864c0dd0515431e0ab81809eab138c0d18129024e400c82c8f54a18b218428450c386e643060b084a49fd7050403f8feaa17f02943d750bd80e603a285dc31f21731cdc39c90b0a16f131c7f2423384660a2285ac14d092142ce1d483a70ade420c1b350b1840a0a2c0d582c8a15f1614038835a829f053c16e4ff984621f9606e8ff88f171e2c3f250ad8b2642ae3c1881ca1531bc411c82eaa1170c3484550a78b020d6a812c6e7204942963de8176a147))) (q (q (ReplayFast.packedGroup 6 0x2bf621e84f509f213dc57e84af15fd24ee0f791bf18651e461c781ee8d5f03e43c841ef972a309c2a4858300860cf441287d50d5e46b4153893b01f207bc5ed493b8b061b2e2a489e48d5f309c2c1854913ca03cc27580f901ee3152275c4f909ee18f41f8446f80823cc47ab40cb8196309c21691cc884745fc4ff40cb81962fec61940cb8a922e542c1804301f2321419e405d972a160c02e8bf90a92032a1d0c48920a62fba02ec3a117fe160c02e8c010746108c2168429181a30142a3862d071e2d741be838d17fa302c2d4800e8847473402e8c010e7613d427c87490b121b3424243a18b060174600848d17f215242468bf901972d4c4f2405d835e0684230805d17f22e541d0813c80bb2e54337854906ba2ccc19383a309ea13e427584fb0b060cf440d882510421e0441f87ab1116213c3658c0516a6108c5ff843d07a624ec5728aff069e032c02e811308de1abc0a681bb0f1e4312211c4f909ee0ccc7bd8c7108452d4e27c84f701f203dc5ff918717e51b2e337835d0a92160c19e88250f56206c3c083a309ea13e427b86cb15fa2bfc1a784af1697002c08946cb86ba15242c184f909ee10f45ff83331ef63f7c5f9466f80862e52211cbf322c230321d0c4610096160c39d84f509f206840d4874909ee16242118c0507422ff41c38b5d02fe05ac4f589ed13e227bc23384ad09fe27dc33786ca88470d74230873b09f21d242c48b4b0d962d4c57c8b03084610f45ff4b4b8ace10bc78543a186ba2ccc27c81a1035230141d08c0d0ace2d2c8af8b5d02fe2ffc0b5843d13d90e86230873b0e92162432686a90d960e825a5c38717fa13e427b83970ace30148af8b4b17fd2d4e60686a918012d2e21e848915f9160e5a580410a9641441f98bc9231e2d2c020854b0b0613d427c8c7907f631fc7ab8b530f9a1e0c2a583a30b252f262c18c271696152c1f9835d09ea13e420d84111986460c5a9c6a309092d2e2c18c2b16962f2420d8bec96972d4c20d8b4b181930ae61583f3231e2f6c5a58bfe9857160c2028bc916a72fe45a5c2131f79160e5a583f30a52160c2b3838b19252d2e1f9834307e60d7427c84f71856316c1cb8c5307e633245a58407239a2d4a664cd2b07e633245ed8407239a2fb2664c54b1eba460262dcc5b07e64734649cc931992101c6584c938832100465c4c5b87e613e427b8c5389160faa615c3f322a52fc601a918086bb13e427d8c2b06ba2fc25fdc421231d2fd67978500974303e41fd8116968f101c32d47b382da1c0c8e54795a26e3d5a2b6c7950f6514060208116874706bc0d0813f1f7a15b48d6856f237a324c28083a3168e03e42b88bf50a2a162408b87b70f72208444e8bfb23a23f242168ba097f7145428f90f497431cec3a4913523710e8e2b7857107e6101420383a3226a47425a3cb4700822e825a3c5710ade46f41098bfa8adb15c42b785010ada2fec6298041006a2e841098b468adb15b462d4fc9867a0e8a629c5010e9215bc2b8873b0b123ef48de8bfb18a6084c5d0914307e63f24366918f226a324c20283a298b713e427d835497eb13e427d8c5b06ba2fd25d0c4f909f62e828e0c08f0491413602290509e0f06fc7834fd584ae05bc0534c71884a463a2c7c58f10392f3e4138cb6977316cc1254ba18ae215bc5dc835d179d2e3e0e0876706323d9c7ea43cf8efe0f3c3e4450189f213ec2b8856f171e0d745d044ff93ea12bc588448d89f213dc20f91c08917005c7854441819206fc21fd04d01d1003e244832917de20d43c688430f8e003c1eb43a389f213ec2b8856f17f20d7463843a189ea13e427584f709f62bb45888b0b16060e8c1d0850109fe12342458441087e3da28e8c4f909f630341ae8c9aa39f16cc2f651cd8ace0d0c7de458f8f06163a439c6b3114621ca1a6c05f0ae60d328e5c62d23563cea8e4c48913dd471e417833ea38b010c07c8c85067d470e24486ff161947061f58583002e14a478551bf884e463a8dec4f909f642623c4c789104146ee07b8116a3731b347e451b7814e1e843db811aa36b107c1a148bf84b622fa8d9c53707e12cae27a84f714062ca42578b2aa36313dc27d91af813616f41bd4a2d808628b2066c01d017d032e06580cd0efd46b627c84f7230d46ae7ed865ca3530b1c164829b234f08342a051a5903232166428824a10f033c84351a38bbe0f1a8d0cffd0a11467e1c88626a33b11b4426c84d10393dd606785fd1ee9466e3b285f1037a46668058318a3271d8c7f98ffd9ffa185a8aec79f0f09402e805881290fb457443e518f8c7a160a8c3c3331ef54266033835689bf1db426f9098a2ff280c4fec4ad13f945c6379816305d51a2627684b70ca61a247e186b4a2bf109c1a151518ee21b4a36ac76b0da944262a490fb8d62164a86bd0f708423ec2100c05f0401426e1308890a0a714841eb48459e6207c23fcc8450ff1413e0b48f3a9f371b9c24f4cb7810e32da78ac56f00b60d3265bc5a906c932362d5825b1f3532262b890d6908f211c642c7ab022d32063f181f098f71cfc39b8c758cf61c62631c69f21f530d604385a91e2a0d92609c04522112f9e3b0831511561ad25f1d0730f1e20325ebc1b921352dfe2ab804503d92dae2ab904e96bf30845de8bd716d601142ab915f049e094412f8b5f22a22dfa5ebcbbd1846) (ReplayFast.packedGroup 6 0x405a934c6710d99499e803901aa35347f48d451a7a3fa04d48e4829b234d48367e5920d1f654996118829f1f95498e36c814d096a12428f6c23104dd3c5e6618f1720c907d60fa807f0445440e1ed847723d92bf63af846722062bf2930c1a30356027477f525f899a1c5a7ccc159200522ae3298469096e3e6235bc8ab0d6d497602f820289b3136438d4add8ec22b7292dc1c10a1549662f385408e0f226c38352578446087403e8210a4ab038c284523f8e8248fc2f08c751f8d494e08483ee8993132438b525180d6117a90fc297243e0ba218ac687059a0c528e6c05f2399493e3438a5ea463186c91852078e821ce49034add8eaa2b72926c1f30439492e0f98276a493084c164524785e6275256cc75f0ec22b6218ac76106292aae342868715554916099910695e712bc25c8af2a487156c8fa4adf8aba47d2559c57d06a9278e56f89e305f22aca920c7410e72199c38c523f8cd23aea90ec63f243948f60f181df04e148ee4a5894308ce24f291cc1f3044548de3b08765162948d62338a76a467119c56352318ab247d25aec67916b901d62a78074a44f17ac38c474f8e9e1d043a68739244d48be046808b036501ae0358358a45b16dc124522b812e06ca914c47f0281489e2bf8210a44b2c542338b0082ab070c7dd818100fe01f40a98155005e488e0ef81e50551488614b8fb3243f068c163521d91f210d290dc01d06b1065e0a68196a43316dc1235217809a3c7a1cdc7410e721c641cd871aa1f30a7c87c4c55899e3152165c1e303c20794165521591da23ac2a051538afa454a909c1cf1fc948269048140a42307840ef821aa213162488451ef837e142a456c1b905fe22b445591ee942f031c50b520f9816117a906c15f0491482e2ef8716a41304b424252078cce1c5a902c5af0bd9480e0ab9201852e0ba28ffc4e3030947f60f081e5058947ee2db91c0916344bc36d82f911621c228fcc4f118021b648fbc853112d47d62ba85a297e7182c5f951f38e721d1c33184810d9d0f6e23b83daa3e30a7c17451ef8eaa194c35a51ed88ae1502889c665222547ae5208a4908ca28fa62ac3df18a9450e8a190f5196147a63ce80a6a1771ce43a391e888af0ccc197845691f3079419986490a81228685d8205114123de47b88f90a810a6e14d82c6a2130b3488451e98cca1b32392c29b20751aee0f181e101a50f6e1ed8f908d6f1aec39286b6a3cf194c38451e581be06ca8f1c4d109494786049824885b71b6c16d51df81f211ba814c15909a6129226ac4d5205145768ae80a6a3bb1d7c28551db804a007c06f51d9824a110a8ebc199094547563a387390d99403e14b8fb290ab1d9c8078854a3a71d8c28551d188fe136428951cd8ae60d428e5c16302b60fba8e4c135059146fe23c86d2a37301147ab4fe589ae3f92071cf0501c508062b98200a36306e417f88aca31f214c4074f3f89c6400a0bdcf3f06cd05e60bc818902f5460e1ac80d9050945fe0fc8222a2c3134438b4315862a22ac35c515f80de113c1ad40cd80260332380c7011fdd454e1d8807106b1450e23d90d0905b1ce43a386750b3e1b323eec7dd105a3d7a89bc5712189449628683c6a247009405f510f840a0b22886c2051dd1442634386b880eb00e403a4f7980ce3eaa03ac075114b3de445251039f86142a87cc15705d1034e06982848a37146c08c50f580ce0d62873c3b11815435e08c800d014d434e07b835c98eb1d0439c8c74a18b15248564b458aa22d12422c03d1089320601e8c8097f72fec86b4233a25608ca84dcf9d2249076e12d81daa0e7151c87a4505895614123d9c4010f653f560428fd48d131d543444f5583363d52446c2f7111940e60de90388317119c0c55071881e31e2615c57518552fe60dd8bf8979306fc5e4506f80823d5a357c4010d5d3fbe2a48fee8dab0c3436a505b83ae426a82cc5712211413e01d904ea0a700fc19e50518a9e3c7281ec4af220540960e6813aa02b138c82c501189c24052800c1bd20e13f26180903c9f1f06fc8084c0189664002099c13318013dee17d901c9edf159c8af4f5d88f6448a798c2f9221d3bf6374910c999306e48394cc3837641ba65ec4d1204932c60e78f6e995b134c82d4ca1864a3e3a45ac325116922460eb889090ab1d9c42a4c9384d2439a642c4f71df931fe2a488a48f23101c3c84c798aa60cf2638c69f21a531b62ba85770ea11a26234868898b708c48b84c5582b2128a09ec1c30279314e03783569867068c0cd817e985716bc2ac85409833138c26983ee981715f41ac4c0580d606ca600c20b05912ffe07b846e97fb078419785851ed92fe6257850695fb119c57e484190b221025f9c6070a812f2606390dd1fe522f63b388bc875303242f883a883ab07543bd851296f718fc3404b77811e092a5aec7390e821c5a5a9c77506392cce33b86d08a0b118c45d909d0a092bf63af90f8927721b440b8f648f2301048e54583995646c460c435d8c5e0a520f7c4f509ee2c1c4f784bb1619032e0d081a9019607bc8df879106ba2ddc656838b02fe2e5465e816b09ee0df48e48ca086bb07bc8df893b06ba0e2c658435d86ba07bc21e84f9172a160c57e842f15e12bf65ca8791127613e40d081a916f605fc4f6816918d924ee1ae8791127610f425484f9034206a457e817f13d9)) (q (ReplayFast.packedGroup 6 0x2e5a9a0c2a705d14cfe23d812d0ef50dde994854106ee129299dc16320260fb499d533d82c64cee37982e8a67322dc99bc8171df14cd62bc9166a667156c340533182ba00ba997c7690d9d4cb60d5845ea027058c809532b89a2127a994c6eb0dde1502905c76b24154c9e3ea81f0a64b13bc2768b06963713cc27784ed164a11cc58d46978aee1a5c2a0532381e64502990c04d017d4c7e4178088a62713cc2779312a63b05ac41a931b90b6130298cc04f1e150da601f9301105e0cea044c4f309de02242d68368a5eb4c0c97a9304a62f13bc27684d309ba2c1a98ac41917354c4e41587811066206c1b1800306754c0627984ef26014c4620d8004a61f105420d8baca61b03dc15a835ca60b13bc2769304a61713bc278862d07a1210627784f10c5a0ffc985884107a14c2e27784ed0dfe0ffc25f5309812200ba983c08f005d3eb627784f1080618b47d6833ea60b1bfc25f4fad9f5a0f42981c4f309de16a41b0516b89e613c48b55301810e0d8a97fcfad25f14bf60b592f91082130297dc16b09814be627784f101f20f4a97bc36325eb209c42b52f389da13cc57452f180b60d2a977c63505294bb613390e4a13f16a41b3407b88fa01ea222d1d3213e1112975c4bb05fe3e3a42ac1c110a94ba603892e880db01b410841d5898a11fc0ea52e98b0a0d6222ec69b08b94b8e9718286a273155489c52e78c8a19043a852e58d2e1d44322845ea5c7035412552e19f5615e403580711e514b7e31d86390ea14b760db8301014a05da3fcc62f01fe0d743fc83d4a5b70bf477c50bf836e42fa7e6c1bd05de3be2067c0cf1f994b662ac85a282f3102c2098178a4b31a4434785409fbb07cc15845db8bb649623bac7751fb918562f88614a22306f488852d782561dee0e7813e83a7074c3bd831ea223444407452d58d2a4432969c76323dd01ee349845c80f301ec0008078a28f013c8a34e8d9d1a3a4c2048e66a5a304b409f44df89ba137c0c252cf8b021d42966cc6d0b454b2e2bd821aa593390472286ff1c8d2ace857828b0c1e2aca963c7730906144a619cc33027d4b160f0828ca5873e9c14652c1837a3be295fd11101cd4ace0de86b689bf0e3c26f4b998ac22e642f6528d8c7a0fa226fc1c909ba137c23f847b25664a3295ec3b715854aee10d857b0b454a3e29885a2a51b137426f847f1272055226fc4dd077e072428984df0ee60e3c95d504da09a4a3c94652bb8e7202b405c8141027e01f40d5812702564aec77f927703c614d40f0852d051a168c92b52bb866614ac29e84310d02378c49c52b9a05603aa475c8eb11da00ba95bc53100d54ad621c84310cd60fc2959d2b303014a869508e611d26106c6c552b382b2054c1f592afa55a4abc6c384171cb94ac6292852f0bd94abe1fe84011b054ab67308e7f080a362a955c5eb0e3d43b63a087350c4d201e33e84e10e3d1fae05e81848b37166c2ca8f6c83131d942f9818904fe06340c890ec83131fac7b98807101a0b7c0c4901aa553421c846883d0fdd3dd62cb859d1ed9046e7ba90168197032c62141158aae101407c9140800b046c0028114a54f15d48c6526582d605bc6c051d1865e4992505c2f3141547265898acb05fe27c23c8c5550f21062e255818a9f7308dc7dc4df18aae37c28bdc5c122f52b763af8adc95b31d7456c429b8d320a6a87cc1cf23a140fe2fe903ea0e300e483847258d321c9262ac6eb18a93c6e37690f889ab1b9c26a43db8d2e0f6a581c69f23910f3e19583ce95ff0cbc78d4af195e22bfc588846316054a963388718a4fb49f48e952a38cfa0ac294ecb0f161212bc4f952658afa150277bce890d5a1ac474b4ef59dea4a7477b82531aa92bfe578846915fd2bc657a8af908ce2bc2826d28d081e10446c84165812e0b840828164a01349947ce4c0b80ce302a7dfc4af159137ae0d184a290b3216440f4d798aae41326bbcd771bd635e26bbc403083635da79ac5530086106c8044de39bc63cd47df52a1a542364420a8d82a543106420b8e669fff1d8c7ff8614a00f401c93a529f946222f4522529d9dea095477b529b888e042a94cd00720354a5e0e081bb13bd401e803926ea2ef02248bb4a2b946a26dc1788a2aa52b34cc6b9816b1b994026804833aa52710545b54f7780be3dda948c5531be5279607c840513c93f7e2aa8e989be3153c2a48df09dbb152c2a885571db93ce62a48fde98eb3ce42aa85571ccd179e2f38c749bd710146f5528f9d1a106c6c4528d9cce397c2098d829bc73efc203841b1cb93776316865c9aeb37746ba84071bc5072e0e5910495ff119457f528b890a04b422f52878cf64a1a944c7410e721c6463a92878cd23f1a8d0c7632341384e2d48e12a50b3bfc0a152838086106c7b052538c92494a93fc04122dd45ee2a7814498ff00e48bd8c7e9c37386c93f52819c2209546e14eeba4f2277c51882f5155d386e7758e1b04a23742707ce0f04b6395a776c2571dda386a93fce0f1cae09546e0527d8ec63ff2805c7652016407293dcb15059a2a8a93cd27905f60bc45145279936a0bbc4ea527783be07dc0175209a41204ea35bc7610d6e0c626d7d0f707d5369e6d784031b4d49d63b28318a4e7397c938d16d1b9549be3b286149e6b3cd46c34e899c7e3a243558e8ca00b1d8c802526d838249ae3b3850b1ece) (ReplayFast.packedGroup 6 0x43e23fac7f5065a0ccc33e938a97f31d7c5fc4df1907e22646ee4d9d837e42124b6c1bf1f011fd619683330fea11fc6f847f59286254c9cf83f712da093c0f9894b0fea2e3c55a82cd05e624544b889208feb12a425d87f511b525c614b82a892db00b40118029003623ac17e83f7156a12a425684bb1282432c46d496985f23f3a48bc32f0666245c631895891fb0cbc19988fd18c624223fad0cb095a1fac47a470792da318c48d44dd8e0e218a1fbc4610fea0fda238cff112610fde26e846107ee11c492e8942909b1dcc2894471909a11c449e44dd89fa48ec49e846308c21372426c33308c20fdc9d648378be24a621fac3f51b4513766ce893888e3252c232893888af36fc8b68e3887ef20dc1fb84fd2476115c2308d9c88af0fdc230845709ba1fd423844dd88c6119c4b4447192c211a44b8445787ee118422b893d08c624e21fdc471109a0ce21fbc3f709ae250a1fbc943127213741fd84651296136c4a983f705fe4eaa70fc7650c2d38260e1817d1bf7068c09f44dd89ba236a6cec32d066619dc21a43fb906e24f21fbc32d07f60fdc6ce4d9fa732241a1fbc33307f60fdc6cf4bd78dd21da4338922687f70cb419983fb08223ada4edc677056120de23087f482eb06e40a681748fef1b643ad87088feb0cbc199939c8fb343a47984635814a2f5a1fcc1a90ea10b162ab91b884531a5416241ff828208640ff86d11d120fe20ffce3f0282086419782291c5a18d415a81ff25de3b843fa88371b6518d60a082131bf507fe3ec85490ae20ad40ff4229866639f20ffc1d911da093c014853906460cbc31a92ef0fea1fdc41b85231b6607fc11482790492387a3ecc14104260864196832f06663b3c7688ed71d3e38242b7805f13b60a9c74d82b525de1f6410149db82820cb474f82191dae3b6436886ab07f30fe44ed8968a29f00ec8a75271905e32da716c2a71c5923b693881f311d94eb61968430a7572d4c4985271a4e20cb472f53a9806e2d062a88b4103d94dae14b82c505861cfc9b553578d2a4d5a92ec7732085229645280769dc71cfc39a86ce9b6715cc92e43f9865a0ccc1fc8ed91b66101477153a783e6086a9d2c5890c4d4cb699683b4a74719f438f53a1825a4e827bfc09f1efd2576197833309da13c4279895d12b211ec9ce53a1865e0ccc23d8458a0270cc41998921202625024bdd06d126125e60cc831e92ef25dc4bc876312f525de3ae875f12ed4e7e88d89308bf717ec661477f8efe1e4c03b539d825a116222bc69308ad4e6e0e792c68e170be4385532b86620ccc373932aa733183c197833101ba0ed29a5c76b0e3a1d0438f90950c4e0cbc199934aa72f02f41ce50cb82b2432a9cac321210f4124843472181ba1c829c9c1c303014e4648c8c6312c1165629285310b2a4d420a9c153030143ce0e190f2a71f0eac1ce4c19983205fa9c6c12d08fa04fa9c5c4e1086d12663a88499270d4e2633a86d0a70f4b9c1f753858b021a7c8b3538389723dc27cfc4bb03763e7a8f2c5810d26459a605c603181516be2d785b10ea13b7691791e4958317a42ee8540941708c413649e39f3a15042d982888c971cd432549d993c6282c4ec82ff1581282e1788a0a9be3135c2184de1882241526efc63d07dd19b63a387390da5198676e8df11bc215146ef45918cc219b42a0451d83d62d143e6851d0b214e061b685bea60f078c033832f008e4c1a9bfc4e108714de62d9937896f72dec154537d80860cea9bdc277011e09ba8d2c04301ee10448d253799772091c049828aa6ef04b4349847d08b512460a68490a6eb06ec2578508a3bb06fc8ee53738ed63fa27f6cfed00093bb67768fa2915f22bc6e8825d1aa9387674c8d5704b638729b8c1cd1e214dbe1538f40a1f715c487d536d88561afc24252b987564ba284ec5310a52168a1ebc83f07ad1856102828a832f03240dc830309e649d48cd8815032e1852789c6951dd11856409888f102a20f43d68765037a18542f880c90a8a0e9c07385a9014a02842e98f13213d40760de82fb014a4ae280cd01901c93e36178901c8fc309642e987e11f193dfe0a582f902ed12460dd84af1efe427424851ed8ace2e1e33b8f0a86bb2e1c5af41fd8fe6076431780f70f921dfc0fe835ca11f13e4847514d8bc6402605e924a8bcf191c15243e18bce40220c6c1f323d9057631680f9229903ae0ae83e109410396072818d01d54dae0d182e8a6d31d6c0a684b517ad44b6064912c8927142484e8492a1d70bc480e814b21d547c637691f0a4570914049922aa6cf19c436853658d2a1b4a9b1c5f31ffb1d8c7fe92d2a10b1d8c84292d2a0af06dc82b4495892a0fa29b0d25318c54bbe07f92eea6bf152c0f5535d8b32167c2a0535b8e7e117a948c54925214d6629785270b454b160f192c4a6af16848a8535585320b0a9a9d09702f94d467e38626a69f0eac7bc534d807605a4053532f8aa22d040f852658ce24cba7f0d2651a5a05b46a24337866e3f84839456d822e15b403b4f7783b23dda9a5c6c725151e562aa87951bb94d2607c8407216b18b41eb47798ef2189a7b3d2d31ece49d2429c4b11175212625990b48ce7214c42446638ce6198c2a05347862218343a84f7183763dc29a2c57906a94cc631e8f9082c305849985309808e4c229a1c12d02792e5e6358c65082e)))) (q (q (ReplayFast.packedGroup 6 0x3d41fb81410906250c0e0848112720ccc9bb80e10d460cb419791d324d6219c447822b1a0639a472e807900ea1e6c2e0887f1f42184a03ac32f066639a402d832d1cba01d4741422b927a0fdc19983cb045625046d682f311b632144a940b381ea074449883f7010205042418943090224e47e988db0166411a299c5a124710f169cf88cd01ea14cc2418943037e120449c833326ee24f41fb802d004600a400d926b078a23ac29c89530ed24cac2f589410a0a248437492a48a730bcc17f892111b6055c0e190d4878b0fdc46681bf24d60f140398fd305fa236c4a984e71f7514ce9cf814100e603d41999377127a23340de83c512861dcc0e792c70a661e9c428921309be131c26d893911b6250460089528a67050403980e901921b7a1e2c8cd037a0fdc3b3850b078a219c49a8f032732217c482452b89060502238c7710b421b3218ac5f3062910fe3b49268878b032421f43c18ae603e47bb43bb90be41240e243318ffe1f32191c7410e350c560fd828083ff0c0c0a68be283fb1d6428341838072229207ac18303fa236c07a83c3129103d61fb894b0776250c07a901317f221b440b83230fea0cbc19981ff11da12147c28c6312623b3c48a41ff87ee252c1dd894301ea404c5fc886d102e0c8c7bd897a830707f419180f5030624820fec1fd03fe0c8c07a84e70e0e05dc47441ff87760c8c4a589431d3e23320fec8db07760c8c3fa83f70052006c0fe848511da07fc12780bf062a177c87e431587ee050403988ed077625dc9cf901d119907f61dd832312960fdc19783310666318c096845f0e8e0f0425481fd12ee0f1c1da80c1033a41b409d893100e624541668b8f2222234a0fec3c1065e0ccc096845f0e7e1d1c39b868318c60c8c2ef84a9078a25ec1918719095219349d281b912961d841dd83f70a7a14ac29c85330d6622a443481fd123a23dc17d8314878b0eec191894b07ee44a475d864d078a22a443481fd12850f164a589310ec20fdc9d286b287830cbc199812d08be1cfc39b83230782177c38e43c1865e0ccc096845f0e8e1cdc1dd8331078e3adc1da81a5078203d449043c187760f1c9cc8323005214e47d4871d0bd609221ddd3a1077603d43fa822b12710eee19180f50fea00b4011802900360ccc1e084db1272404c466892109be3bf405f88db11d612cc0528d6886471fd449c853d0a561fd43408333065a378a115c93d0796404a0fec75f0a05074e34382cd0d6905de0ab939282a31ba490140f582a2137c07a88da82a31fd449c894b02a205dc4a14195831619cc429417782ee0bcc9cf41778db622ac0e0939e82a305444a940f582a2254c3fa80f5097a24e207ac6a50fea03d40dd81b9036e259449881d3119d03d607a895d0d4a1fd44aa847112961d549cf81770be217d42fc81950fea1a944b3939f118e0be44a587550db6052c1fb832310da22dc28387090fce1c2c4b2864f10de0f1444188cf0c6a173a0cac2f9266d05de17c87550db6052c18288b911621f0c40b88090ca205dc4b491b1229e3cc207ac6a508e20be44a587550db6052c18287f506464e641dd83b9120e233c4b381b7018e17cc4648195117222c43e187f1101219440bb89691f0e0a047988085007603d411581fd223d23261fb8eef076e2592352c7f50a7a14ac0a8868112960cb417c8653066636820a8d32b0fea24e40a889410d4a252c46483bf09664e8437084ef060a252449e875d0be21a148fb88ba9193054426f88da8e0f0cb419885eb272d1b7e1db89348d4b24d41db815088e3252c3fa832f066623f20a8c94b07ee05443b5847112ea1d7c35288ed11ea17841e188d1037e142c43288a30dbe44a449846df929625d43af87f507ee0cbc199928b090a1d1c63186272212246a352c75f0d4a0f0c46846a587ee47bc43688171f9a4e7a238c15112861fd449c85df05aa1fd40148539065a0cc4255847109ce0e7405e824b26960fdc47681ff1c4237b412a8ee688e3245c46d4151929225dc37b830512961fd41fb832302a2258c46489750e0e13b4238895b27320eec48588d10be606fc9698d9d26c62184802858b0b1a21c436e86df1e9d11c62768707060a17c435288710dba1b7c23888e3122f25ec1fb8dac921317ac92544718be2232437b847107ee496c436881710ce223c0e083231df2401430b82ef0b1616347a746a587ee2184772925b08e2238a0a8c1511285062e1e591d882a325dc4a587f507ee054446683bb0d4a17c44aa818b09564e7c48b82cd171d1a963fa86a5127123f6342868727211a964bb86e109de0c144a583f7065e0ccc0c584ab0a0621844388687122a318c49e415182a21b84277830512961fd41fb81bf25a6218435286850a0a23f2352c3f725a62184277894b0fea0cbc19986a512c2318c48c868711fb21c42f885f31b3e2552352c3f725a6218427784ab11fa1a9434388710be217cc4ac939912111a961fb92d310c206fc76b887123261a947b3939e91fb0fdc969886d10c206fc19783331da23b5c438868308be04743e280c7019223f276bc5f10be623f648b939911f93b461fb81bf273e0b347b34ecf859a3d92383c32f06661a1434387069d6f0cbc19883330e7e1d04996493b9276496a74fc3f723ba21b440b875f273e3f3480b8f6512420bec16686e911b6480c48a4e9b8eda) (q (ReplayFast.packedGroup 6 0x2c324cdc96312be07bc216873b0e8612a452b85c10e2e08640f784a9034206a45ea83871335295e52b8ac1871a07ba357cdf10d5d295e4ff896312be07bc21683f3199a2ecc316821917d615543c88ddd02d622645c1883f070e1abc65449ff93fe0e3c0f749ff8dee12a40d481a113350e86413883f074107be4af84a903de27f621b91ad055925764af83f30a02001407c895c93c72f6c8c88b8a83df257c33e84a9034206a40c081ee8fbb0ad43ee499b82fe07ba4bdc16703dd25e68d9837a89ff13fc585497780863fb221ec43d1ebd07be27a84f70a7a07bc25784ad13ed25d684f800d216925ce5d9873b0e8612a438b8bb50dfe257c27a81a909ee2c4c58684af13ee0e3c79f496f88ce2c124b3c62d0c5e259c5ed496b89f213dc62b91871969197612f81eb0fa21f3c44588830cba14847914967a35a2f024b2c7d5058925664ac89f692bf259c4b2895f09ea13e4338848492cb25ac4b28c3892d7259c338895e92cf1cec3a184a912be259c38b495f92be25bc4b58b2a92df13d427b83cb12de12ac2588a0892df13dc27a83cb140e12dc502496792de25cc20c896692e72ed420b838d191d25be4af84a90e861cec4b5871b165525ae4af84f509ee25ac4fe89fe92d713d427b84bb096a2c9a4b4c82722c91ebe06485f10b961eba4b3c967176a0ffc20a8ba7091a2e724b3c40b1755259627a84f915e1258e0d081af027d258625b84ab14ad257e25481a92725225e4338f03128118de31b889692bb05b4634495b88d23b92305c3ef0c7a1b8c38d46078e8e1ce4305860712a61b3a4acd24713bd255e46d89168ca31a348ec431f8ca2487c1638735063d25562ec85e511f9254e33a86650a810f5607c840507a91e262a984150dfe1e2419f494b814a437a4a4c6e722c1250e0e18c32928306fc0734921818e248249fc7bd25b924f62ac85ec927701bc602493982c61bcc9004937814a40da49ac76f0cfa1c6a499c90502fd16f604d85bd049124c60e1887702f924ae06d802e92530bec85048ab837e22aa493c5db047231ec2a04925899e05649c94923a3963eca249c14d0376124a490c1bf1f05247e8ea862683fb1b64256887110c207f248ec4c508e6144c0cd90d89237118c93647dd8fba36ca2bec63d084e3ec203cc57d259d008601080788037006c4f145918036164248cc01b1581176e00d85da8b2b006c2ca49178036433248ac01b26b9198e00d86629223006c984437780360dda486c01b26511a5e00d86969217006c9a8416180360582483c01b26a5241600d90969203006c7ba459b8036166a47ec01b24b123ee00d904091ef006c94241cb8036072a47ac01b250d23ce00d928891e3006c93048ef803646a2476c01b234d23ae00d927691d3006c91f42a180360a82473c01b2489239600d910482ab006c0aa48e380362fca470c01b185508ce00d823291bf006c84d48dd8036441a46dc01b1f39236600d8f5491af006c7f548d580363f1a462c01b1189234e00d8ede91a3006c7b648cf80363c02466c01b1dfd00be00d802e8a83006c2a048cb8dfe17421fcc1a707f11e16294878480571d6c015470785fe1c1a464c5f31c3d231e01f833891770bfc9b448b18dce497a454c1c11ecd21fe2ad92a68c8b1d9c92d44958c8a125230ac6050c29214e37391e2906f155c94847ff8a9641ba3fac1bd24e91f9e09793548f9b006c13c80191fb11f0e0df92548f0b14c490e470b8c7a2fea347c68f22251aee2a785cc8ce7393c1fe8e488bdf34fc1288d3284571d8c115453f8eda41e229dc8830f0914b686e8508845307940f08228863f066c18f40d38b8209d200cc90103c2078c069801885db07940f08fc480f704b403d40278b12087a00cc901004e00641e381e103c63caa165c0c92221065625d90a0831706f441b402b85e64b02013c0dd0c1e4b1200cc4df03c614fc0ef852d0a7614d400c838107061f0a00cc9010d76232c480912b0e72078c0f08285033a1f343a081a50a261184252874705961c2c0f282ed00322364488868d127e24dc48f818b0966008633988ba8033240489581e12192078c7958285033a1d1c165870b0a5a006439c87cd0e82069478580210356144c29f802b094a0fbc3f3846103ca0bb42f7895712be237c4b584b3004e06541ce85eb11e202946a840279202078c35d81df004e006405f839504dd06563fa87ff11aa235c47088dd032a23923ffc7ff124e2434491892912560c1c346875723f11ffe0ef852d0a76078c3ff826d0bd91ffe0ef81e31dea48f447988fb11ce23bc0cac68d03291fd60ef81e312e6249446f82f9036e1fd477a923d11e11fd64b785c1106e3e2449947e78e8e483a3e6c3930a7e077c296853b0a6a078c1c887c39dea48f490a470b8e723f92383c4b50fed1b7e0f281e31f951a963b091108ca31cfc39b897905d10f8600d83e08c9f111c85745f98d7e1b143a8453d962627c425a8b068a734e1477445338aae15246e743f78d22161a1e5c4b3097a12e459743c59fc23692199c1bb037206dc4cd432f835604fa196c765233108ae0df907683a338e471e84051afd03d63b3893a8167120c96b40798d1a062a03ac695087d00b60e19393072605f2014c3b5078d008e0e784db258d006e07a83c503a224c401680230052006c04080b311d601d4299894880eb) (ReplayFast.packedGroup 6 0x3a446e683731cfd2e16595816b1cf239c45c28dc6974f353c7438b2b1ce52e7637f927e972b39040b58d42879f0df410c838b079e2cbc6df8e3b071a01047208e450dfe0e3c87f916e9717155483741af810e16a42a681ae879f086410b837d079d2e1607c8844879f2cbc89983f31ef20e2c7238427071e0e3471d8dbf1a860f3c5c1d0ff1c890f3e0438041079e3aac75780f902d60e848f443cf810e01040eb85510b5207c43e587d3104e1e8c84f80a702d63a947018ea900be15cc1e74b758912145c28c8bef1e320f425b4c827107e427c00683d2965f02045974b5b909e11aa4bacdc51b6e15cc4ba4b2f96b60efc5974b5b84320df41c6838f078e18446b98d2d1b1e2cfc6c24b579cf6355c74c8b3f84c216a49974b2fa266135c91182191ef2157423f8f5d2426073c9cd838f071a0df439a88d70b46020c01290c30a620fc46b98d8b1a5a363c6c28d8703e212240bdc5a902f5040e298922302050dee2dc837a893b12741fc47e18b561f82595c08702d600ec8db4aff921a1292560c37d1b09295e59a81d9188a30b461d8c490a4630c2516c185141b0f144da43c1864e0f023d8c0f902d600ec1d087b1023125d66e98dc71ba236dc6e68dc903b2148a437d01f230d148e2a685a906521224316886f0a4620cc4218974878318b42a68087007616a41e0437381f23202081c433027e040c1f881a3119a0dcc25249ff9b7634dc12d8dee93fb29245208467148927be25d84ad13dd278e0af899b82b600ba1f1c3e30865115622a90a692f70bbc9364973833a4112068c0d701a20f1a4b5d17124a5259e188812d03863c8409d807f1209258e240867702820ac410c86d0863f0a5c18f495f88ee31c24aec23d02be419c144493b8eda136c2894325897a0c92146c7cd0519234e01d816b1e7521e67e28b0307d921ae20d886b0f7631e242ac85510f236c420a8da290f30ff41ff8daa90ab369c6da463b812e06ca31cc6810f0e18e431d861d0f2318941d14787a51e1a020f5c55103d5017602e893a80f3017403c45f980ba17e23c1c05d1db916be02e85ae8933017424c475180ba4e1a3a6c05d21e51d2602e922a8bcf01742f3474380ba4d1a39dc05d1b5d1c0602e92e48dab0174966466f80ba48ba32ec05d25cd191e02e92de80db0174036464180ba31b22eac05d0da9164e02e86468aff017457f44fb80ba43da27cc05d2115018e02e8062830f01740c344f780ba15fa27ac05d11a510be02e8f2c880701747b143eb80ba17521d1c05d0ea106ce02e81b2864b1d548f342c780ba078438687110bb215fc2a042958c820b1a0eec41b145906be31683c080bb1c040ee805d187e13d427c8593187212141f9842b083a06bc7de805d187e1d3439d84f509f6020410c919f078d06be14a81af16ea2d6c08a8b56852b2e540d782950cba2fb214ac1af0aae2dac4f28261085e32d20eec6a3035e017461f83a303ba0a544f2854f0aa60e446664295835e2ed4201874283bb3ef43a4873b07461b3c24086cd0d4613ec27c84f70cde46b41f583e901e600943148537042e0dec5ca84fb09f23ef484c81af064a010c9418c9b18c231646068cab0b26077415a805f170a0a5404387868cdf06bc02e8c3f09ea13dc65c8ba70aa63cd4021841b0dee19bc7f643a38d4606bc3c18c43074615245ca804321591e0e36389628e87164c3168b57007e3d82381c2ff10a91c062308962835f06bc613466f82ce13a232ecb5917b5164e02e8393187d160e31782b521a621e4839456d81f215b2275d1f10a811236214856a885f01741c88c3e83df1c046d941af80ba0e2c61f41a9885e44d20d0c025049501765ca81ef0352310c02e854b12be0fcc83791410fa603cc3dc84eb12b901760d781a1027606a40d781a10196017461341a992be12a44fe81a9183e160c626895f03de310c1f985470d5641cc32f862d0c5e1c0c37f8b69073225aa0d4c4a9035207bc0d0809f02fe2e5401d816b183e1d2439d86cd18861d0c0d7837d071a1c5c09f848d0cba1aac2c98a0c8cbb00ec0b5895f07e632ac6668cb90b5203e45f781130f5620e22c9c1ef1886257c1f985470d561bfc0ae8cb48b0722743dc895f172a0fcc002816b02da0e3c5b440cba27604fa02ec66f03de310c2a4895f07e60cf4410888b00ba160c32e80ca8b072f0c0f78c4312be0fcc39d84f50e9213dc3668bed0d56259c5858b11095a195a02ec1ef188615244af83f3067a20943d583350b0612a45ca859300ba032c21b8791235a084c59f459383de2e54621854912be0fcc19e88250f560cd42548783086e46b47de91bd0f22164c627479192be0fcc8dd478383de2e54621854912be0fcc19e88250f5600140b682a7237631422c9c81d0f06206c78683a30b261aac62c8c9b056a36ca32ecbc303de310c2a4895f07e60cf440e8783104a1eac1d190590b262f7c3558bed0842278a2c1c1a1035e01cc09d41ef835e068409d896312be07bc20f85830cba08645ed465d8b0627fc52b8b2b1335160e3c88ac10cba27fc2c18a568cbb258c4af81ef083e10b41f98cb9196a155437f865d18d11e464af896303de10b456089728b072cac4b1895f03de10b439d87430952170438b87911956160c1c385ab20462e123c8c97b0f212cae4b1895f03de10b439d87430952170438b84f70912))) (q (q (ReplayFast.packedGroup 6 0xf8636f83e0922f44ac48b48ed8d3e23b23c2c5370f09237e91188de918b488c46246ed8dda383a537c265242d25761338a6e81ab03544ae412f825e40ba750c12b1f6d256e3af895a89ef07ec27b43378aa60cda0ffc4ef03fd18d617d86348543079415048dda3fa2372479d22311e53a7e2109158990b32147284e739b8639941308d469cd335cc6c782611a59315e0e18ec703d12b869118c5695bb2b743ac8ae09c43206c19e4bf588022fd476a48fba3fa23ea11dc23b04e1387e2c886ce820b04140d94e19853a0b92707c29f05cd380e5678469158937d61788abe98af235462b459b8b3632aa5f9cedb17e63b4c42a4df1886213ec95a44dd8eb213742844a23949228c41668a229bdf24041d14ded91aa0e8a5f5cbeb074516563b885949b771dac38e4db5948a03d45184db19b822dac7244a2785f2289a6d7ca3f148a11a45244a2f85e228ba6d5c0f514b1369e3a0871c9b4b292c17f89b49b471b1c1584c3f8e7e30fa37cc4610df13686518926d14891c9e5188a451482246c51f45ff8bfe18043934d9f96ba367a27bcb3509ed367e90388d49563292c51889b51176290a4f7cab105ea2782467ce530a7b14f44f789f7095e2c323d8c1610941068e20087b0813b068c04e88ce9b3315843404701897627aa35cc29720751176380845d0a8104c609886b8956f351c6e182531c21281e2558a0682af1e440ab8ca893bb1494298868082bb00d40ae45cd8dfe173224bc49709d1274e2dd824685ef2adc4ee89d305ee279a6b6c5bb074535a671b8dbf04be39126b2c7710b2a447431386cd1a9717fc4a94d3f92de2c4a69ece0d1c8a096471b4d379a8639141318e369a6b3bb47078fa2999b4a047324cb98aee1a824eec2ef05fa277255bc2fb06020bd455b4cb5848e0914297921a995332a456882f7155d32ae3b5871899530bf41778abe9937303c12c8c44991f354c12b8e18990b3a2c12f8dca8bdf37046bc8e4884a3303c1288bbc84bb43bc2f7825d04ae36e2640ce371a8609746df48af915e37046a282611cad31ee2a485451cc931b60218d7298d315447ef4c6187224e6a62cc41f0ad5315e2df854080db01b410d46b987ba11620e5c559187102c63ae86b88153484405880a9039531462a9855722f637d2048c091076901b62bd806c989f0b3452f4c4d8e8e1ce43674c438d3e239a5f6c6ed0de22452201c30d0746100c5f64c3f8b7e1a5a619c73f186530e62d785ec986716fc34c4c2ba2aa10da613c76b0c4d307e3488210981b17942ec8698980b3d048574c018cba3ec248fc771123d2fee02e835a97f306747884bf5882e21525f9c85508363b6a5f6c6ed0a812fae847869b0a8122ae0df88ab0e561a225f1c59123a92f7e7d3839c97b713ec7d84bd589c20e725e1cbc3082e10647514bc39d42106c7584bc1882a365a03cc07906b11a6634e86990a812ed60b084a49757159c33b83428b7316e41d14ba78eba1d7c5874287a6f20a1a5cec9010e391fe630488db1e36092a22ac2b50ff101be0378454970b024c06f4b73838605f25abd1ab02312cbe94d813e95e72bd457989ea95b723f43664ad5814a277a550c2eb0de213aa4d9c9b30e7e10fa544c08d017d0ca614e8fb2864f0c9c1948ebc94df15948e74a03a4461dac4798626858307ec59a8593058216bc2a049b38ce226be3b48718933b3ad475784191b3108fe11f84eba44607e4275447588ea42ba4c9c73f0e6a1b323c8c9930f22277a4c9c2fd05f627da4c6c98d05fa0bec501498d95ae0c044f0498593e60bec56649758cd60ac227ac8fd09e921be38886468f230c04568461f8c36187a393c95323a9190e09c81370365187e91185970ab2187c27c85408a0324140d944278cee44ca081c081020616841c5939b078d040e1c78102879f2b2c55082cd16210a8e186829d0cde00ba0f4c8cd1e8d046e4c989a7059a265a081c1032252085c28081032446165c899855d0096046c1888f2b0c0a3ca448b81a5033a06ac04988d7083e11dc08581e9079e14dc151824a879f15042dd879083d3190c14c86a08237040c1df837d07162cbc10b8501071a020430882191ef201cc0f48ef5115e08941e7811b133a2b6c5378ad5037e421c77d411b823606f486780e90f4e3c0c7b988132582405c393827f1511046e4c889af023626ca1e7c38d04320f3c10b8b2f1ef244cc1f9897521fa1ab4779842710de2dca4bac3f3085a107c4ba886f90de2dc23f4cbf5224d07a610c913307e607a45d389fd273a08067b782b083d30fcc216841f12ea0dcc5ab87e90401075e4c38985059a2632081c38f0aba168c1c68219079e085c597913307e63de4025808107160df41e38b851eba484c0e78735020619342138b7116e621bc0f481d696e7371c6e68dc90f6234ca5b8ce911cf235543d88e8290df1544130914101f2353237ec16109451be686889fc893f243424f45018432140231bc86f22a914061c78baa857700ec3dc87a321ad08066a58d6b1ada35a45ce8d3483d301040f487d30f7203e428041d7808207a43e788830f963c340eb8bb51a9635ac6b48d651a7a2dc45b9832922de15442d48573040236cc37e86f90b9e1f242f982b5057618da5dac04103d21f4c3d187b921ae05ac73f41af865206ba5d9c7d303d12eae1c68276970b43c41e34373970a) (ReplayFast.packedGroup 6 0x2aaa5c2c3a30b0e2432559cab309d12dee1418b848f5f2dec15847998f32002c03b46df83c61b7a3abc7570f5d2a866d291028bb707842ed44d98eda1362503d2231d551a4e3b98692924f1d6c96d45958a6a16523dfc1b70f7d07f627781fc8ff31d1c61f46df8ff248b2151c1e50545148e1ff8522847f08fc55042c183ca0b0231cc55b0c7112c636f89268847108c50384b094ab296c52a84b513753e5e80f86e721862ee24ebc2ef13ad0c8e19192049a5f35640b7816d1a5d3a7604291491f2e08b200dd2b11aee006a6c9c205051935666c98e9d02d635627c2c5b3241a418a0d0c1a1074537de2248df69f0708145814da58e6e36927c0c0051fb61962477c12b0d331a644774f77854a03541084f759c2e22cc73a4f6d9a8a36047268e530346393a7afce7f1b16101c7494233840e08ca796c50f0ef93ca62028dc89daf37345b58e60956705846fb4a83812e3db2352c0c70d492986530917294cf35cc5b58d8294c31f9453040d99566036406e8356918b231481a828494c33b5c9748525230500865308a67150a008454146978d2e434277fc70d0e221b5244bc1a507690a163e682848a07225c28143e187c241d22edc70d0e2219a42ed4ee5a15e3cdc8b94ed78fca4ba446292b705093a360d2819d02f937d629e8b2d9b9a45b4730495992b237d474682d505f22562556cacd162e0bfc4f948758be621d2495c0d712550c8e39c832295571ce42c3468d95562ab43468b2c8bb713dc2ed4eb991a21c6a23cc47906ad37d66fa8ad09bb7376c8b68eb89dab04b422d87371da90b968b8925305c928160ac84a0896328242588a0480530e040144ed58e7e1d1c5f54da58e7e1d1c3a58bea92d725ac8aa42e7852e1ae439f82e685eb0bd41808abe86630cc411047279b4a1c9a0d0c5bb05c606842f343318b420cc26fbc90d094d32e62d28b40996b189c47a8f5a973b284c81f8a3296b72bb41668a9a86630cc41104a25939e0b344fa494b837e252a452cad521423b523eecf5f12610cc69d383311f6e04b4796814089d728dc52c82cd14490cc689488a5066213ac0a08461144626d45188fc5052e3c447f09279156a073c52244eb8c4a1884198821b0abe461430e8eff2446165c2a08d350b760e8c2758cb1039e3c4465c44eb866218844b98f291a6a189489488a50436157c8c2861d1dfe488c2cb85410b7621dc0a0861d0c4a0e8c3108d350b7a2d6c2cb855f24460ee41ce8b9d09d61c647758cb5054e4db46fc8e4b1c4e10ec3ee4b9d9dca1e4472c8d8119fa3b5c6fc4ab1839e3c42198c3c30c420e0c1df8393013e21dc894861d0c4a488c10d855f14de165c57f8597173a0cc4558853d1952394a38cc8d10e3122963108e451afe38e467d8df70086153c02c88a49edb01740d98093005d3cb60e19223077e3cb424244eb954213ac9a085b30e313d9e3b58b9c9ec71a647744f5f816e02ac7acc8cd1f6d3d5625c8b8e8c77024c31d41eb8ba23d640f54f45802e448a79ac0b9015a2332796c8d902751a4e34991be9e571aac2a3815c945332a45188a2905e6292a790c7911b493c6620a86ff1c192e769118b9c920324047ad449988921262780c0c7126d3b962158ee49db31a4476c4ad595aa265a37ac2e30de9285e7a68a1701d13bde8e085bd0739024604580909c1b3bdc19f4d9b9af234ca6cacd8f1afa096c6964bc39a86383412b8e3697832f0c6ca8bc11b3502760d5809c9dff164c32382ac9def3d1435d4eef88560ac2776c6670cf21502773c65d07d13b9632393329dc30ee41aa4edf8b524ea2198d223061a100c39f8ae10b260b9a169c2d306623d5a37ac5bb0de90d56974835488bb04b45f5845d0e8e4cc48e8406f80de0ed276ec5790769050e0cf81ad02852fee2bc8bfa9db7183c39080dd2585314e320854086ab2c0c1aa8c530b020b2276cc69306b53b5e20d91169dab268c05289f09da7138c21c4e89886a10e4265918696b7399472482631a8d2cc66848ce504c2334a56cc5b70b7610ba32fc8210d522d6a32cc65f0a32196256bc5f32009266e17382e9047a266a18cd27506322b645984a07879612dc50349e195ae12ec4f043f5881a0fd26bbc5371d1135d65688acb095a2b22619cac515f60bfc4f54a359aee35d24e2ca35117a29424dbc5f30be227124c6c98d14a628d417f89b6900f17ac4034bf583ca24125f9c677087104163a38c3282030404082485597e6215420c8bf49da31dcc9b246cd8e961cf436645ed8ac216bc38685ec90fb15247d0803f10f916e62f582768b6b16d42dc4ea99d52010c01f8d2c8c330c3c34a85ae88bb186422e4adb8ed22b6a767c5bb0bf1237634a88dc9d4b3a946a3803d1b853a960228ea49d7b254c6264ebb897212dc4fb4eb79cb2360420d8e48869b3d4c1a646ed89ae10e21efc3df093d0b9637691cb05c93a3617f8aae88173a342058e5f082a3a1a205c40f0816398275ac19f02f93ac601e8d2c9d1314a42f64da59b4a28c2721cef71d12390c3548e469d57236c1454ea99a8e00ec6c14ea5807e34ca751cdc122da3922435c86b1b79383e71e8d431c7639040d18d7e8b1f15242c7833c858f1794163493785f624da0aec40702b9124e2578492865f067419741ff837207fa00dd2230035241e911890690d7010c43542958c920a520e9c76103a5)) (q (ReplayFast.packedGroup 6 0x151c8da8d870c5a0d0c2148d8b07e62e441098d7b03b215c401e8d8f070a0e646c28d2d001e16b42d28d7d04ce08fc12390e523c2057c321403d8a462b02003d13b1b2215541a184291b1646d46c383f31d6a3634081839f1da200f46968399070e363c6c286ff000e3c9c6ee4ed186860fcc3ca86ff071a363a75ad13b1b2215548da8d870c5a0d0c1f9838f1a5a00f47ab87d11116196c3558d7e9c33150446885af0e391e660208b8b22821e643e94ded8ce226ca114c2291da132b69118eb482f715440bd48ef85da23ba2bfc5eb0afd0f7e29883de98ab18847b34b7b8b7640c2264c76d099101be3a3806e8a2711cc289415b82b63862034c06916f5281691181fb166a1dac6f64745803a3dda18ccf650631126624c8c0083fb1d640fe457f89a23e5a1efc52907bd133e62a8159099e488c656836b0e821d1450280eb1efe0ed40e19223202a15fc0568c189eff067480a892a9e2f136c9554c7186aa31c2264c6e709913b4634a88e6983f1dcc3698ed1183d314e25d8cc318a63c5c43185c1044a1ef47bf8270a10307cc4b847c3813e1f0a83cc09f04ed17fe84485a10bfd41de0e790b6a0eb480c557507388fe235a70fc63b0491365e2ae904502060df46444717a44624ca333d0ed24461dac38b86671215356e2f286d50c82387a6acd2bb044534be6978d591ab605a46cb4a538af64e9a22dc45b08b216041ac4a51a7122ccc78549bb936a26ec52984bb14a124ce0e18932a0cf06144c65059a0b21d7c3b08acaa0b32c443b38acea0473e5433685be830701642a7818282f7021c0f8817b0b52098430d84b52045411e1bf8720a08b0ee40815041843a13dc92b4a0d830a283281fc56b20253ae67a082c116051b262d086c90b323ae40e54edd8d5613fa644d1f51dba168a1facc8907ea397a644c3fd081239f23ebc9bd184109368be824c8dbb37346a882611d210a4e3eb8c88829f1b74149814ea077150477fc20d1ec50a1e2b082871dfd072e2ac92b10396168a81ad2430ab618f446a4fe783863f9c09f5019a032105c2088e86a03336242048d8a9fcf488c79a8e089363070c9118fe71d8e02dc4664999936242844cc5005a4463cd2360c0872295072e36486c1039505de0e1817707263f9a784c16107dd13e691189e309f13ad64f18fa8968f18b45a34e63a3ea42c22cdd2230ce2166a4d9c719136526869bd88e691b3236409e42c9934e268423389a2851b086409d423d804a005411e828c820b159c2169318813b027408282c89c4b15e4646c55b23192f460b489b4814f0214784879f1106323405382f917a1026604c864298a71b6c17c8f9e9773156c363842b10d64cca597d0190fe92be6043905121264202141c28304dd1c6691187690b32167c38c499b84de2d7c56c48c5834e3ad2437c0bd1cc521ae389870f0c8e314a42cd2a110d51f6e1db91ae8e37216419e461f86aa318a30dc03d22b640122ebd14921262f42037c1ab00dd158e1c885610ab21b442b185d7081610e457c45d78ac2156472142878ed6156c38685d70c3621bc629423f847e0a1c2b290352446236c33487410e72161e1c8871a853f39046bf8d431c7238943ed8e46847f08fc024856512e621dc8f88a06847f1594911823f11b640d4334829f055908fe48b8565118a2ee42b288c50b66245c0ad8fb312ba0a2c0d5819d003e488c4cd823f0c3e1cfc2c38b2f01b140d6302920497f307ec8644b57840a18543f38bf90f9b01fc3e6462f8c5e03dc5ab502f8b82062a5c7cb0f171e2b32117c5ab045d1f663ec8cc89e0b499c4644e1f8ed225542ec8e1e916319f445847878ab61e1a733ce6716d6374a6d3c7391b4d295689e8a54987f3c14072491d9e6e116c61f91728a2713141ec891d0a261cfc8eb5013842a08641985005807a07b23a6c1e3119a092c12487cd0e993fb64d380a513e93fae36386389cc7139c0c24a0d84ba283206fc06101bd2a0e0d28e6294b70c1c1818a968b1f147c2c7444f94b6113c541464b8e6e192a2ddc5bb049136ae56282fb13d522ee56689f3161222ec58b4bb9804a0a745dc44359b5628ea06ac0d5005d10ce219838b08693ed6826850d25412f6e42a850d1f6928f62258bda8deb07cc79045938b261bd41d14a27944e28f27f2c54d0a8a3a5a709c5ab1c253f864a4837b0e2d3f0e093813e81633f0c0584f338ad60aba4dfc5eb073a45e413940a9810e427a040c081015103c69b08f4080db01b411140a9815203c24ddc9bb097212dc4df43f98e261c3c1fc4a9d958a2a741668af898a32c6456882cd154905166288144908f211c7994a5b83c201c401749bb94b612f44dd4011802220e41b2482da17620b44714fdf959a49b45874fd996063c4c2424fcf944636d27e6cda508bd3f2e7758fb31e413f1e23b92d09f7b00e48c54fbba3120a741544f859f0a473a615cc2b055925e674482ae8937041c24d45ed8e7e1cd42f6449b8132126c4bc4a55a15e087a4dcc9b914a93e9e73290551ba1398e0d5810b125514ce2998dc30a96398a128c2511841366e6cd8d469f47397c7d0d0551b952ffe7d08e6090d721ac6e18d8317fe38a2435d05510d6374a7d0d0551b993e7673d8e9309123a12435d05510d635ca590c4ed09e213cc5904eab8996430a14dc1ab053530fe3a38288842313dc1084aab8e6e) (ReplayFast.packedGroup 6 0x190a03cc0cb00f113d606584f48c73032c31c405d819601722fcc0cb0bf1190606587828b5f032c2d745e781961d422dbc0cb0bcd13ee065873a885f032c36a4423819619ba1f5c0cb0cb90e8e065864685c7032c32042e181961c2a150c0cb09f5061e065818684d3032c217426581960e8a0d9c0cb0365045608a887f0991068636384210f0d0456065850f0dce1324320855b07d501d686c83d91bd501a616689ce80c70454031814100ea0994363822280c701d413282a903c6023c02388cd022a01d4132808104d204fc36286bf0d8e018c0d0806100d200bc06e874b0439018e065823105c20b8c03182a1208109a608a8075033a04e40d0823905c60a740658047011e078c017930700ca19d44a988fd1a4a1b0c55541a18c7e011c08a808f03c6068401782a500ca3c4a0d0d135022a01d400f863f04ca09a4047809f0cea0a6446f9175049a266c10e4115834201d488d8265011e078c3d782a90ace156c05d842300fa00bc14e810912b20452211c26522fe1eba0d0c0bd00e901a6034821c80eb01d404081a114de16dc3d743cb884640f41e58b2909762c9a36fd2ad17fd16de0d0855b0102023c86d8a6f0445068603a8bbb16ee023c05c874d1e360a743408569055101d6065808f03c619d403a81c31e6a05dc36f813f1d9e092a03ac0750102023c53790db02821b1435f80cb034216dc6b641a1819619d4332808f03c6092446d81a105511f3621690608ef73fb4524447188e2291a3a4cb7717bd1a560d5925088e302944f942c7931e02944e142c1a5c6281a114c3c51a6a26d2107c0cb058d04ce4578db080eb2d4c34a8fd700ea04cc1538470826701d49ab8f13056219d403a87710d2a1ae439292230d8e04cc297820f048e242c1ca8391141904ce7eb80751e260ac4363877124461c9433a88d50582242a08ace4f1b02392408a8dc080eb3c4c03a8133042e1b1c0a041338196488c789820d00ea254c7eb82a70cea19c434a813325aa258c14c86b9016604ac111807f04521e643e6877b271a428c3a491970d8a28342da8ab28ef70204789869502663f5c03a82a7244608344a9822312c644d403f822902561e643e686750ce21ae40598199078e230c8e788af136a1dec2f747cd81963f5c14c812b24462444337808f02720e5481147998196070c337830c80eb3f5c34a89630d721c9409582b30d4601d43e686d108fa0fb43eb82f71d42492415842f785ee1e623ebce371cb2395472782d10a8e200c44f8b471b011f36789821505611e664da877b945e289a304c6091d791d2e15488e7053a093239ec015004a08ca38cc6690cf61502381c9750f5d140606581c30a011b36133823e8c37073c83942338466245a30cd10d040a1d1c9d3828b0fce1f322ebc4bb0e050c460f9923900fe055477783108b23178488e80cb0bc21dac6f786268aab22bc51645238196111c3854427919a1dea1ccc36b07690e5e241847f0d010e1646885be86bb02041e34311a446315a187c0f303b90c360e189068617032c2ac86c30d7a16642d7859118710bbe5e787ca80eb488c3b480750e32186448a42d78196387a149c07d02750a362b582a8850b02044cf4281861221d2135c5710525094603e807f13c5081e10382848363342474a8e991d063cac6c741ad8aa2152c74a41a7818e25020cfc5550f3106060b5800482fb040c0aec37d0769032e0658c1c828705ac2eb40cb819631040a1818101960a320a1c1431892032c620817d0e7a1d2c35186cf1722067c10c848d18b215ac59d8c3b18620fcc01a815d0a4615342448c45070a30b20cfc14318922e443518b35177a15545c587cb0fa21fcc4458b471862455c9868c1a8287067c0658c41028605f459a81fb084e086a0cfc0cb1882050c0be855d00a22e1a0a1c0cb188205f40c08051043246540a1418182fa2cd40fd81b11b2e086a065c17d035a067c0c080cb027506060c08c1b1722455c6188b350ae205f462485470d562d1c203889d0f7230848278b63072e0e1c1cc8a5683032cd4147817d172246140c08c490b060fcc799418182fa06b40cf80ca82fb2cd4186819f034e0c3c1858c2304a230740be826b16c62d7c60d8311056a2e446078ed11892308416b8a8f03e6287c64d82fb05fa272c54a8715030105f61ae817d03e6186a0bec24f0d9a0d7404f8c1d166a0c340cf81a7061e0c2c1538c1b02fa308414082b5139a0bbc4e546cd813e30741288589061a067c0d3830b18921b34355817d0fad186e04f819f034e3dda1aec251166a16240fd821c8623027c1ae425184a2308c59a830d061e0c446208c21181e45e4616861b20c645141238245188a2d8c29b8025054a306c46282b518392316131830d061e0c2c50f8a2105e20bcc57c461ba30a093c30d80bd1189186e040861b05022d8c5378b5e8c370c441869179185a308c10c8b5f177a155c30d425184a20a3662081ad033e0a32128c225033e069c5af8251013e05f41368f669eef05f47b3c9b505030a045c84f2380fa01fc0174ed18836160a75ac0f7022135ee387871309ed349632086d29583111c8cb488782d63492423c2630b52021c7919093269916b615d88868a4703e442345038ec6140a140c169184101be2de874913a6486403783a2807b17cc140400f865e0a2a003d13b1b22001c6b982191b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac653440f8e6a01d21abc40125f1099e8f286d283930edc572417f84ce2e6c5b2817f03920d5c64141c989e613bc0e483b7098e2b9a0e4c17f09da099c5cd8b6513e205a4632417fa62e13cc277846d039205fc0ac840e88db13bc2768f99160d105627984ef081f0edc5734267871606145b2838b04ce0c3c0b58c3c84cf0e2c1be838d175a2ec45d19301106a216c1338d8086af05ac187c4f309da27a41db89f084cf13bc276816f0e0a130a0c0c549067903be2d882688113060404480ef04ce0e2c5bc4267830203bc5aa826717020224625841925ea0df45b740ef871e0226625846d011203bc98a8c8283e34c0c63940ef945e0226236830f03e200e442080ef04ce312c27784ed06ae103c32f8a95104e20fc9858383110a3cf46538cc7104a208404487d510b6305c260816714de2e2c5f4440f861e07c401c8c4b0aa638821abc2671896103c5d6430f88da06041338c4b16da322c1ab8c8283e311b40c08267189607c45b68c8b19060c3c1abd2f5070631ca187c1f108da320c98a8c4a83e311b4625930f03e211b41878bad04ce11b4663804309362aaa187c1f104ce312c5c980430e362d44187835719810c3e1338c4b00861c6c1878ccb042e302402384151932289c5164415a44611b427784ed269e150c0339335086e1ec423d8b26861f011c62580430e36488c13384bf14ae330464c8067026e04e4211830f005d103e38d8bb083e3312c236818116f21054420804316a903be20781f101de2cf2207c46d184a312c207930f0072312c420849b0e362aae1c18ca28e37154c38d4a95943e289e7a98f3c910b312c2a9833d1042216c24d9305195e328c64a805d1975213e1c18b489083312c2a9818104ce2e045bc871b8e364c1232fc41b09e213b48ce90708937471c981446d83020e4c5b241f196ca0606625840f0a9a126c0c0803f1f5a0cf4417882110b64c140f88c9d06fe32ba0f8c49b0302312c207854d105e11b40f8837f1745132627984ed15ea0edc57141f1807e153419e882110b64c1442788250faa206c3c0882f194607c427884ed099232ec5138c5c88db312c207849b030200fc2a6833d1042216c982884f104a1f5440d8781105e416c32f8ca3099211b232fcc4b081e126c0c0854d105e0dfc617446d89e213b42368cba899301741bf8c9517c2287c5168b4d0426300a0c0c49b081e312c55584c906fa0e2c651930510ba1eac0c08aab09920df45d144c99556312c2078c730cbe2aac639849b081e099c62584f309e2210464186ff260a216c44288bf182a2a543ed84c906d62c8c1ec8b1e952b4c941b584f309da2c841ec8b1c90832aac54a465f98ee210432f4aab8936312c2078c25071613cc65b883510b64c145d6884718d52a561bf8c728937126c6128a2f9896106c5c94a2d89e613c48e6487b89de13b497986ad86d62c1a24dc49b07e6103c2b5838b09e62f840f887cb104e32dc43d449b87e6312c20a8419081e312c37f854d184a0df42b584f317122e8c1308c3488d7021c27984ef25ee2aca207c267188d0d5e1338c4b081e13c42768c791042213c23586ad18bd017622383ab06ae2c8424d851100b921ee1be8ca28cbf0dfc64144bf881e12fa133c38d0cbe099c5cd465f8cbe312c2a98369072a2d9232fc26707022e8a133c38d07020e5462584ef09da2a541338c73083628b225fc4f109da197a133cc4b072a099c1c0838d152a12fc2a3887b155612fc2a38a9510f628ba559c4ef09da4bea54ac4ef09da2db420d83911e7a2de4410885b098205b45b344bf95662a545b68b6f16fa156431083911e7a2de440d8821104e216c04484bf16c21bdc8e74a95956613bc2768a9518e628b61c88f3d194628b44104ab388362aae20c839119052a565178553105d28be27784ed07224c0498e8c82945b05ac98d487b883620be980882f20a520762a98c791ec2207428f887a944f1ab42354267872a312c513826716ca30441c68c25145a10541c88c3c945b154c5168a2e94af31e451ecf5322d528be1c08c2e8cbf197c63c4a2da63e414a513cc4b049e2efc1c8838d187a4a4c61244bf89de13b425f4a2190ae130250fc4f309e24bc204cc0950131281e64491a293c707cc13749d7837a4afa3bbc7770c4d1406911807f00fa14024e6d2230766019c28049cb808e05024cdc1cf127525d648a8f94896304b47a342e78e4a0b9c25886b88bc3178448bd24b12230e4c62a8a0292170c4c51582fb13ad236e33d866911bd13d65f184f4913f172c7ff4287a4460a1a37cc5790df116e646d867d0ad6236c44f867d263216e448584db071e0e342aa490b91b619f42b548759ebe21d46c383ff1b21236e74d856b05610b0610482c091a33f0421f48c58a9a3772443cce3110e3362461c9b5037206dc4c3489f8bca136c2b3871e90eb3d7c20084191d091a8635082648197032c6ad486b81963862037c0cb00dd072e06581ca850f032c14346c981961b2204cc0cb013118ee065863a8fe7032c43547d781962ee23c3c0cb1fd5113e065844e8f07032c51e45938196164a036c0cb00d91d460658b848e9b032c76a4499819612623a5c0cb1dcd1176065845c8e77032c600470b81962fea36ac0cb15b1040606581008cdf032c61c45ed819617b22dac0cb0b6919760658df08c8f032c5f546438196) (q (ReplayFast.packedGroup 6 0x5a441a8e1d1b2a210c9a4417f810e16a40bf879d0f4a209c44483671c2a22fc7ce417f9c2a00cc12d914902d6361a0b7c6111a9a16a42e0848916d222040b78e1d0a9a17320b7c8cb1aad050e2e08cf719a605a46908cdf19f2153437f803b028505a62d4848916ea2da47a14089889a111c21d88fb0b6e39fc7178e931bfa1154720405d8ab60e8c2a0404f801a013c1c78e5a809f17041dc93451f56004c006839d0aba11dc785400d86fa4d3c95c8330800305fc61b816f00020d24044855b0af21b1c2d181830002488c1a485790112156c02e84f309de13b41c183bf0772127c592400180020174027800d071e31ba006c001009e325c006835718fe2f32027c1690392013c006835717ca2f641b08b8883930034039835702fe05a40e48bdc861f108456041699af2013e006807306ae0d44027816f190605a463b81c98c9e087a0b4c351009e321c1ab8bc70a9605a407c84012281013e027805c8307022427984f10842111c57283b7090900360c18357001a2ce40b78b4d058a1f4c4118c13082e2cda006c18306ae05fc0068bdd0b6205fc02e8383193e4c0c0e4400d86c6060c1ab8001001a2e7c1b183570002060c0068bcd00ba1ffc3e9882307a2105c18743d183063fbc1b1400d80ba00249118047011205bc0338383005e04e41ca80f30a46003402183d11bd22f4c24d8be8801b01749118047175a2e245d283fd00190f462a487ff0f964504413841719464c0c663436383060d5c0bf800100ba32fc64b8b4f17ca05bc03380470aae33149118009175e00bc20b932283070d5c044835106c644ec5e3818310722e6c3ea87ff190d0d8e1a8805d011204145a1435786c60d441ab8c2482db105c0b6897686d33014530436380ba0e5402e8c4707062e4c617804309360e4c20b8c3c86c3101497f88b486af022402e804d0f990d460bf805d071e31f20bfc17f069711840a0417f869601745c9817f0822010c1c18351172605fc208804309e213b48ce818086a3329424d839519950d2e5c9817f0822086482a8bbe86930004614417f82fe3092187c39319290036000805d09e613bc27883831826206c413883f07a600340798363005e019c64841f19f1612920e4c39519810686143870d04d103be470855b25b203bc2a04079806e07b2000c17f000201e45a18a1f105620cc0c1c05d072a0e0c0f88c8a80f300040bf805d072a0e0c6458c73260620c44148a2d22d62fdc10b8c868013022c046864280030174000854922d64c4c3c0881b26fa0e0c5d14001800220ac3c088331036002403c8bb126062e8c1c1805c801313cc277937d0a2e153c1b0807900ba0e0c653400189e613bc2788a1f145a0d2c1a480090002145419d881b104e0d8c0c18d790342084c10c8c0683432f9410b8bb68307213c02e417f871e0172027c04f0f9a02220b7c39300b905a602e838f173501e61ca805d83420dfc0b4805d02de0c3c03c840f099101e60e4816880bb05bc0d08b6502fe13bc2768c3d06a201e40b584c110ae216c41f882106ae32841c081a1193201746594079834205fc5cf92b9070201e45c68bb103062cda1a8cb6502fe06841e88351175e0e045d88ca1082a206a1a8cb6502fe00fc27984ef09e213b40b584c110ae217442d87810f562084829851516960d4203cc1690a1e068404483ab00ce439c84c8f5108f201e41d1847316361b9c340416f82fe0da40b78417080a32ec6578409192a11ac1e88cc488d705fc0b7841706d232ec2028caf0812325404483f316ca00fc3638787050e1cdc235878110363df2235ca1f145a2d3410b8c0282df0da40bf8bad17520ff45d28409173e0f445d7816f10ae10563c08a1f145a2cdc10b8b8c881301740d043d182fe15245b2803f147a0cea0b7c08902fe2eb41b48ba907e60cd427784ed0f0e1bdc261816f172d0da61e8817e834305fc23581a106d20f46208840917590da65b283692602209c40d88c702fd0da60d0846108d605fc5b284ef09da328c5d1841502d6130442d8821103106862358b6502fe022427784ed06d2328c5d18c9f02d6105c25f84c110b620847f78ca1194a329c3638621050e06821b4c46b16ca05fc01f808909de13c49808835104e210c42d881b0cbe0da424d882f182611b428c83d10d5a1b1c3108287039606840f98bd88d5b05fc5b2882f0a9233145598bae86d32d949808827103605fc1f986ad0e122ebc2a483688e1311ac0bf83350e120222356c3f308d605fc19a8089082e1ab466287098f0e1b1c143839c8d5b05fc2a4937c8a47111c84c83b30a45197e0bf8b6519762ea420b8ab288d705a4263830e882b05fc32f8ba2861f10540b4c4ef09da2c1c356830f08d613441c8837f09522d94044864d0e5e1ca42768b130e3605a438488b7102e332488d8aca8e3705fc5b28ba31762153c1b4446b82fe0cd423584f3077213b435689fb16ca0f0c4d580a5149e178c43d839c88d702041e3836b0d5a13b4235816f13e111ae0bf833516ca319c6c08b9708d631aa0b7cb6502d205bc5d646ad8d5a0e440c246ada62e1c6c0bf833509de13b4356839c8e6f05fc5d88417198d1c6e27784ed09e62c942698f988cbf104464f45b192ca20e2289d2e918c5103e2898737081d072627984f1039111b62368bb0897f13bc2768ca317464bf464e446d998e) (ReplayFast.packedGroup 6 0x11541218bd505ee04ca044c131008b0ee487a4039815e08ea01bc0030282000c80985a115e225e491186210006165c2ce90130b422bc48b38217006e0fcc022803920aa3992022c66b15e100e62a883c3244618442a085a5168a093c260403786620fcc6e88dc31b8a35cc6db833f0ae6017c40d91a50f023c346de843d04061e147448dc905661504212918722aa0dc480f40318282000e01c80370062000c809859d0b4218842cb92230c22189430e805d0662169404480451ba235cc2a78417067a383441286f70f563a7c8c88dc8811316946e68e91058a1f3c44186df0d761bdc74f40398062000c809803925422ffa01cc039008b35e401b40398c4200dc001901302ca18446728dd11ba600e478c85210f1100de00186211cca00c4001901302ca18447308dc319fe154401b804503da1f3c44185d10e0a3922022c003202602246e140318006404c0b286210c2200c421580cd008a05141c9837f1a5639cc0f687cf110639947a58e5a808b033401883f30006404c310804516d60e4c7344045819a00c421583f30006404c3108045028a41ac5bf8b8b07263bca066c003202600c4215841d1b8635cc6e98b591b9100c628680cd0b42121409681651f6e21dc27492230b2e167448686250c3a0dfc6fb8264802f12b45854003802e0cd40b2859d0b2e488c30880310716189430e838f06fa000c08c8105022e33b466b8b3f1a35045e31086dd0c2239d42d493a91b9904162b58215085a04146c58e751aa237f473f8e931cd600d40d7410599c2335c68d8d271a3a33d41e08d1680630e2c3108e91002f0e3c00b81050c42488c254864d120211842ce85970c4a18741be83bf023200c42549129030a35347418e7102d61bfc4238a0924da279a018c031002e041491185970b3a12a4312861d0232188407c862d083200d408b87b9113a230415d4119883e122c24c4105895216742cb9223093a188491184a9002e1934480859d0b2e0df424f8d871b1e470c6c240178952005c6c8842d18aa1e1a00bc0310b3a04148a38f0b0026005c24d8118857712a4741840106fa2dc208cd03f095216742d086210b2e488c3088ef31ba6189430e83bf077212642428fab025a3f342d293a909cd041601883f3085a107c1be8105071e374c10a80351aae3a1473d8e0102d60cac07c808703b2016428d410583ce107c21683f3006205943108611071e132477984c31dbe359a018c165006204640828cdc8233059468541058c42059408283870b3a4c6420f8d0907e61bfc2a68d031a0218b4357410582ca1884684803102ca334c082811918b2340a08cc61102ca00c466986211662342c465811911124c9c66d41198c220594669816b0c422cc420c85ad1195041666e84ed01f200ec0b581190f72227468586ff118900c625481650c4218442168105232a13bc81f803116620aec2798ccf19aa334420080f90aa207b40f58b4108de1f2c29084b507ad13ce66e816b1a06100407c884519c90aee25488871a3e338c66c8cf108020aec5d944f19dd2075a24ec41f1e16005c312861d0933126439d85e715fe112424e44ef8b3a107c78580170b42165c911857d22b218f4224876b10d5139e6c78e83006a139a261cd391a6235c469584c31ad513b61ff84011b21139e25488751b1e3a642618dd0899305ac63491df1d09130e5c587d30f721f2c41f8795269212d479d44c186623d5c79790551b0639cc666800502ce115225fc155017d117e22f83b30d29128e271848482cb05940bf40df875e037a1f2c9050c8108d648684a307ca0dda0b2c3c3093610ac0b282350012055486d423582ca188410c849b085615520b2c49b08561fac310821926f609bc13b859708420f0c911855b0c4a18741c183b900ba127c154823502ca037c321449b819a1e1a23cc5a10c7111b613b806304dd0336310903f0bc20332235c6c710fe4d6484e87d688ab023c86d40cd8392166c479876b0786488c22a83931e8a033484a871f0e3a4e8c1df83b9030e156c37384851f56179c0968fcc88ab23cc3b5845504ca36ec655850d26da1a7c457859b08c241b47e74455839222bc4da83c50e1e0ac220ac5011f6d102606389d68807488c46a43fd9e6a04fa140cd731b1e097c6c0400180020a021e9c0011ed10f46000887286cf0004897436380021e3a1b0c0010f890d5e000873286a3000445c4349800221c2199c6690cf6238a198c33118da370a198c0450082360a0e4c4e702a9060e3608f1c82ff0864158416fa0f61bf20b4c333114a24a456889971986252c4318191214901e679083c300f22c4c4d189f115962914052875b206e03241dc8ae880f33c841e180790976292c4d48ad1014a1d9c81b80c907722bba03cd2971e420f0c4fb89b512fe277c493926d102a1eb403c80e9028701cc1a54079878625fc06483b913d1013e58989a313e22b2c522875b003f24dc0c88634801b003458989f1097a2bd2006cebb0e022bea001c00d009e007c730800d009e007c80985a91b86050c4408889104e1f540448dc30aa201e472e8489213e000c0f640798a8601e467f41439b86154430885cf0113097c724401f8b5215e430e86250b82488c308855d071e41141dc8fab268a4ba49708013003a007c21d8447089a1f34785826508060fcc83f8089028605bc0bf848917de))) (q (q (ReplayFast.packedGroup 6 0x125e89d84968b1f1bac37789748afb06cc1508f088aab15e421e44d98cfa13622a8c07301c9153e2b2866e8a9b33248c790268a971c3c27445439e6a10521fec1c324460ff21f2d22307c9098626f8aca84ab03043e18e8c81a717cc3f6888f1f0e034c937425393fe094c12a82611a81141e568926d16250e6e1318bd08153121c05440e381c6141a19bc76715b903fe001804d078603fc19b8f1f017e2a241c98395077e2444876877921860bac1cd4403942228741798a1287370bdc46740ff871e03fc19bc39302a903fe3008739000601341e19223017e0cdc2b482a7080623d418e863d02be393c7138d811caa392407f84050d950cde1e1839b0e8218148fd804d15120bac39c80030c220c7417b8d811caa39647248eb71c6e1aac021858f066d11e61e390c91ded0e8e1cf82ee81db1c441d140df81da037a08cc47702310a4e0948292840f004c103447385da40ea216c42d08f1066e0d5819a881b11cc2064527814a06dc7b545218ab21b2228dcc7510b114660128fba88b309b450640a784b2029a227c91d08b107860f0844e8a2f00943a2431986260c6228ad225161d13d691189568337066c3c144f3852e0b0a277cf3d0f764c42266d1cf14190ffe4a58cc3032224fc43142e7a4421a7417343018dce133449a41bb860206ec25d85cb113e1cb47cf418f88320ffc0b8818f0885139e05681e8830315240c0421fa6c64b4c2c4821f10c10c5606381bd0eca4b04782880d0b12087e7b98315043d009e2f987a70f5a3dcc449803d0c2e07ec01340d3844a034a129cd6f04a6388a1efc00304450bbe7338a6705de37445b58e6485df0f7c5b588911cb60bbc6a343df9a66371c6e1927119410f5e1b683b487631da44aa8264875b0ec41d68d728763010475843ad807634ca0aed22302ba0f1a1a0ca390786261a193ca4b148a175c51841d98ec21d7451c417b8eb64ce43fb40eb871e139c075841f08520df47b640eb89ce03ac0818b3309ce0e3c8ff838b01d6040c1e289f509da3942075c38b1ca603ac025838f071607641be80310e2e05ec10c8e5482f70e341938d4481d7012c1c7838b03b20df40188717071a394c075817b064f22bc13b89b502d636020bdc38d06fa0e2c1c78e5301d6358c7268dc102f63512075c38d0716012c2c484e7274603ac2408a5081d7012c0ec837d0062446c109838b071e394c38b83b70772488c29e877d176a1cfc774804b03b20df4018838b071e394c38b83b709ce488c29e80eb20421ec42db8f6f055907661cf838d09ce488c1d883ad064e0d041c788e307160edc31483df24820f5c10c821309de47fc29e8ec91abe3afc7618e050a8a15bc2d48cb703b2420a277c629064e0e342738ecb1ac23b147608e070b5232dc0ec85730f1a1f1c2a6866b1d990d061a084e689db38dc3588e5489cf15ac89a82b089931b143898e9e8987156c1b8403180ce00c2260c3c706de0ed20aec92b02b912766d78fc713f9126e2f980c71df6412413f44998282488c704804703d1125e11180030d8e122e2ad92ba86eb0dd451544798d8e08ec2bc857713ba16e4945446f8abe0fde2bc837087eb35ec4ee41a18cd20e0438883b7071a072438687150bca176491188e30a82083c32383b503420fdc0d28cbd0cfa1d2c2428af11d0e0fd457943a38746083a0c0d0fb2156060222dc00d133e2bd47c78ac4887b15641b8442f8be6284a215d2cb25b110965298370881f15ec1b8440d898a103a204c52f0a4e0dc21fcc3f91b4510061f68b0322a90fe6240856a87af0e341c78277071a0e2c1c7855485c70b8c1b843c184ee1552151c04705450e1e43b84a086eb242c4f743718006168a182c30706060c14547433d890211f47d8432b85fe065215dc1a31c79060e0c18e4707163dbc1c7837d1c1d060e326838f071a34dc1be838f071a391c6bf81831aba3a9c01d838b1c1e3abc4ce816b22c61e843d1888b0fa622446ec821918b23acc75686a9259219620c1c38b1c8e15341c78d7f1a86390471d803b02d61bfc0c142478af208ea121d2230a4a14bc77f423b800632320afc2f702be47c42a0824320f9084692581f326f602dc47341e39606083475c41af9d321aac74a4165883620720a2c0030bbe309c5ae866682672fb47ca4131833237ea08cd223154215e434b41178bca176427a41058eda410a065c0cb0b66091c37490e5012e007480782110209032e31085590b6647842de808101961da43b68a06819716cc12386e905c60e442ac81e3019610bc64686c8820b16cc12386e921ca025c8f08221043a0e342b293410c8616cc9118adb0392324c8268e4307224dfc1e28a00819b411c1e3408987f2125a030cc3f23b900e61ca891f24460e542ca87711a96189a01bd0191b06103472f403180c20ed2017ca7b0812268a001c003005e00dc1f9803120263e8a01bc59d000600dc01c404581e63c8a01cd03f005e167400186210b42488c30883311d16372c6c48e5f1f42413420290191cfa11e481a87f3190a32e201bc343028100be0178031a08a00c2017c3bf202644a42ce8597000618842d08037025a00c403e807f027e070c044802f0772116c08482a8805f0f0c911802f008a488c86886970e7e1d1c1ba80390b7e36bc22a88ae81130f0c91183f315420224017837500720ee41ac90d10ff2) (ReplayFast.packedGroup 6 0x488c23586c7213a1024143855b0c9a16243b6853f21220b8c36b846108fe11cc1828021135a2b4c55482cd25650086151875d07a217cc4db8a75004212cc542424b8336000c911846b0d8e4274143855b049642441cb424b8476090c1a6819b047615dc2ad86c7000647d404084610c9a162421e824b0e461cac36b86b304ca229c3b6888f04b22762125c30508461d742f8824b07a222543438685102e2a4c54c8f8d13a1108e3468acd0ec2108c1e886b70bfa0b34531443d869a066c001922308d61b1c012842d08fe1002211c1bd03722602200ce531c6e19cc54e434d9f12066a151c6870d0a2a9a125c5f10801066e001808103360e7c1e3419b8006488c23582870336027c12582190781092e14380030102488c2358025085a38942ad86c7047615dc945857b081247fc21284790451066e01280031c4a1b1c040922308d6156c8fa8409085a0a1c0cd835f073a0f1c0488721076a06940ce81ab01b64e4c12580bf15060d3410c826f054645d21a6c08100060d7c2ad86c723ea38941e389730769092e001804d00fe4aea0cdc19b047615dc01280031c4a1b1c94583f3085a0a1c7388e5b1b0a471473c419b847615dc01280031c4a1b1c94583f30af610b414383831aaa351c7548d3b1a920d3419f40258ab61b1c012863d084207cc0cd82872446278c21282a9022b04242ce40258c7a1b1c210855b1d3e000c71282870102488c20491f508d6108c08a92531bbe248c0128185049608a208ac115078e0dac44b8cbc8847000c040922308d61b1c210855b1d3e0e0c2118ddf0dce430c26a885321b621da211c1c91e8910162f984018eba185a05ac0b5078d0fde2888100869f157c2ac827707261c7a19ecff9078d0c3e62686cf1dc60ec47e0430b8b3e4e22172c1bf0a590b161ff85fa84b31c8c3968616848f15741fb42338dca1b8c48a89928137070c149893100fe241a029c73d04663c8c4e5805280bb017436184c28127024c04d83b482d33c8403c804f253e05a445e89de83cb0204197802883bf238c0144037a03200dc730407b80861eac08880f30016001420d8eb50faa0cd416282470aea14d403d8e351bc6106c1f983ed0876111c0ef88371be60d3c6f341df87e619240cd81e5042610042ce82e480f714d42ba824700861eac08880f3000a10141f9830b1d6a01ec1538e2b1bbe0a9c99e81df1c4e382c18781c903e626d412c8e2f0e2a38ca187c63d0ad20cf474f41dfa32e11242b48049042618f427a830f1bbe077c0f99179243209144e98751003a13245da407b8faa0b1403d87ab1e52001203dc535048e1f5416280430f560444079800b000a0fcc75a9197061e10ec03d8dd7087a375203dc5350f560014021811101e615d412387d5058a0c2c1f98ddf00f613446e6407b87e6087403281e50c7a066c187919700f604e4791807f1b321e649bd8423115e26d22cec1390c763c8a29ac7d5058a1eac002841100863ad419a85351b9515d63ea82c500861eac088800b000a104420d8eb50f3615d42ce80771a45167603b859d19d515d612387d5058a010c3d5811101e6002c002840507e63ad43cd85750b42010c03b8cef19d215248cb830f08760d3c67345a18f361eac00280431d6a044400582470aea03cc20283f3054e16848cb830f087601dc68a843d1a19168603b8d0e8aeb101420d83f3008638d42ba80771a4115d602183ed0876111c03b8d291a3210f62a4834f8ade0d3c3c0881b26f9091e3d5830b000a10443ea82c5048e08646e592230006106c6e9846b1b99091e021879b0f563ad418580050836044400587d5058a000c21e824700ee4844685846b054e344a21ec0430836104421e85751a4616761538d108aeb010c03b45359c5a413221ec07719d5091e123807719e5091e123823b10fe14bc29885350fae37948c08cec8617105c0024287850e000c911830b25620e442cc89dd07020e340f9852f0ab610f44778119055218dc218443d850e000c911830b256207cc1ca826d0ab6166495d8381072227742bb85750a6210841548397223601fc03e877d0f62164a185c43d0cca03ba143c003050e17ac15ad2230615080e15a82030ffa0b42247c38307690ffe25d83fe85b30e9c319848f21650006040899f076e2a7456281bd00e61d942ce80e91e06204c80d87ad11261e9c41d8f730b4229d4464803d1f0e44c42a281fb1dd21a0c00086fb05b21f848068ae28b432b140de80730eca16740748f031026406c91184df153a04ac88785a1131a136c60690948b43186454e459d89be2a7403980c7019229d41db89f9203a18645264591800623a42c84255895209522cdc0032471009e01390008b2f1d940638027034d050e3b282fb203a050c9364595902a0c543d690bc893316e426d8efd137d0a2e56782ff13e9055e0e18ec7093104f6525894f027a1e440ab828b16e601fc273428b89be4d0c69f413d95a21d8452592c10b2a204403987fb027a03040c980c9018e2bbc54086030c2a0a2c55281fb059a44022cacad10ec24b0440a87ad037a03a4568876101922bbc1de8b1315a2292c96088150f5a407407290a113ee027c2548942827b1d8409e8b1309be165209ec76112de04b409e8595926e27da085c299021512269af8b7f224e36a2126c29904990e8637c84c281f303e424483a11441)) (q (ReplayFast.packedGroup 6 0x1a1c52d83f712b2052c36d83b7158617c406483d306a20adc40482dc821f184427e81bb146207cc629833d155d03363088061017229ac5678a970d0e020408d922304c2137c0e180e3037e0a4c06081930192259c5618ac7246611141a28721019a0e0c0c24061817229ac040811b021a2b34030826109be070c0aa809b0952139404f8f0700e64822030c0b914d60184566810d80f2000c9b94061843e288c04080b914d6043c5678a970d0e046c52d875d021a052486481fb076e0f3c03084611c0619f40a082171c8501864ef82070d0e24b449791dd00c2219443188670ff61ef478180e70322064c06180c50fbe0afc3bf829101ee2abc0b990211f7d052630889df040e24b44978081078e2b0c0e7893b0be20324230847b01ce42fc56387a90f4e1eb42e285c9024a212c41d834911260d8c221825902920b6210fc0b914d602049118591100e0e5c1f081fd159a2a748aa83c7021a16e4957410f813e2b544848a30821b184404084db079e0f1c0408acf023602e453581fd144601a425489df1fe6218c43387bd1e06149c270808102363c1c496892f153a380c281810f021a030c062877e83fb03740f988db0561038e27e8acf18a21d5407184d302a9058e03c800321da0e0c81440b9959e020408d8279018e058c13081c903fa1d7c62881c30526020491184d31f3202b405c8f35096e0f942678a9c82c7058c56680790102046c0638acf2446277c10f876b0b22288c034822b20b20f3c17284af09722b244588a9c8457058c1df8acc843f058c566821f077e2b2a10fcacf18a21d544ef80810236031c25d821f013e0b9210fcc5102c62b3403c924b0102046c1ff8a2283fb020408d80c7159e098426f875f0392038e6ba809b015b070c040811b037e488c04f80b9015a2394273807308c2038a0b1c5f302c6098426f821f03922b24040811b037e2b3c54b868714b631446ba81fd0d62464a10fc081023606fc0e184d31f32431c3f5809f07ee412c51141638be62b3c3ae8a970d0e24b449780810236296c10389df043e2abc1158a3102e231441188ac902c60f3c0a38cc284631b640a6823082c745c40b186f3098e0edc11284a515860d7c954422b93be020408d8207159e01a41158c510eae3f2456183b7159508ae040811b018e17cc567875d00d2087c55789df0dd2094c1e78d9d179208ac70184a90b824e8a129c76d09b61c742e090be843f277c040811b043e415c511421f94b6020408d8a97159e1a1c3ae85f3040e277c0a582310db62b440f985eb043e4a8c54e421f8102046c06385f3159e1d7454b868714b6081c4ef814b04621b84564853f079e12e4234892100e6087a118c0c706a20f4c3f882b9038905c613492230b2207cc91c8d590ab60d3a013c0810236488c16681710462288c0f98253139e0bfc1788c511522164493d8269004e0f8452f4269a44609441348fb284a70b340b882311446020408d922309be1f740ab83cf00e61184030423185f60bf44e781c918a105c6166890f12261d84040811b037a3be481b88150322030c06288690f821eb407280730fbe1dfc0b883cf069619120b8c4df2452273c54e810d02e101a656a80a500d1081e0db81bd13bd042e92b8c430532042c2428421055d080e3688e430ef501e62f183950722061431185df077e0c7479080791ca505f638684f6820f0fc40838642827701fc04d8f21195a3baa094c1291e423942094cf2109da13fc72940db8bf2050202fc6a30086077489b8e6d1d2e15cc02f82a7040638c2036c06d02820cbc02591ed027501b60368481051901b606d806d025204ee09f81410da23134096933502f904a65d5814080db036c080838b27360204911847d090215ac1c783ed071a0f1c1be839f00da008435f86c50ace18fc89a88771e224e4c4718387054a10fc2c982d50796094c7ba406d81b602041c5939b078e081c1be847d090215ac09d88771e2204a4385872100d904a6040939b078e04a48ea8a550769081e1be848108fa0d0c89991d50a4a0ed4018835a81b70e2c9cd808103560cbc240856b078e034406e80db0276012c1a1913311ba149492b415b83e6236c2ed828281ab07cc50580bb0462056c10380d48803178c0c643f7955e2af41668a90864f288c19389b487a3499c309437b8cee3b4a0ecc76503b228ea1a6c55d081d0c3e2ae8370860b00840a042e3889619242be42c19b1637f474985831c5d0a8e0068b2c84d30a743748fb91e45092e0408b1113ea269c5678b150286292211ec769061d009e3b280c7004d08ee93e926d085d02d605a83932735066e20486e504d100969578a9c8043000c0cd8021076e08ec2bd8081244611ac2ad86c723ea009421682870a1e1444171824b054608f488a837b073a431c99090db25750a8e12580210476000c2ad86c723ea427420482c084971b1c0019223004a092c0cd834d08d610b40f9824f08fe4abc54e84568497156c3638003004208ec2bb8e628043066c363800304961b1c001909d0ab60204911846b03360edc143909109be00841a68409004a10b433e88ef05460c141cbc1f305510c164de84008547424415291db07ed00860cd8003244611ac7128f5d0041092e84e855b072d00860cd824b076e0082125c4df033500860cd86c7000642742ad824b072e0d340cd80030102) (ReplayFast.packedGroup 6 0x29ac4c79237203a050c0398ab114f50336040804f019a2b344d292371e01033604080cd20ae265a066c5f3044e06e47bd8f05101a16247b9821d03f609f2056c6d70e7e00540278017010204ac77486b903f6033450a8a471312292451881d9061217cc0e283bb0fda01cc1ab86a70159033600a873f002e1ae44e9812b0102006402780cd0bda386a066c017010204ac1588019802e006406680cf0d720a5c279873f042621dc17440cd802e013c91180d31b023954066821302822ac47db824b0d5639640fb936f054e1f342428e271c920fcc79c40cd85663f146fc82a71cb203342a386ab04d633f2069c409042a157c7b140cd8566086410985390199033e77581c9195103360758e551c9637e47248d811d6e07ba00cc015009e488c00b8a15148e26245248a3103b2090c0fc80c7037a0dc400c829705320a9c7218461015a01cc791807d0b3a03a4004813b205502b65188ab11f6e49e46d040198586084c0a0887715623edc2308fcb1b41005600b8205010209e4027808b002e006410287e7025644340e78747015a005431d8d92815b08143f38f23156101860308017040a13f402780938102022e86483c680c313f482c804f002e29f45358a7f0102263c03092c124da204c23080cf0d6211a44478f370962096453a83c907b2270c2488a7880c302044c7812b00c23edc280815500e60952030ca6b00c2270c17d82f1142a0b9c532404f802e013c04580ad019a01e406980cf14d606fc095922307861914936886701263c0c03980e901ca030420a8061058e164450a40d3800642e47f440cfa46a29fa066c0ad077e005c5ab8a7a815b022c1df9059002e04ac02792230786031c05680cd037a24dc067807300fa01fc77d8f0310ce034c0aa8799094607a2069c9f513da27c42338644819f022c1df9059015a031c1e1804f002e04ac06689371f6e27d44f689f108ce024c93640cda0b22b3c5638acb08ce06fc28588671e0603a407380731f6e2b52056c08b077e416400b804f000601e40568acf158e2b2c23381bf0a1644744308ee91ee607ec06783b9158502b604583bf002e013c0de80c720b202b496088150f5a03a4039859b13fa3682056c1bd20b201e4049807310be3c0c43380ad0a1219142548af102aa4e8c03040ad8006488c03c8a450b22447410891c8812704ac7db859b10ee01848078eea81170efc0278003244601e41e18017132e268c164808b131207d40f9911d1341022e936897b05fa0bec4ca89a902a225fa027c0171606083434f8f830786022c0278acf14d62b2c1dc8997160607ec5618c71019e11843f7886923b9022e1de9142809f02b400b92230126000c03c80cd08c211dc1ef90ed009e309c301876b0d3e2c0c7a0807906aa144c0458649140a15a44a4404f8786005c030800d24da07cc02740ad802e488c03f80ad019a002462140cd819a005a056c0ad019b0ee463840ad9606084c03f9223012608341058f4100f211dc09c80ad05c60ee430f40ad88ee118409a869f034a117c14a810907de3c8c2ce809904e23bd44298f211b41024e581820d041604d434f8f4103863edc09f807f0a022fd422f829502123c8c0048c188117257c078406192b242047904017802e018404581c91449022e04580170102046c03081bd244602b482c83cf003e42842848a2305e2219c0f9859107ee49ec1f082690126165c04f80d2815b02b426d8016815b018400b8155144a022c040811b015a0edc2dc8b5b077e032491b8937144607cc77e8ddb05e20fda056c061002e0554512808b0102046c82c83cf003e428451182f102e20fda045c0610952022c0aa8a248117005c03080810236022c06380c90126043493d8b5b03fa0edc5118143079d022e00b80610102046c0459059079e24dc25c8a23100e2a72045c01700c2020408d8e9b153a0efc2599237126e288c2f5853f0199005e040811b00c206f46288017004e289466488150f5a022c1e78093018e02b425e8a9d217a48a2056c0ad18a1033654f82cd161502b6040811b00c2005c04980c7004e289466488150f5a0bfc3ad81bd003e03a4511807303e6166c18a927a8127313c53f408b80c2009c1958a2480d301cc0a040278136488c2a184df079e070c030875b244603040458973015a3c8c2548152802f01843ad80810236005c26f83cf0136027c01380691e8e3edc20a846100e603742208aec80d3005c802809a802f018400b927b0102046c04983cf00d20a2c4fa80b9076e2bb205cc75b037a3be440a883d0f5a17c4896818b1e9a0ea480580a30b8e3eba034c061002e49ec04983cf0102046c91182cd004e273c04f806905fe3324511880d03e6035440283f720ca0edc1128a9b205e09c2049c09300c1005e0308079000618143bb83cf002e024e04982cd0656273a049c28b032a27d200bc0030c0a01e43bb83cf00c21d6c040811b0136027c01383b915da03240b1801705c90186040811b244602e4535806118a203345668079000618143bb83cf021e277c0e180e305260304064841512ce3fec561812701b2024c4758f2307bd043e566892d125e0ffc1628a3108022aba066c081023602e4535806118a2033410389df021e2b2c56792230292035451180690eae4af20a4c081023602e4535806118a2033410389df021e2b2c5678755152e)))) (q (q (ReplayFast.packedGroup 6 0x2b82011c079244617fa008c0a1004e137c9cd801115ee008c58b83b7098e047a011c0a10046009a050c02716a6009c06c8acc804f004457b8b15004e27cc88d8acd01422c3c2348fd31eaa3f446d68a4701a6005a050c02713e6446c56681b9162a004457b80a3002e006400a8a7d01aa027c24c8b17155a194c25e8cc902f6203c584889b12720282051c02713e6446c56681b9162a004457b933f16021a142328bcb115a193458b84db0b722f02013cb1500222bdc04084df038626945879209174e11a4039844115d6009c88d8b0f00222bdc5c784b709562c5c82e8b08804f009c58b8ff10146005a013c0a32236009a051c0110386137c9049223025604fc7ec8213223602b2050c0cf15750046008831b039a004605180a1162e2b3400880e105fa1fac52340e182422c3c0708b09095a03ec56681c1002205ec55a80eb0c9a118421c40fb814603ec8ff80a081f7048458780e116122c5c2568acd2446027c45d80bd148e0bf455a846111b102860908b0f01c22c2458b84ad0141028e0e48081134a04845878acd0ece038458489f3253a053431a81488023020400840a1959a2ab4850401182422c3c4d281bf01c22c242708b170db21d642548945128e0f1c88584e3073e2184431886710da27cc7b988510f7a3c0c40b814d25ba124c16292631992291c55d88b3159a41a453e8309018e09ec1b080e701d209fc02c80fb0142028c2fb80108243054c7c48acd09be27cc0dc80e1161212d417f8cc902f6205423f864d1016498c1e4843281c303842068b01098a048c1db8aeb0192050c4f981b702e22c5c0a88acd155a0c0c3ad8cc9102a203483b847f0f5a20f439a9037126e3d3423880a1014601cc090835f03e104864028945128e42341d283a714fa0d1c2fa8c5b1576052c8328363045a04843c5417181c21b9c26c41539d362c5a0a8c1d501c1050e26f80e1824603841e384cb02862c5c0918b0f128a251c267902113e60b1455d414382860c0456641438626050c0a88925155905460a18313124a26140a4c807148d050e587926d214212a40a18149162e0dac7cd83d901b214520a4c14302462c3c0df87671df220544348cc3099e27ca0a1c12301c20f1a091c0811349047e58489f3096a1b640a68aeb0dee25144a380810166269455181b70192050c3df80a1014a028c5a98acd0a9a05ec0ff905f0caa048c08f853b1e95050e5a98aac827701e41db8028823719f489a40e580f6209203ad01f16f6274c8604039931613ac51b8a190d4a2962016cee1077200e4974800318160d148948127005a0efc03c83c300e6046c4618627043a1d4c08a800f01ca0f0c03a8a17131101d63d38f031076204c7b28b9c80730ee41df80030276049c89492e9023613ac1e190f50b0213c401688c32132302c03c8073184e43b410e8337022a003c01c84a9137601d44dc40398a12219c7818a16805b049c01c802d0286071c1df92230292070c0a8815309d505461df8039038e050c093814914b228dc3b083c300e60ee4072414982860f0c0938039029218440e38341005a0efc91181c302a2075c0a9c12b0fce428c2808f231fb206940048f3e82a3070c093803902860efc24e80f4829300e40e3804f077e00e40e18143024e12740df802d038e01cc21a80f51f9e1d7c8ee853926d611044338a331e063b6c07480c7142500e6001807d00fe00e4186402d8136011c0329223120a00b20a1c0790236084c0ab82b10042072413b826f0622018a08dc003249904560a1811b07e615ac6f1811b07e6084c03c911d1dd2050c09b9223055a04544b5411b842601e488e8ee921da050c09392230236316451f841d026e0ab4615825105d60a742ce411b809201f407f830d029212341098079223a3ba489481430236049c1df815127160c9a0a8c4a9153a27120a4c21300f24474774912921da050c08d80ff024e0efc0c28f5b064d050e08d80ff0426049c1df8079054e44a47e2809b14060c9a093d1290006049c127922300f2359400c413ba3ca0ee48a8847d2131049e12780791ad203fc69b411ba44601e46b2410f898e430a078c07f084d039651b898b0596293a071c41b0aa63ef45f840d9a4460c4c06c89f301c60bec1788aad148e2f5c55d40e3961e0c4c7ef90a108c212a425d8b170ce208f206ccb0f062605dc0e481c315762c5c9c6806d05e62c047ef891b08c20dec57b40d581022694063831302ce48dc00b89372072291c17880d3955a0b9c55d40cf8db60c92056c019002e070c7db8ec705520a647914019802a013c00b808102560bb400c80ad142a291c4c48a3103b2090c06682b10552130c14b8299043a088c93c8f23041601fc3cc40cd837a031c2ca8ef8815b005c0958081003203340568971155d02b605680cd002e04ac0408019002a013c91b897114ca3c044ca40ad819a005c0958081003202b400a80d3019e25c44ea40cf819e137c0e49203157232a406a40cfa0ea277a066c0170256020400c8015009e0b5406780cd01a6036456689df111a072456840d9802a013c04080170256006416a80cf019a034c11380d501b22ac426f807313e625fc0de849a81b3013c4d18b0f062a06f4039849a81ab02040e0926d202e118440a814121461eb403981c31df625fa069c9c309be018453d40cd8102013c00b80cd14fa) (q (ReplayFast.packedGroup 6 0x488c2ce863b048a0944194405f87260022022c02704320112004c219004e0024022c1f3022900260228d8b042637f410c8e8f004e3904070813901aa0364004911b00ce0fcc9578879054e148c71780f700be005a033cd8b1fde20946c583c500f50116070802701aa036410c922301ca039c20b83c5073a019c04c804481cf03640728d8f1a5a012403e922312660f146c0826301d503960248027027204dc03e80d9244624cc10983c501ce03946c08d2d1afa095c075c1f3136903961098027027204dc07380d9078a038410c838101c9039e31d86cd25d9039620b80e701ca354a073c41701ca395473b8c8f165503960728fee81c3012403e80d501b2488c49980091cc2360c07080f7054e38a2070cd831a8e05ac0138ea9026e04e41098e4902221ed43cf8fd51c2218ec0f9839b1cca08fc97640d9804e01240aa81f3017d019e02181130f6e20847f7833f1d290026013808100ce002402481f3097d019e06a911b00fa0864013804904260204911893300ce159406c847f08ee120421b83c701c203ac073829e81d7488c08486491256077a073cfc5002d03869119169076614c43218161020d036606a92a115ee084c013821922360124040922300fa24cc03380d909fa4cfc63080011afe0a7c7208d4307020fb40b58e3b01f238f206ccfd901b22a746bf8e411a8605ac4f540d9a44647544c983b10dea116a033d2a10272020491180d915ee0e7404c8f2301c20f1c7ec83af06d6040414f8a9d00ce23441e540e181324a84241850f076e00047f092c915f50366040847f086e0f1c09c9223073a0ebc04c82a11e450356013813900da060c88d81f3003102fe0408009017d009e10c802681a73a2c6c4839b1a9d009e0f9804901aa04c488d807d0426009c06940d580fa488c273830c81a703ac6c08df91caa38dc7288e490822010c0c04027809202047908fcb1dd64d9c1538cad003229bc01340a3a44623f48f283d6811b1bfc0b58f8080cf0b04747402d8562034c911802d1b4e019c10e857903360172033c0671ede4ba49c792e90b0a019c069802d1b4e488c1d5808d07ba19e477693070709023697480d300ce111c098802d197a494c154406781a600b484a812d1f22008410e858508be034c01690951f22008410e808d055100b601680a301a600b40aa911b043a019c1ed8477065e10c477280eb0ace237c7904067843a4ba42c280d3005a4ddc99f812d00fe019c91190610f5e0aa429480d5011a069406b80dd021624aa046c13900fe488c08086431e460784046937b141903569bb8bbb0b0a04b4911832f1e6e05bc227851700c63fd2069d335215e0872016cf6f005a488c223933f02620aa41ae835301a619d45f9823524a5034e9118f6f267e00b4154810906ba3c8c9bd844702aa446c06a925306f20e7480f930705ee00dc06940d588a611442238f6f0c7a0f7486c867f01aa11bc0f9911b096204a206ac2a907e6488c88d84b1005a3c8c3be835d26f60d4c471815f0b26034e70d8db0815b019c91182191ef215e499a817f0ab6130c10b8ed90d862c0c051863d0a82238c36a85b50b5e16fc37891550551028e99a857926ee130a027d3350af24ddc187401180460042017c6530d0a11945f3402783e6080c6a14023877e000c0518079223a43b401180270626013c911802f01ea22f423084a9015a1dac0a28f5b030e2bc42b4845c815b009c0118313009e028c1e180ad0046009c051802f0626013c07a88bd095211840f980ff128500be05181f3005e0724589802700460c4c0278a4505fa38da017c02700460c4c02783c3014627c401780ad83e605a2017c02700460c4c82c804f0786268c051810d005e02940f98a4480eb16f425480750a79028e06986f70146008c0138313009e049c05684df038612746da40d3877e028c01180270626013c1e180d301aa07244d48b19162603d4230813c81ab000c03c90ed0046009c189804f24460f0c0b483930ed632d2069c023004e0c4c02780790c2239145c181eb1b7d028e03c80a320f201e448b80231632009c189804f078626a40de80d31789028e1df80270eb601e412780230626013c1e180a3013e03540c6802f01b20e3c75140d9917a1c1425b838f1f4d03560138079122e0c4c06a914d12b1035603c824f0006184472b8e551b82151428e40d3902a1eb42a8859a814701e413b4027804e44a405189df0786265c568807901a628c40f983bf07722b2c561907921c1034e01391290146008c027824f015b0f0c1df816881470ee48a683c3004e44a44cb8ac301920efc56580a100462b3c5688755009e28c40568ac509c6028c6ba82e5013e0612056c7550d12194c45584b70e56137413182e4814705641e19129132e2b0c06483bf1596028c4a0809f1e7d028e1df84d322520f0c5658023159e265c781886723ba11840b18942814306fc1308206804f41b403c891714620efc0868a6b0786265c0638023159e2b2c0df80271c0647744338f0301ce072456a4027821a29ac01183c3132e2b2c82c83b9158617f40df8309159e013c270802724662b1c8ee868515fa21841a4864d0dae482a013c10d14d60f0c56584e107722b0c23b83db004e027c4a18ad4804f01e491184e11b3e0f0c4cb876b06424e543d38225044e20ec557908d0dd217541af90110d36) (ReplayFast.packedGroup 6 0x72c1c8840b072a24f42d9835d0fca446c2c48185087201e42e08af715ea29d44c692970be60f444f091a080370e440188079005200fc2b0801b0012473c1ca8458803700c4014801b00f200fc2b092050bda036a01fc03100520e541c8803f00361b44230838d00d6193c06b406ba54210dc5a9906715ea49b4562401b807e00c401480792562006c1d9806a803700fc018802900f201d488d877d01ae01e48a985630036046203ac03100520e3403c92b1007e457c06b864f00e242bc974839107020e5403a8009010215842664081801210dc36f850100fe02241e5407580f200fc06b90af089a00c4014822312ba153c53093711e5900fe01f8391072a061201fc38d072a01e41ae8081073e00c40148391070201d47478d511cea39ac73080870a9200fc19d881b0f02209c78a917706ca341470b85a5239e09248f08563012e190a03ac03100520e0403c8391017a0d740408d772562003429e807507e6121c07b856501d903de03c818d034a03da076cea9156e0ce482a881b1b8e25a46dc40bd806226d40188079148e00a42e08a4b00ce29141ae81bf097602047ff85f3142900a6076828702fe01e405e80ed246215544b9802881db01e41ae810d0102035c07683910bb2179405e81c900620c8c8368029034a478465e8fa91dd6395471b8e591dba394a086c07906ba035c07685d90bca02f40e48031215e16145fe811f01320434132876f022e192c3278e430495045e2ec85e501ae42bc08f8bfd006207241c880ed00f20d7408682650ede161405e88f907020e541c6885527163db4707837524422a72086c0d700e242bc47681c081db17940188079041e03b431f835d0c1e06847c28368817b1da405e80d70bca176408b817d027902f60188079056a0e440a18186817741b400c403183e600c406b8287056100c60dd81f3021a00c403c85e90bd635641c68065024203fc10487af05620aa47778e9f0176146413682a5046e065205dc5eb03e6093c05d80bd0712049c6fa412183e604342f485eb0e05046606b817322e5043601881f302320e3403c835d02d2035c2f485dd0bd6093c1c88381072a1fac0908a671dae043401481a50356366c6fa800d025205ac81084a10cee455428d410d8b0a193c23a810d079504860f9824f07e60a8a08cc1f30bd21774351824f0b320a1c07d862907220e541c683ad0232215447c82aa823331d473391390cb63f8c6e140318242093c03c835d0bba17a42f58141001200c4001828700fe01f4771839107020e542058185025e3b5c1e5832f023100c61c681210cda3e540a0800900f217ac1ae824f07220e041ca8185006201fc0978df4824317a409080d70aaa01e484e815d00f204ea090c1bb00f217ac88d877d0242057404081c50e8247d40f99040838b01e42f5911b0efa06ec0f281218bba4ba485780710b0a04840e083eb01fd0706307874e837717742f488ee82e7035c0f190ae82bb01e41ae413b865e0632081c60d0275035e10e80090441020630780dd0101013e8f890a90131001e0b9854a80070df402782470206000c56f838f071a15748998409042e432402583f3043232241db815d0716035c778832f01e609dc1248ef5136a001c3f4929481f3362c1b98d50809f157410c8103226612041c58599065e03e408c853701ca08040274119823203ec99a91f3076903e62cc848106da0dbc07d80f907c60652072c09901ca0f5a0d1c309018e0d8209dd2230c110206040813a8073020401c40f1a44603c20cdd2230b3900a60408028832b488c791405da44601720c8c0810679014e9118052831b020491181de830f488c11e4181a44608ca0b9d2230b1d05c6911857c82df488c38c4169a44620b20aec08102b9058e04084c08267488c09941618102115208bd223022d057e04088c281df488c0774153a4460cca0a8d2231eb1052691188d6828b488c30d4143a446148209ed22315b504be9118bb48253488c34c4127a4461ec2091d22312550486911874c823f488c6d2411581023d12089d2230fb904469118c0c821b488c24f410ba44607a2083d22312a50406911860681ff488c48c40fba446245207cd2230cc503de911837681d7488c47b40e7a44623c2072d22311c5038604090da81b3020478f40d5a446233204ec081132902669118540811702044be407b8102260a037c0811351019e040898880bf02044c740498102269a022c0811321009e7428e93034639ea004c02700121434033804500f6446c3be82130102022c1e3807d004e04dc09c80492446026423b805f0b3a07cc31d806f05ae48b42dd812f09f214bc350405f804e00241bf8391042601ec02f911b08c2012491182731a6a3f3c0fc809c81330204022800906fe019c03d83c700be01f40138049090a022418684e8811304dc91181610c860ecc49583e726b6129a03dc1f3010201140138483078e01ec013847d0902120c02f80090432012491182a70d8a4db4416809b04ca022424a8a830c8501ee0408045004e120c004837f0426022c23e848100ce017c24684a92236026c274933b05ee3adc03d4067804e002410c850d0722019c23e843f0e7e4db44d7407b810201cc53a8af715ea24844cc4067804e07cc1098081008a002489290c900ce14342708fd90722446c02f84611a6a3f3a033c1370272))) (q (q (ReplayFast.packedGroup 6 0xf600685cb002100d67c48018803f3cc414782ae803b01b4029400d802201bc0068b1309be073c4fb803515a21d9401e8483273601b4254801f149607cc7e1801d032a01a44ac80cd1502014e081805280d304cc7dc401d801a2c4c295803c8027004c00e807d01d500f60068b13006a2b4401e80110eca137c0378017003200540f98a81019a42044ac403d806a2b440378011001a2c4c01e919b076e2bba01ec589006a2b440068b1309be27dc0378011007a2c640598693076e2a945828aef024a065a01ec589006a2b4403780110fea20543e0881110961d940068b1309be27dc0db803d00e648a457d92391962292c7908b05014a007c3428465012e2f2a01ec03515a201bc0088765001a2c4c26f89f7023233ec80e83350012115a01ac00d1f122c4a006c03500221d8c03784fd00d2120404289f7001a027c568801f0079027e5a98034810b00d43ba803500d211f4582848115f601bc00881bf02ee2afc2828b0d02b2118427e850714524e4c5b980ab0952027c0398f0680d300d4034808502ee2d4c56890a102ae28a2042c06f028201cc00880691e0e00d44fb80a516a600f2034c141006a13f42548069001a2ccc0018bf280d312a402bc3fd128500f652580110ec601bc0df84fd12a2253456890a112b2049c0768a80806b2c6401e808508c225bc23481351e6e2bec1ec8b0d006a3d1c4fb403d807a446c00b403d954a2c6403781bf09fa00f4540806915a2010c06e81cd014e477402b88670326047478180e9036601cc43b40a788c24b444b74069807a2a0458c868700de06fc27e80a910221fec034819301920af45fc8aee80d301bc00880f508c21d8c0349110807b2c64008876300de06fc27e8951129a17cc06380b115a202a4888832d13ae401c871880d0b16163412d8f73100a029c01e40b1963202c4230896f025a3d22058c0110be61a1c183876300de06fc4a8894d23ba02c46ce8ad710ca21842c5858d11460d2435a85a70c563d3a042c06f00222c648ee886d102e21847b981bf010a3d940588ad10b12228454080c7027a00f2042c06f00222c648ee8867111e21847b98085018e00f40a18404810b2a04450806080af1a1c03791dd10ca1fec27e82bd03f6024a01ac16700221d8c03784fd12a22534257937510ca218c433884b0f7a3c0c02b80a50d16149c78382e505ea1e4403980350186031418f8aa516a607348128b19025a48244b78b0507e619441e6912080af01bc008876326ea21b440b84fd12a2253452580571502010c30780dd20662afc7c6814680af1d8c9ba8867111e3c0c43088051ee621b40a684af037e17cc06381a3007a3e1c0d389212262464c02b85710a8a02120a3d11b15a1050e2c4813d83f6035a09dd2af251a4a82011c023091504be011842a80db008c03640938046024a05ac023016904a60118af6824f008c0c8411f8046291a03ac02300e903560118c88816f008c84e40a980460c62046c023248501de0118a6c80b3008c5454055804629a2028c023138d00ee0118a62800b0014013c1e70561001602880270076372c6e98d73016e36fc002838f1a65001620986ab02d600143dc889d0cb21bfc1c6800a807701440138dbf1ba61aac2a3838f071634cc6e680551b92107c1c6800b0dfe0df46e38d73252a00ec20c862f0cb236f444c9253104e02a202ac051004e0e2c6e6838f1a6636fc6e986ab0a8e374c6b98b471fb6234a013c0090ad60fcc02a80ef071e107c0138d5719a635347958d2c804f00241c5805906fa0e3400580270d5601da013c0271b2101de37f808d1b0a361c2d4862d17de3c9c32b40599d2634146c58f2b1cfd01561c5856b1c82015471f838f06fa107c6bf8d43057638ea02ac009069501466e780ef0ad60e340058fe50012341c74b8429083e36347478e81006a1ecc72a402787160df462c80268087008c1ae400b80aa03547458d8f00823424722803500a2399402188250f36460403b8e6f001601640ee8dff1d32008474a8c7b0c9e279474140519b1e0104684803500a23a54010821518b212346ff8e8310ea01642b640518b1201440208c590f9a06c202ac0d51d1601046e88223008234246c780211d3244640cf840700aa016c741913f1cdd03561a58041801237440208e651b1e03546f08e8a81ab0354020c0231b1e000c74a80091ba201040d68e450ffe1f44400811f1d1644ec09c81af00da0b4c168831302430acc00b411f801237440018e951b1e1ffc3e987b900822e841008e8281ab010c41287d51b1e39940048dd10aae41ba021ce651b1e010c79e8e9900423a5463d833a816f0e2c6e6405d8af2102402e40ab9f6e02ac05b80d4817b0084158403f849e00fc2ac80bd01020dc201fc3950da200fc127856301a200645e141199c72045e0c18cfa821b166434886d2814f0164042c5ab010a00cc03b877f0f261e5c79287c9014e053c11740b19ffa474c39880b081ef19c43b489b30302161a077c009028103b60a38508817f011c05f40cf85f2033a06fc1370335036e01f827680f301e45cc40a1837a028204ac09501bd034603c91ce817b01e4958409782f2063a044c18504510206630801a80eb03440b1406b8e221c343a1816e807f3e2400d403192da4b4a014cd331b9e370c43e8dc4803700c4014838d00f235dc958801b01de) (ReplayFast.packedGroup 6 0xbfc0bd8a42807701cc6bc8118806f00ac02681e7076e0ac4154863f007600dc6cc846c807702d4040827680730abc1f68bda806f00ac0e78f89049e01cc1f9847f16d6428c00b8118805b01cc5b5803f023100ae00d800103ce0094015802d0086001489a913b1ede046c0d4838f06fa0fcc098902d200626e407c402d804a000424487cf1106006c0f38661005600dc37b80f70392002c02185d30b4a0ac4951815302de00e401683c10122038201cc3f501ad00de012800109121f2c413802b003600e40208043073e0e4c1c18155004a038405f8161010600dc709836516d6396a01cc09b0056079c88d8f210bdd00ae01c838f0002009c01d80d702b600aa01dc001007202bc00d81e700560aa44f180d700fa0654134824c805700e40578001032a03cc013801b03ce198401583f300c6278a01cc01b03ce09da019c025055e0bbc8268de30212037a003c04b14a204e4036400183ce01fc00085990b3e003c01386bd00421b0c0838665065e1b542da80330cca041c33b808100fe010c1c9810101ca4e0407389cd000d00ce010832f0102010c01680e4801f073c241884d0d1e04fc1c9837f01f6039c36a82b08003000c05b800f009a073c99f800100424ccc19780f109ae3fdc32e80318e6a3aaa007c01b001e079c05b8409004a01fc2c480730086009c010855b0986023402e832f08e615dc03a848f0292042c13b81b5039a047c01c83a101a608ea007c2172192010c10b8001004202340074001a67e3e24001800108fe1bb2000c1e7055e009400183ed17b62dac09480011c7100ae0f38331004a07b43f18a66803f00ac7c4801e805729ec015803116a6007e00f8a6a805729ec00f911b007a29c200fc02b003e29fc01d8a7a8057013426f89c3001a017c0dc8033005648a40398cc9102a1eb47a6814500a2484c39a83b7021e2a12019c04d003e2a3426f89c905fe00ca015ca75008a013c04286530626017c05084df179600ac927404f80220c4c232805f014229dc3fa8cb1102a01cc04f4045803e0c4c00b8a75010a137c015c02b01160114664402b804a013c0158cc914ca42044da404f93860116407889b004a033c5329081142900ce026801f002201144e48a8d01720edc543401f80661a8c02f801f00d2270a00fc033004a28544378177003d00ce53d8483014a00cc3b9810d0d1e0c2c04c81f301fe013c11c827503320e4c4264033802200cc006804d14f500f6026801b1bda00ec01e403380be299417986db0eb600940de802b102a203440987ad107a201444780970be2062c896900d011e3d341d4836711fe240c2e180870066016c2b780551d3a457416d80fd05bd01562e386db0fb201ac875401f801a015402b80112236299436d805f00b2270417c84bb1986218443181f3100a226c00f864d1f25016697589c280af016402ad11b0806287403d80bb24da428405384610952015c4da40519992203c44d881510161c1c04492630c9a29d41e4847f086500f607b8a7e8077446c028803b0176015401e4051a236014402a8fdd0175015602a805f016222a202ac05f0156072488d8461028201844e18a6b1afe01cc45e816b165d01467ee803c807702ac0f981c922361d7c27e801b0c9a19f453a84690166014403b895b10ca228c0e9803b05ce015483c80a8816702ac33e8a7508d2017c88d806125a621b440b87f514d502c688d8060815700c400640a989fa006c178814b1ee24e0c25493a314e900c6018805e80b313f400d9008806302ac02c80a90162055c0188113026e1052058c025143502ae05580a9037e0044058803125a621b440b80b314d62f140158317059a283c52e89b1082902ee0128a128167070c09585011e2102c623084b1246900c6060832f12e61184039803081573e94054c9c322364bac53540a7804a4bac50940a5804a285204fc7ad1e9a025e1db8a7280d34bac0348a7e811f17c478740899992205440587c105fe12f436c817b02ea101c424406981ee0032001c06906fa022402183f90aba000c4b980d4811302242b5800324510226044800304350226001814107f20d32042c04d001901be0ce8fc3024501ae31881da809b136c0264053a4a63d0427d829b07d10136026876d0b7217ac78b8efd0a7e1c7437281050042278c3ed839d22ea056c06b404d809a42443b6871d0dca16e43a48089009a1db42dc853f1d36137c08a860b004a4abc51f404d89be0e547c480f7004a26d400c8d2e807f0004094403d823e009601f8141004a00f401f88af1c36023c1278fe701c100fe012803d050222bc005838f007e0e4c38f80210a6617bc12f8dc302da373201fc053007b0094127801b071a446c99f8395007e320412e847f090616cc01e876d019614341c0857f02760ac454e811100d500f603c82b0804b009401e824f1a6e34f402680d9011e00240a8403d804a006c1c68d7f1c7200240a0803d1c8e0e542868b9509dd00f600d933f09be073c7c4838d004a05044b9922905c238dc0e88daa804b00f400d838d1f120024037814112e6073c23d847f09062ac41708391004901be01e80ef0012006c7c4838d07223ed423f939b15622a7201ec00b00de093c05d803c80df03dc02940698006050201fc06901de22bc00d803f07220412034c0ef049e22bc12e801b0ac2266c06840538016)) (q (ReplayFast.packedGroup 5 0x19b4197804f005a01540834007800a0504004803b000600140048045004a2ccc9b3800b001a005c231801d0962001a006c0250022005400592eb00190006000811e803b00044da401b8002258200cc0011491005e0008a3e802b00040334011800228c2005c0011489001e0008a40800b0094002804d090611fc23d84df0015001600380f70009002e000815f003228c4524800d147e2904790802e800f00040128461003236d2002c001004a120c23e848108c2009c39381771451000e00c800183e6001400080030562008c010855b015e0e0c000832f01e2002a001c0050002001c0118007028200140038003002201040258039006a038c01e4011800e000400284250a4a4e9c0978003049e01c432792b906b2015c1d14007800a001c143827680170354021400781b6001c0008005000615547bc934f04e20e7c0194007800a000410b80030082012c01b803b007200d479e881b1e1a04846d9400580a2000401d80d7044607ec039911b002200542f98005008a1ac402483bb159d0016002803b0002446c00b812b12e21c941598011002a17cc111807f00e6035c03281fb0082093c24b8139000e012c19885330016279419d802b1036209440f842100a6209c401888302e2121c167805b077600c404e905122ca0bcc36d8188800b00ec028804100720014355804b06620592000c0f7001a000400181f300962d4c35180410662006c0228411003a2b14142815713d64bac1fd401d83e6276a00dc1f3017a00060f9800100b20c2c59983430445000602580590d46035c336822300360004023801d008601bc247401b80b2088c59980f716a6011400f801b0082402401f8411186501660f98059092e001202cc05100821a8c0258533066243149be91370a3e15bc40d8037006a20fc857864f08760f5401540298906016200fc77304cd00760e784830026007200ac015003d0006000802880bb024c00f405b84f2025202cc279183d015e0008a3480ab090400f40518002373a027c209003d012e0008dc2808b00046e54041800235ca01fc0011b8100f60008ce4807700046df40398002374a01bc0011b6d00d60008dc4806300046e3402d8512007a015c0011b91009e0128da0800f006c026847f1b310006000802703ce0c141114001806e01cc0168117005600040038034803b073c2418fc3003a307a016c02b1f1200ec015933f09be00dc0188025009a079c01691eb007249cc03c850d017e0f02018d33f039e11fc26b9213028a3f0c01892b4807700ac26f8037009a00040f386a31f12120c006939b010200940af86d10952131c1c98661136a193401d8ea505a6) (ReplayFast.packedGroup 2 0x223600140a08001000e002401d8003001201fc0074001800a03bc00281410076000c0128001000e085c02e85f3000a01fc021806f0b120c2c08080a324ca258c056800b002e00541cc801b2325001e0028141004a001c00281cf1f8600240ca803b00a201143588019039e004c06b86d10052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25928 : (runProg 6 (evenMask 217) (s25928,get4 s25928 0) p25928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h84 h88 h90 h92 h94 h100 h102 h104
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z5176,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2143,Z6276,Z2143,Z2143⟩,⟨(R u127 Z2837 127),(R (R Z7319 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3810,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1154 u24 24),(R (R Z5472 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u76 Z2284 76),Z6554,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3012,(R (R Z7554 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4330 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1520,(R (R Z5776 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2467,(R (R Z6798 u24 24) u88 88),Z2467,Z2467⟩,Z3195⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4765,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6095,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5341,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2165,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2165,Z2165⟩,⟨(R u104 Z2897 104),Z7479,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨Z1273,(R (R Z5613 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2343,Z6612,Z2343,Z2343⟩,⟨Z3068,(R Z7648 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4476 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5824,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z746 79),(R (R Z4862 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,(R Z6136 u74 74),Z1989,Z1989⟩,⟨(R u84 Z2691 84),(R (R Z7127 u74 74) u94 94),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5376 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2198,(R (R Z6390 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u113 Z2952 113),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1382,Z5706,Z1382,Z1382⟩,⟨(R Z2370 u38 38),Z6683,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3105,(R Z7702 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R Z4572 u36 36) u100 100),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u102 Z1755 102),Z5990,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2540 113),Z6942,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z768 15),Z5091,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6184,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2753,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2753,Z2753⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5435,Z1095,Z1095⟩,⟨Z2242,(R Z6492 u92 92),Z2242,Z2242⟩,⟨Z2992,(R (R Z7527 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1490,Z5752,Z1490,Z1490⟩,⟨(R u102 Z2391 102),(R Z6744 u74 74),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3140 63),Z7788,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1892 u38 38),Z6043,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2572 113),(R Z6989 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5141,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,Z6219,Z2116,Z2116⟩,⟨Z2794,Z7255,Z2794,Z2794⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z950 84),Z5189,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2147,Z6287,Z2147,Z2147⟩,⟨(R u127 Z2847 127),Z7357,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z5504,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z6562,Z2300,Z2300⟩,⟨(R u63 Z3031 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4348,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z6804 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3200⟩,⟨⟨(R u15 Z726 15),(R (R Z4789 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1960 102),(R Z6103 u74 74),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2647,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2647,Z2647⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R (R Z5353 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2173,(R (R Z6367 u24 24) u88 88),Z2173,Z2173⟩,⟨Z2912,(R (R Z7491 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z277 102),Z3863,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),Z5629,(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u74 74) 90) u92 92) u94 94)⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨Z3085,(R Z7674 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4502,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5846,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6882,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z750 79),(R (R Z4867 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R Z6151 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2706 49),(R Z7134 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z5380 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2218,(R (R Z6398 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u113 Z2958 113),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3954,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u92 92),(R (R Z5712 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨Z3114,(R Z7728 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4580 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1786 u36 36),Z5999,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z788 79),Z5100,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z6196,Z2083,Z2083⟩,⟨Z2766,(R (R Z7209 u24 24) u88 88),Z2766,Z2766⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z5451,Z1112,Z1112⟩,⟨Z2254,(R Z6512 u94 94),Z2254,Z2254⟩,⟨(R u90 Z2998 90),(R (R Z7533 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4268,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1496 u94 94),(R (R Z5764 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2397,Z6758,Z2397,Z2397⟩,(R u127 Z3154 127)⟩,⟨⟨Z688,Z4668,Z688,Z688⟩,⟨Z1897,(R Z6060 u94 94),Z1897,Z1897⟩,⟨(R u113 Z2576 113),Z7023,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5149 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2130,Z6227,Z2130,Z2130⟩,⟨(R u102 Z2798 102),Z7279,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5315,Z969,Z969⟩,⟨Z2151,(R (R Z6295 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2859,(R (R Z7401 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1247,(R (R Z5588 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2318,Z6571,Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4430 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5784 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2498 104),Z6813,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3214⟩,⟨⟨(R u15 Z732 15),Z4811,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z7094 u24 24) u74 74) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3328⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z1051,(R (R Z5363 u36 36) u100 100),Z1051,Z1051⟩,⟨(R Z2184 u74 74),(R (R Z6378 u24 24) u88 88),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u49 Z2927 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3873,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),Z5656,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94)⟩,⟨Z2354,Z6660,Z2354,Z2354⟩,⟨Z3091,(R Z7684 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4516 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6899 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z754 79),Z4885,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R Z6163 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2731 113),(R Z7162 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1081,Z5399,Z1081,Z1081⟩,⟨Z2229,(R Z6408 u94 94),Z2229,Z2229⟩,⟨Z2976,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z5716 u36 36) u100 100),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u102 Z2382 102),Z6714,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3121 u92 92),Z7754,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4587 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z6023,Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z792 79),Z5121,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2104,Z6202,Z2104,Z2104⟩,⟨(R Z2777 u38 38),(R (R Z7213 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1125 u88 88),Z5463,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6536,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u90 Z3004 90),(R (R Z7540 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4290,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1503,(R (R Z5768 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3165 127)⟩,⟨⟨Z692,Z4688,Z692,Z692⟩,⟨(R u102 Z1905 102),Z6077,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2598 49),Z7036,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z889 u26 26),(R (R Z5153 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2135,(R (R Z6240 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u63 Z2814 63),Z7290,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1012 84),Z5323,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2155,Z6348,Z2155,Z2155⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7408 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),Z5602,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u127 Z3057 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4444,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1631 u24 24),(R (R Z5788 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),Z6855,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z742 79),Z4852,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1969 102),(R Z6130 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u84 Z2682 84),(R (R Z7116 u74 74) u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z5370,Z1058,Z1058⟩,⟨(R Z2188 u74 74),(R (R Z6384 u24 24) u88 88),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u113 Z2940 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1349,(R (R Z5668 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2361,Z6672,Z2361,Z2361⟩,⟨Z3096,(R Z7693 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4564 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5963,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),Z6915,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z761 15),Z5083,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6172,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2743 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,Z5413,Z1085,Z1085⟩,⟨Z2237,Z6448,Z2237,Z2237⟩,⟨(R Z2988 u26 26),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4150 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1456,Z5747,Z1456,Z1456⟩,⟨Z2386,Z6729,Z2386,Z2386⟩,⟨(R u63 Z3127 63),Z7762,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),Z6034,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2568 113),(R (R Z6971 u92 92) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2110,Z6211,Z2110,Z2110⟩,⟨(R u102 Z2787 102),(R Z7236 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3500⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3793,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R (R Z5468 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2274,Z6548,Z2274,Z2274⟩,⟨Z3008,(R (R Z7544 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),Z4300,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z5772 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6787,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3185⟩,⟨⟨Z696,Z4716,Z696,Z696⟩,⟨Z1912,Z6087,Z1912,Z1912⟩,⟨(R u113 Z2623 113),(R Z7052 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5165,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2139,Z6256,Z2139,Z2139⟩,⟨(R u63 Z2823 63),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),Z5177,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2144,Z6279,Z2144,Z2144⟩,⟨(R u127 Z2840 127),(R Z7339 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1167,Z5482,Z1167,Z1167⟩,⟨(R u76 Z2287 76),Z6555,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3018,(R (R Z7555 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4331 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u40 40),(R (R Z6800 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3196⟩,⟨⟨(R Z721 u94 94),Z4784,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6096,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2635 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R Z5342 u36 36) u100 100),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨Z2167,(R (R Z6362 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u104 Z2899 104),Z7484,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨Z1280,(R (R Z5614 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2344,Z6615,Z2344,Z2344⟩,⟨Z3071,(R Z7651 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z529 15),Z4486,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6877,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z4864 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,(R Z6139 u74 74),Z1990,Z1990⟩,⟨(R Z2694 u100 100),(R Z7131 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,(R (R Z5377 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2212,(R (R Z6392 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u113 Z2953 113),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1388 u92 92),(R (R Z5709 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2372 u38 38),Z6688,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3108,(R Z7708 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z4576 u36 36) u100 100),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R Z1762 u100 100),Z5991,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2541,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2541,Z2541⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5092 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6188 u92 92),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2755,(R (R Z7205 u24 24) u88 88),Z2755,Z2755⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,Z5440,Z1096,Z1096⟩,⟨Z2243,(R Z6494 u94 94),Z2243,Z2243⟩,⟨Z2994,(R (R Z7528 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z375 u40 40),Z4172,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1491,(R (R Z5761 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u102 Z2392 102),(R Z6746 u74 74),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3151 127),Z7836,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4656,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),(R (R Z6046 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2573 113),(R Z6990 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5145,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2119,Z6222,Z2119,Z2119⟩,⟨(R u102 Z2795 102),Z7256,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z951 84),Z5191,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2148,Z6288,Z2148,Z2148⟩,⟨(R u127 Z2849 127),(R (R Z7398 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1180 u88 88),Z5506,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,Z6563,Z2303,Z2303⟩,⟨(R u63 Z3036 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4352,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5781 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u40 40),(R (R Z6805 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3201⟩,⟨⟨(R u15 Z727 15),Z4795,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6104 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2652,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2652,Z2652⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z5356,Z1038,Z1038⟩,⟨Z2174,(R (R Z6368 u24 24) u88 88),Z2174,Z2174⟩,⟨(R u49 Z2917 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5640,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2349,Z6628,Z2349,Z2349⟩,⟨Z3086,(R Z7676 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4510,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5849,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6884 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z751 79),Z4879,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R Z6152 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2707 49),(R Z7136 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R (R Z5381 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2219,(R (R Z6399 u24 24) u88 88),Z2219,Z2219⟩,⟨Z2961,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4010 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1393,(R (R Z5713 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u102 Z2379 102),Z6703,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3118,(R Z7730 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4584 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u36 36),Z6008,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2545 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5115,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨Z2768,(R (R Z7210 u24 24) u88 88),Z2768,Z2768⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,(R (R Z5454 u36 36) u100 100),Z1121,Z1121⟩,⟨(R Z2263 u36 36),(R Z6519 u94 94),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u90 Z3001 90),(R (R Z7535 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4274 u36 36) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1497 u94 94),(R (R Z5765 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,(R u127 Z3162 127)⟩,⟨⟨Z689,Z4674,Z689,Z689⟩,⟨(R u102 Z1899 102),Z6062,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2577 113),Z7025,(R u113 Z2577 113),(R u113 Z2577 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5150 u36 36) u100 100),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2131,Z6228,Z2131,Z2131⟩,⟨(R u102 Z2799 102),Z7282,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),Z5316,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2152,Z6310,Z2152,Z2152⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7403 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5592,Z1254,Z1254⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨(R u127 Z3050 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4431 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1606,(R (R Z5785 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2503,Z6814,Z2503,Z2503⟩,Z3215⟩,⟨⟨(R u15 Z735 15),(R (R Z4828 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R (R Z7107 u74 74) u92 92) u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1052,Z5365,Z1052,Z1052⟩,⟨(R Z2185 u74 74),(R (R Z6380 u24 24) u88 88),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u49 Z2929 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3874,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1341,Z5660,Z1341,Z1341⟩,⟨Z2355,Z6667,Z2355,Z2355⟩,⟨Z3092,(R Z7685 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4530,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5890,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z757 79),Z4899,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2010 104),(R Z6164 u74 74),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2733 113),(R Z7166 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3413⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3735,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1082,Z5402,Z1082,Z1082⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z2977,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),Z5729,(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u102 Z2383 102),(R (R Z6717 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3122 u92 92),Z7755,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4588 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨(R u49 Z2549 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3264⟩,⟨⟨(R u79 Z793 79),Z5127,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2105,Z6203,Z2105,Z2105⟩,⟨(R Z2778 u38 38),(R (R Z7214 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5465 u36 36) u100 100),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2269,Z6539,Z2269,Z2269⟩,⟨Z3005,(R (R Z7541 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z406,Z4294,Z406,Z406⟩,⟨Z1504,(R (R Z5769 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6763,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3166 127)⟩,⟨⟨Z693,Z4690,Z693,Z693⟩,⟨(R u102 Z1906 102),Z6079,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2610 49),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),(R (R Z5154 u36 36) u100 100),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u63 Z2815 63),Z7291,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5325,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2156,(R (R Z6350 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2886,(R (R Z7409 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),(R (R Z5609 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨(R u127 Z3061 127),Z7592,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4452,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5818,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2512 49),Z6859,(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z743 79),Z4855,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1970 102),(R Z6131 u74 74),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2684,(R (R Z7117 u74 74) u92 92),Z2684,Z2684⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1059,Z5371,Z1059,Z1059⟩,⟨Z2189,(R (R Z6386 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u113 Z2943 113),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3881,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1350,(R (R Z5669 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2364,Z6675,Z2364,Z2364⟩,⟨Z3097,(R Z7696 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R Z4565 u36 36) u100 100),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5974 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2536 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z762 15),Z5084,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6174,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2744 113),Z7198,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,Z5414,Z1086,Z1086⟩,⟨Z2238,(R Z6460 u92 92),Z2238,Z2238⟩,⟨(R Z2989 u26 26),(R (R Z7523 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4152 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1469,Z5748,Z1469,Z1469⟩,⟨(R u102 Z2388 102),(R Z6731 u74 74),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3128 63),Z7765,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),Z6036,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2569 113),(R Z6978 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2112,Z6212,Z2112,Z2112⟩,⟨Z2788,(R Z7244 u94 94),Z2788,Z2788⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3794,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z5469 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u76 Z2275 76),Z6550,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u90 Z3009 90),(R (R Z7545 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z421 1),Z4310,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1514,(R (R Z5773 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3186⟩,⟨⟨Z697,Z4724,Z697,Z697⟩,⟨Z1923,Z6088,Z1923,Z1923⟩,⟨(R u113 Z2624 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z917,Z5168,Z917,Z917⟩,⟨Z2140,Z6260,Z2140,Z2140⟩,⟨(R u63 Z2824 63),(R (R Z7315 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),Z5183,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2145,Z6280,Z2145,Z2145⟩,⟨(R u127 Z2841 127),(R Z7349 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),Z5483,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2289 u100 100),Z6558,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3024 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4332 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u40 40),(R (R Z6802 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3197⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4786,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u102 Z1956 102),Z6100,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2636 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5348,Z1023,Z1023⟩,⟨Z2168,(R (R Z6363 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u104 Z2902 104),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1287,(R (R Z5616 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2345,Z6619,Z2345,Z2345⟩,⟨Z3080,(R Z7656 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5828,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6879,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z4865 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1999 u40 40),(R Z6147 u74 74),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2700,(R Z7132 u74 74),Z2700,Z2700⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z5378 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2214,(R (R Z6394 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u113 Z2955 113),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1389 u92 92),(R (R Z5710 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2375,Z6691,Z2375,Z2375⟩,⟨Z3109,(R Z7709 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R Z4577 u36 36) u100 100),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z786 79),Z5094,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2076 104),Z6194,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2757,(R (R Z7206 u24 24) u88 88),Z2757,Z2757⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R (R Z5444 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2245,(R Z6495 u94 94),Z2245,Z2245⟩,⟨(R u90 Z2995 90),(R (R Z7529 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4186,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1494 u94 94),(R (R Z5762 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2393,(R (R Z6750 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3152 127),Z7839,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4660,Z669,Z669⟩,⟨(R Z1894 u38 38),(R (R Z6047 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2574 113),Z7003,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5146,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z6223,Z2121,Z2121⟩,⟨(R u102 Z2796 102),Z7261,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),Z5192,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2149,Z6292,Z2149,Z2149⟩,⟨(R u127 Z2850 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨Z2304,Z6566,Z2304,Z2304⟩,⟨(R u63 Z3037 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z466,Z4422,Z466,Z466⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2491 104),Z6809,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3208⟩,⟨⟨(R u15 Z728 15),Z4797,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6107 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2658,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2658,Z2658⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5361,Z1046,Z1046⟩,⟨Z2176,(R (R Z6370 u24 24) u88 88),Z2176,Z2176⟩,⟨(R u49 Z2920 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3866,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),Z5650,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94),(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94)⟩,⟨Z2351,Z6656,Z2351,Z2351⟩,⟨Z3087,(R Z7680 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4513 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z752 79),Z4880,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z6155 u74 74),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2719 49),(R Z7158 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z5390,Z1075,Z1075⟩,⟨Z2223,(R (R Z6400 u24 24) u88 88),Z2223,Z2223⟩,⟨Z2965,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4012 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1401,(R (R Z5714 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2380,Z6712,Z2380,Z2380⟩,⟨(R Z3119 u92 92),(R Z7731 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4585 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),Z6015,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5116,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2096,Z6199,Z2096,Z2096⟩,⟨(R Z2774 u38 38),(R (R Z7211 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5461,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6520 u94 94),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3002,(R (R Z7536 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4276 u36 36) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1499,(R (R Z5766 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6760,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3163 127)⟩,⟨⟨Z690,Z4676,Z690,Z690⟩,⟨(R u102 Z1900 102),Z6063,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2594,Z7026,Z2594,Z2594⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5151 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2133,Z6232,Z2133,Z2133⟩,⟨Z2801,Z7283,Z2801,Z2801⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1000 84),(R (R Z5317 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2153,Z6311,Z2153,Z2153⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7405 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),Z5597,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨(R u127 Z3051 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4432 u36 36) u100 100),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1629,(R (R Z5786 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6815,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3220⟩,⟨⟨(R u15 Z737 15),(R (R Z4839 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2678,(R (R Z7108 u74 74) u92 92),Z2678,Z2678⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,Z5366,Z1053,Z1053⟩,⟨(R Z2186 u74 74),(R (R Z6382 u24 24) u88 88),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u49 Z2932 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3875,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1343,Z5661,Z1343,Z1343⟩,⟨Z2358,Z6668,Z2358,Z2358⟩,⟨Z3094,(R Z7687 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4560 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6911,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z758,(R (R Z5078 u36 36) u100 100),Z758,Z758⟩,⟨Z2029,(R Z6168 u74 74),Z2029,Z2029⟩,⟨(R u113 Z2738 113),(R Z7169 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨Z1083,Z5408,Z1083,Z1083⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z2982,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z340 79),Z4138,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z5730,Z1447,Z1447⟩,⟨Z2384,Z6725,Z2384,Z2384⟩,⟨(R Z3123 u92 92),Z7758,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4624,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),(R Z6031 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z794 79),(R (R Z5128 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2107,Z6204,Z2107,Z2107⟩,⟨(R Z2779 u38 38),Z7218,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3773,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1127 u94 94),(R (R Z5466 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2271,Z6546,Z2271,Z2271⟩,⟨(R u90 Z3006 90),(R (R Z7542 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4296,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1508,(R (R Z5770 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6775,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3175⟩,⟨⟨Z694,Z4696,Z694,Z694⟩,⟨(R u102 Z1907 102),Z6080,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2621 113),(R Z7043 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z5155 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2137,(R Z6248 u92 92),Z2137,Z2137⟩,⟨(R u63 Z2820 63),Z7292,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5326,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2163,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2163,Z2163⟩,⟨(R u104 Z2891 104),(R (R Z7410 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨(R u90 Z1267 90),(R (R Z5610 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2340,Z6607,Z2340,Z2340⟩,⟨(R u127 Z3062 127),(R (R Z7639 u92 92) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨(R (R Z1655 u92 92) u94 94),Z5819,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2514 49),Z6870,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1975 102),(R Z6132 u74 74),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u84 Z2686 84),(R (R Z7118 u74 74) u94 94),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,Z5372,Z1063,Z1063⟩,⟨Z2191,(R (R Z6387 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u113 Z2946 113),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3882,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1366,(R (R Z5670 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2367,Z6676,Z2367,Z2367⟩,⟨Z3099,(R Z7697 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (R Z4568 u36 36) u100 100),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R Z1736 u36 36),(R (R Z5975 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),Z6926,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z766 15),Z5086,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2064 104),(R (R Z6178 u24 24) u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2745 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1093,Z5431,Z1093,Z1093⟩,⟨Z2240,(R Z6479 u92 92),Z2240,Z2240⟩,⟨(R Z2990 u26 26),(R (R Z7525 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4162,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1470,Z5749,Z1470,Z1470⟩,⟨(R u102 Z2389 102),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3137 63),Z7766,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4636,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z6040,Z1817,Z1817⟩,⟨(R u113 Z2570 113),(R Z6980 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2113,Z6215,Z2113,Z2113⟩,⟨(R u102 Z2789 102),Z7251,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3799,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1151 u24 24),(R (R Z5470 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u76 Z2278 76),Z6551,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u90 Z3010 90),(R (R Z7552 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4320,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1515,(R (R Z5774 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2454,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2454,Z2454⟩,Z3191⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4753,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6091,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2632 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3316⟩,⟨⟨Z937,Z5173,Z937,Z937⟩,⟨Z2141,Z6264,Z2141,Z2141⟩,⟨(R u63 Z2826 63),(R (R Z7316 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z949 84),Z5186,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2146,Z6283,Z2146,Z2146⟩,⟨(R u127 Z2846 127),(R Z7350 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5486,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z6559,Z2295,Z2295⟩,⟨(R u63 Z3025 63),(R (R Z7557 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4344,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R (R Z6803 u24 24) u88 88),Z2477,Z2477⟩,Z3198⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4788,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u102 Z1957 102),(R Z6102 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2645,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2645,Z2645⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5352,Z1025,Z1025⟩,⟨Z2170,(R (R Z6364 u24 24) u88 88),Z2170,Z2170⟩,⟨(R Z2907 u88 88),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3862,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1323 90),Z5626,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨Z3081,(R Z7665 u92 92),Z3081,Z3081⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4494,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6880,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z749 79),(R (R Z4866 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R Z6148 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2705 49),(R Z7133 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1071,(R (R Z5379 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2217,(R (R Z6395 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u113 Z2956 113),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3946,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u92 92),(R (R Z5711 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2376 102),Z6695,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3111,(R Z7722 u94 94),Z3111,Z3111⟩⟩,⟨⟨Z618,(R (R Z4579 u36 36) u100 100),Z618,Z618⟩,⟨Z1783,Z5996,Z1783,Z1783⟩,⟨(R u49 Z2543 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z787 79),Z5099,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6195,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2764,(R (R Z7207 u24 24) u88 88),Z2764,Z2764⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,Z5446,Z1109,Z1109⟩,⟨Z2248,(R Z6503 u94 94),Z2248,Z2248⟩,⟨Z2997,(R (R Z7530 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4262,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),(R (R Z5763 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2394 102),Z6755,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3153 127),Z7844,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4664,Z671,Z671⟩,⟨(R Z1896 u38 38),(R Z6059 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2575 113),Z7015,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z864,Z5147,Z864,Z864⟩,⟨Z2122,Z6226,Z2122,Z2122⟩,⟨Z2797,Z7264,Z2797,Z2797⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z5314,Z961,Z961⟩,⟨Z2150,(R (R Z6294 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u127 Z2852 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨Z2312,Z6568,Z2312,Z2312⟩,⟨(R u127 Z3045 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z477,(R (R Z4429 u36 36) u100 100),Z477,Z477⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2497 104),Z6812,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3209⟩,⟨⟨(R u15 Z731 15),(R (R Z4803 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6108 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2668 u36 36),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,Z5362,Z1048,Z1048⟩,⟨Z2179,(R (R Z6371 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u49 Z2921 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3868,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R Z5653 u36 36) u100 100),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2352,Z6659,Z2352,Z2352⟩,⟨Z3088,(R Z7683 u92 92),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4515 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6889 u74 74) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z753 79),Z4881,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2007 104),(R Z6159 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2727 113),(R Z7159 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5393,Z1076,Z1076⟩,⟨Z2224,(R Z6404 u92 92),Z2224,Z2224⟩,⟨Z2966,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R Z5715 u36 36) u100 100),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2381,(R Z6713 u74 74),Z2381,Z2381⟩,⟨(R Z3120 u92 92),Z7736,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4586 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1789 u36 36),Z6019,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5117 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2102,Z6200,Z2102,Z2102⟩,⟨(R Z2776 u38 38),(R (R Z7212 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5462,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6535,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3003,(R (R Z7537 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u104 Z392 104),Z4286,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1502,(R (R Z5767 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6761,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3164 127)⟩,⟨⟨Z691,Z4682,Z691,Z691⟩,⟨(R u102 Z1901 102),Z6071,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2597 49),Z7032,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5152 u36 36) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2134,(R (R Z6238 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2806,Z7288,Z2806,Z2806⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),Z5319,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2154,Z6343,Z2154,Z2154⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7407 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3835,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2331,Z6591,Z2331,Z2331⟩,⟨(R u127 Z3056 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4440,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1630 u24 24),(R (R Z5787 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),Z6852,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3224⟩,⟨⟨(R u15 Z741 15),(R (R Z4849 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1968 102),(R (R Z6127 u74 74) u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u84 Z2680 84),(R (R Z7114 u74 74) u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1057,Z5369,Z1057,Z1057⟩,⟨(R Z2187 u74 74),(R (R Z6383 u24 24) u88 88),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2935,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2935,Z2935⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1344,Z5662,Z1344,Z1344⟩,⟨Z2360,Z6670,Z2360,Z2360⟩,⟨Z3095,(R Z7691 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4562 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5959 u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2534 113),Z6913,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z760 15),Z5081,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6171,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2739 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1084,Z5411,Z1084,Z1084⟩,⟨Z2236,Z6444,Z2236,Z2236⟩,⟨Z2986,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z5737,Z1452,Z1452⟩,⟨(R u102 Z2385 102),Z6727,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3124,Z7760,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4626,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z6032 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2551 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5131,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2108,Z6210,Z2108,Z2108⟩,⟨Z2781,Z7224,Z2781,Z2781⟩,Z3498⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3774,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5467 u36 36) u100 100),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u76 Z2272 76),Z6547,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u90 Z3007 90),(R (R Z7543 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4298,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,(R (R Z5771 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6779 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3177⟩,⟨⟨Z695,Z4712,Z695,Z695⟩,⟨Z1911,Z6084,Z1911,Z1911⟩,⟨(R u113 Z2622 113),(R Z7047 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R (R Z5156 u36 36) u100 100),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2138,Z6255,Z2138,Z2138⟩,⟨(R u63 Z2821 63),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5340,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2164,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2164,Z2164⟩,⟨Z2896,Z7456,Z2896,Z2896⟩⟩,⟨⟨Z247,Z3849,Z247,Z247⟩,⟨(R u90 Z1268 90),(R (R Z5612 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z6611,Z2342,Z2342⟩,⟨(R u127 Z3063 127),(R Z7647 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4474 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5822,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2515 49),Z6872,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z745 79),(R (R Z4861 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z6135 u74 74),Z1977,Z1977⟩,⟨(R u84 Z2688 84),(R (R Z7122 u74 74) u94 94),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R (R Z5375 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2197,(R (R Z6388 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u113 Z2947 113),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨Z1367,(R (R Z5671 u36 36) u100 100),Z1367,Z1367⟩,⟨(R Z2369 u38 38),Z6679,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3100,(R Z7701 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R Z4570 u36 36) u100 100),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R Z1737 u38 38),Z5980,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2538 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z767 15),Z5087,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6179 u24 24) u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2750,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2750,Z2750⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,(R (R Z5433 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2241,(R Z6487 u92 92),Z2241,Z2241⟩,⟨(R Z2991 u26 26),(R (R Z7526 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z349,Z4166,Z349,Z349⟩,⟨Z1471,Z5751,Z1471,Z1471⟩,⟨Z2390,(R Z6742 u74 74),Z2390,Z2390⟩,⟨(R u63 Z3139 63),Z7768,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4650,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u113 Z2571 113),(R Z6988 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5138 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2115,Z6216,Z2115,Z2115⟩,⟨(R u102 Z2793 102),Z7254,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3506⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3800,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1153 u24 24),(R (R Z5471 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u76 Z2281 76),Z6552,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u90 Z3011 90),(R (R Z7553 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4329 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,(R (R Z5775 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2466,(R (R Z6796 u24 24) u88 88),Z2466,Z2466⟩,Z3194⟩,⟨⟨(R Z719 u74 74),(R (R Z4758 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6094,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2633 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3317⟩,⟨⟨(R Z939 u20 20),Z5174,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2142,Z6272,Z2142,Z2142⟩,⟨(R u127 Z2834 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25928 ok25928)

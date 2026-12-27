import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s35473 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 7453376419664914595896) (lf 90117)) (node (lf 1035923583082487942) (lf 981890277923356688) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906611403) (lf 860285394489851912) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 8117414143935113560072) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 3309933) (lf 7969939303522319876164) (lf 1812045835)) (node (lf 7583637521) (lf 116555749425176) (lf 7583637521) (lf 7583637521)) (node (lf 134704470319301) (lf 1062954525352886292) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 7305757406889440149516) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 136347495456792) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705081) (lf 7822257249148155150376) (lf 8120705081) (lf 8120705081)) (node (lf 1126020867820241050) (lf 990896933999181884) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 9002857866071852417044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682645) (lf 1117012567442522202) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 7822284280641524072506) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117396148228301717546) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457353) (lf 9002956965054864048184) (lf 1597587)) (node (lf 101716168335497) (lf 119854284357648) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 1044909887320743944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 8707754990291166740488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 8560199086184591867974) (lf 1206980094371930122)) (node (lf 102266796662930) (lf 6715398554930970476572) (lf 102266796662930) (lf 102266796662930)) (node (lf 9002984002601856041108) (lf 972882534013272102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943320) (lf 8117540246923703418892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 878307492130979886) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 981877085260431400) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053766869) (lf 1044942872669577284) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 9002920916466635718676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 136347495104528) (lf 188431) (lf 188431)) (node (lf 614467) (lf 105560633098304) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 7453151213295266594824) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 8707854088174666743850) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3293523) (lf 9002893916859104002108) (lf 1220741)) (node (lf 12550758539) (lf 819747494782369816) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 891817738975625228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 9003001974662858768392) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95667109314694) (lf 3539327) (lf 9003056054142271029322) (lf 95667109314694)) (node (lf 1387172460931514418) (lf 9150422815860589019164) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1108004270019068102) (lf 909820589593149482) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238713) (lf 9002758786880050085908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 837765195719196718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 864783491727163408) (lf 4362346525) (lf 4362346525)) (node (lf 126458200121538) (lf 116555749425230) (lf 126458200121538) (lf 126458200121538)) (node (lf 136904835899561) (lf 8707610875103090622472) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162407) (lf 8560172053591711318066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 8560280145480326545468) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 864791188308672536) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 747678908379611156) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298276040563618513108) (lf 8707628891700623392780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 13087146000) (lf 9003074085033454960744) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 981870488190664732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 846777891391242296) (lf 14564384981) (lf 14564384981)) (node (lf 8255266875) (lf 7305739396888977145876) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237069837) (lf 116561319460942) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187741) (lf 1116988373153480750) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 1062968266563772504) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 7969885243834116915238) (lf 2105597) (lf 2105597))) (node (node (lf 30239724199943) (lf 1135002771930857488) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 1135023662652325972) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 7231970454783723536440) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8707755016679445807160) (lf 155655)) (node (lf 3825541159) (lf 116553870327824) (lf 3825541159) (lf 3825541159)) (node (lf 1613965) (lf 846751503112175624) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3457393) (lf 9002956971651933814852) (lf 5033517067)) (node (lf 1369155862459121680) (lf 1135024762163740696) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 134705007239381) (lf 1098959680724262932) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880247) (lf 9002857861673805905932) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747794) (lf 878304192388087836) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953443865) (lf 7896071247040891846696) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605909) (lf 1062954528037240892) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 8117450179329202356244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362575905) (lf 1116994970222968890) (lf 4362575905) (lf 4362575905)) (node (lf 1908965) (lf 7305541231908302716936) (lf 1908965) (lf 1908965)) (node (lf 3195149) (lf 8560136020396645777450) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 9002983986652628320312) (lf 1409359877)) (node (lf 15637881001) (lf 138546787516432) (lf 15637881001) (lf 15637881001)) (node (lf 102158438020456222074355730) (lf 1098953083654496264) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 8707773004689676255240) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155211) (lf 3391869) (lf 8117540278809540624454) (lf 1155211)) (node (lf 1089973376620322962) (lf 7895990175650529263644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587207) (lf 1044940128051331110) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 8560280119092047478796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945346069) (lf 107214061568046) (lf 48929945346069) (lf 48929945346069)) (node (lf 94902964506261946789871642) (lf 6863008546213539004462) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766813) (lf 1098986074036666436) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 9002956945263654748180) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 819740897712504848) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9150539929242110165056) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 7305739413381651562546) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8560181066288524214332) (lf 2617319431)) (node (lf 1548459) (lf 954855485616750616) (lf 1548459) (lf 1548459)) (node (lf 51133264076883) (lf 945832893937762316) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389599349) (lf 6789068428839538032652) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214731789) (lf 107213658325008) (lf 8560280157574954451026) (lf 2214731789)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1062942977796333610) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956054201) (lf 7969759133148945661972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 107214866874426) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 7822284274044454305838) (lf 4362575931) (lf 4362575931)) (node (lf 2105561) (lf 1098989367538212938) (lf 2105561) (lf 2105561)) (node (lf 2056383) (lf 7453313359374526644262) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 981877083783626768) (lf 12953329821) (lf 12953329821)) (node (lf 5973270597) (lf 117655261069390) (lf 5973270597) (lf 5973270597)) (node (lf 1117020816129425576) (lf 7231889363602151653384) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326247) (lf 8560181060790966075442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 9003056046445689634876) (lf 22541666230281)) (node (lf 855780147877691534) (lf 1135007169977434136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 860290892853379092) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 9002812825677532119052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 85766403489816) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 6715398561528040243240) (lf 4362543159) (lf 4362543159)) (node (lf 136354006221012) (lf 909832140437930040) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 8117396136133673811988) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 136352529055822) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 864791191529979958) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1044956066809110620) (lf 1925351) (lf 1925351)) (node (lf 2105537) (lf 8560235097389424853030) (lf 2105537) (lf 2105537))) (node (node (lf 88859811120682653817520134) (lf 963870381587218448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 1117010363386036310) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 7453313342881852227592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 7969840217733447778360) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 8117477220718175928376) (lf 1106053)) (node (lf 57728185999399) (lf 138546787237904) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 891787499385962504) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3252619) (lf 9002983993249698086980) (lf 13624369291)) (node (lf 3691405331) (lf 138546787516440) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 860288695038050342) (lf 134704738771093) (lf 134704738771093)) (node (lf 9150697582724241866934) (lf 8707745985290935238668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 1567320846287716436) (lf 891820484734795844) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245789) (lf 7748524305053594992660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 100059182202896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 9150548933142830039098) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 7969876238833885413418) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 9003056044246666379320) (lf 4630683653)) (node (lf 1400875) (lf 819740897712504856) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 747674510333100044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 8707809033486695284744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286285) (lf 3506557) (lf 8560280150977884684358) (lf 1286285)) (node (lf 4094058517) (lf 9297942725255005323292) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038939215052822) (lf 1098983323579875366) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554745) (lf 9003056020057410568204) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338296188937) (lf 878307492667850806) (lf 31338296188937) (lf 31338296188937)) (node (lf 94905178124557991190806554) (lf 8043600166933097791534) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 1044943978019749958) (lf 2072797) (lf 2072797)) (node (lf 1056863) (lf 9002983966861419020308) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 963856087935844368) (lf 1269903) (lf 1269903)) (node (lf 14295801989) (lf 9298122889031309770816) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 9002839868166017318962) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 8707773033276978577468) (lf 10134560903)) (node (lf 15906349227) (lf 1134999473395925016) (lf 15906349227) (lf 15906349227)) (node (lf 51132995625029) (lf 1044912086343737356) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 8559955859918876213260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 107214866432016) (lf 8560280160873489334360) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 882810542271004722) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812229816) (lf 6789203541226405904404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127515) (lf 954870336271843392) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 9150449847353957941294) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 1044950569250971730) (lf 876645) (lf 876645)) (node (lf 1153058960071049406) (lf 7231970444888118886438) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 352291) (lf 819750793317302288) (lf 352291) (lf 352291)) (node (lf 5973270537) (lf 1117012562409111630) (lf 5973270537) (lf 5973270537)) (node (lf 7315742763) (lf 8707628889501600137224) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 9002956961756329164850) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 7969885260326791331908) (lf 79790579942186610048679940)) (node (lf 4362461225) (lf 1135009369000722456) (lf 4362461225) (lf 4362461225)) (node (lf 102762974726248130400632852) (lf 891794096455729172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 7453313345080875483148) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 107214866432024) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 783718701655769128) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978123) (lf 1098983324787834936) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 7231970434992514236436) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 116561319690324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 954863184077553718) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1062977068226936936) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 1135007169977434128) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 860264503768612872) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314408036) (lf 8560117987306438590472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 9002857885863061717048) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 7969939296925250109496) (lf 1138823)) (node (lf 7046766601) (lf 1135023662652096528) (lf 7046766601) (lf 7046766601)) (node (lf 12322920488879339945998) (lf 972882532000006152) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211053) (lf 7748524298456525225992) (lf 7584211053) (lf 7584211053))) (node (node (lf 15944059559947) (lf 3424633) (lf 8707908145663846449220) (lf 15944059559947)) (node (lf 102816619585683) (lf 7084306414808068325404) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 882796792805621798) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077785) (lf 8707754992490189996044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175943) (lf 1135014318951071772) (lf 3691175943) (lf 3691175943)) (node (lf 105565532897448) (lf 9150539916047970631720) (lf 105565532897448) (lf 105565532897448)) (node (lf 1567320846287667228) (lf 945863680263340100) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224719037) (lf 8707754996888236507156) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 116553869885456) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 1135009369001164858) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 8560181056392919564330) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 7969876248729490063420) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 85769423388696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 8707836055084459556872) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 3408255) (lf 9003056051943247773766) (lf 3154239499)) (node (lf 7852236857) (lf 9297978754052024352796) (lf 7852236857) (lf 7852236857)) (node (lf 135804250415303) (lf 860290894329774122) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283625) (lf 7748380189865518874644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107210772) (lf 981891933365026870) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 1098987168514957382) (lf 14832803997) (lf 14832803997)) (node (lf 974943) (lf 8707908119275567382548) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 1134992876326060048) (lf 1564815) (lf 1564815)) (node (lf 6912860231) (lf 1116998268758130752) (lf 6912860231) (lf 6912860231)) (node (lf 7584161833) (lf 7748380183268449107976) (lf 7584161833) (lf 7584161833)) (node (lf 3408159) (lf 8707709977384637136946) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3195229) (lf 8117540273311982485564) (lf 13355835527)) (node (lf 129754989936780) (lf 954858784151683096) (lf 129754989936780) (lf 129754989936780)) (node (lf 46734814781461) (lf 1062926485121916940) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 8560036924712169029644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 13086867472) (lf 9003056061838852423768) (lf 10134659219)) (node (lf 135802102669479) (lf 9150539909450900865052) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 990896933328093234) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 8560090972305744085012) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1116999922857476160) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 9150539919346505515054) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 990910671653404760) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 7305793449980110340134) (lf 8658034801) (lf 8658034801))) (node (node (lf 1876101) (lf 963865983540641808) (lf 1876101) (lf 1876101)) (node (lf 7046995977) (lf 963886876006727764) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 7305712368694143107080) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 8707854092572713254962) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11275411590) (lf 3178861) (lf 9002902928456405270596) (lf 11275411590)) (node (lf 7583834159) (lf 1135012667535654936) (lf 7583834159) (lf 7583834159)) (node (lf 119311307530389) (lf 972858889748545556) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 8560117989505461846028) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893637) (lf 117660831105048) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136297) (lf 7822239234749645635624) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 891816086688284732) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7969840197942238478356) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 117660831318102) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 981884781841825846) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 6936804527508742930474) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 1116994970222805008) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941707) (lf 860278797419986952) (lf 1941707) (lf 1941707)) (node (lf 1639378441600868452) (lf 7305757404690416893960) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326269) (lf 8117450199120411656248) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7748524324844804292664) (lf 155653)) (node (lf 1035927981128999046) (lf 105560632983568) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832722061) (lf 860288693024784392) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 8560136001704948105224) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 3342701) (lf 8117513256112264724548) (lf 2885787659)) (node (lf 7583834129) (lf 1117009263874179096) (lf 7583834129) (lf 7583834129)) (node (lf 117112149942421) (lf 1062930883168428052) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 7969840193544191967244) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 136352529055768) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825541145) (lf 837761897184313384) (lf 3825541145) (lf 3825541145)) (node (lf 1126020867820175514) (lf 990895278490615868) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 7305793440084505690132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 864793390553235514) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 6789032397843495747592) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 7231970447087142141994) (lf 3227913) (lf 3227913)))) (node (node (node (lf 873778601320824964) (lf 3162443) (lf 8117540271112959230008) (lf 873778601320824964)) (node (lf 128105521160359) (lf 1117012562409111568) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 1062954524547579912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 7969939304621831503942) (lf 1206980094170578948)) (node (lf 133053390700723) (lf 6862972507520915324956) (lf 133053390700723) (lf 133053390700723)) (node (lf 9003002017000365523092) (lf 972868785353195558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 8560262104693537964044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 107214061289518) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261800) (lf 1116985074618597416) (lf 136352328261800) (lf 136352328261800)) (node (lf 121510733455517) (lf 1062957271447273535) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 7969939277134040809492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778263) (lf 138546786795536) (lf 778263) (lf 778263)) (node (lf 680003) (lf 1116998268757852224) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 7748299118475156291592) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 8707908131370195288106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 7453376421863937851452) (lf 13221666949)) (node (lf 15772115115) (lf 837761893560287256) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 891789698409218060) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329415253) (lf 8707908112678497615880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140973581) (lf 13086515224) (lf 8117540285406610391122) (lf 1140973581)) (node (lf 11363716799950966112276) (lf 9297996768450533867548) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 972895731106496662) (lf 972882534281707562) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641107641) (lf 6789167512429386874900) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378259) (lf 107214866595898) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 9150422825756193669166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 1044946177043005514) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 8707664934791293583398) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 92364211552272) (lf 2214797329) (lf 2214797329)) (node (lf 117661100425350) (lf 1117009263874179150) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355080093924) (lf 9002758780282980319240) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211559) (lf 8707746006181656166450) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8707854098070271393852) (lf 1122313)) (node (lf 131403384971431) (lf 954863182198259736) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 860280997248581652) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 6789203536828359393292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 136352529055760) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150566931048665137180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 882810542673657912) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255135803) (lf 7453313349478921994260) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521677) (lf 117660831105102) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 1135002771931398190) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 1098997069152944216) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 8560181054193896308774) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628003266567) (lf 837769590141796368) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033081278475) (lf 9298276022413756923988) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 6936804508817045258248) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 7305757431078695960632) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 9002902921859335503928) (lf 155659)) (node (lf 2751782921) (lf 117653516173328) (lf 2751782921) (lf 2751782921)) (node (lf 1941725) (lf 882810539452432392) (lf 1941725) (lf 1941725)) (node (lf 7584211023) (lf 7748515291257270468616) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3482023) (lf 8117540277710028996676) (lf 11476770955)) (node (lf 1369155863667081232) (lf 1117012562409111576) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 121510599237781) (lf 860280998456541222) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 878307490923020316) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023593) (lf 8043645199630836695080) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 1098983325056270396) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 8560172037099036901396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 85763786211344) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 954865383100809274) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 7969624018563054534664) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 8707709972986590625834) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8560280143281303289912) (lf 4630585349)) (node (lf 15637749897) (lf 1135043453861691408) (lf 15637749897) (lf 15637749897)) (node (lf 120410953392339) (lf 860268902083624972) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 7969939270536971042824) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3416479) (lf 8560262136579375169606) (lf 10537246853)) (node (lf 4094107699) (lf 8043564128240474112028) (lf 4094107699) (lf 4094107699)) (node (lf 65426780905495) (lf 1044926379995160614) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 8707854071681992327180) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 1116999921649516590) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 7084369475098456277038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810645) (lf 1098986069003329604) (lf 1810645) (lf 1810645)) (node (lf 9445872510601273245884) (lf 8117540251321749930004) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 837755296490422288) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7969822200036403380274) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 8707755018878469062716) (lf 4764803079)) (node (lf 1400973) (lf 963862685005709336) (lf 1400973) (lf 1400973)) (node (lf 48933972369477) (lf 972882532268441612) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306045013) (lf 6936642381429482881036) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2214731785) (lf 95662008287248) (lf 9003002015344788996178) (lf 2214731785)) (node (lf 31339772698647) (lf 8043645193033766928412) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1098971775352168490) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 8560054943508725055508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361555) (lf 1116999922454822970) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 7896071250339426730030) (lf 35738222026781) (lf 35738222026781)) (node (lf 1777825) (lf 972892981051457618) (lf 1777825) (lf 1777825)) (node (lf 2023663) (lf 7969822193439333613606) (lf 2023663) (lf 2023663))) (node (node (lf 1319069) (lf 92366493253648) (lf 1319069) (lf 1319069)) (node (lf 7047012421) (lf 1117010363385823310) (lf 7047012421) (lf 7047012421)) (node (lf 136355080093864) (lf 7305676339897124077576) (lf 136355080093864) (lf 136355080093864)) (node (lf 3162411) (lf 9002902918560800620594) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3309923) (lf 9003074060844199149628) (lf 1677860873)) (node (lf 1071961176664260774) (lf 954865381221548056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 846758100181942292) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748884) (lf 6936804511016068513804) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7748434236364146507923) (lf 107212852920344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 6862972514117985091624) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 972882535221231672) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 8560117993903508357140) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 138551552344142) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 9150449851752004452406) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1062970465587028060) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8560262118987189125158) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 981884780365135888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328519691862294538) (lf 1135024762163953750) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 7748461248061741924360) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 8117414170323392626744) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8560199078488010473528) (lf 1138821)) (node (lf 57727112241161) (lf 981901273039798288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970471896088716) (lf 909832137216704520) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3309943) (lf 8560280149878373056580) (lf 13624500363)) (node (lf 7717969971) (lf 1135043453861691416) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 860290894061338662) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7969885229540465754124) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 981891931620196380) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 92366493564968) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567303803656110108) (lf 909834889686761540) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067245757) (lf 7969885233938512265236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 102258473893904) (lf 270363) (lf 270363)) (node (lf 1153027620231151800) (lf 981886980865081402) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 6124985639985762959368) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 8560172049193664806954) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9003074058645175894072) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 864776894657298456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410819158163) (lf 860280996711710732) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 3539325) (lf 8707854103567829532742) (lf 1171471)) (node (lf 7852236851) (lf 7084369465202851627036) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038389123694614) (lf 1098969576328912934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456473) (lf 9003074034455920082956) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48932092846089) (lf 107214598160438) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399648939) (lf 819750797209681966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810589) (lf 1044943972181205062) (lf 1810589) (lf 1810589)) (node (lf 1007735) (lf 8560280123490093989908) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 981870486713761808) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 981890279399964736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 6936723444023752441864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 7231970451485188653106) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7969939299124273365052) (lf 11208302727)) (node (lf 1548429) (lf 819750793317302296) (lf 1548429) (lf 1548429)) (node (lf 64327672045651) (lf 1044940126306500620) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 8707529812508821061644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 105557411520528) (lf 8707854113463434182744) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 981870486714171420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 882803389875388466) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 6936777493816350752788) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 963877535526600768) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 9298023799943902789678) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1062964968028889170) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 7305757421183091310630) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 837765192095219728) (lf 417827) (lf 417827)) (node (lf 7047012361) (lf 1135026961187029070) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 6789203534629336137736) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 8560262125584258891826) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92368171745412) (lf 3228009) (lf 8117459212916736180292) (lf 92368171745412)) (node (lf 3154452497) (lf 954868679756480536) (lf 3154452497) (lf 3154452497)) (node (lf 121510599237843) (lf 909808494965243924) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147479) (lf 7748461250260765179916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 107215269134360) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558553) (lf 9150368779262130241576) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 1098979471933562936) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 7305757411287486660628) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 1117009268907638868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 9150539923744552026166) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 1062977062656868447) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 9003056034351061729318) (lf 3227907) (lf 3227907))) (node (node (lf 100616656707719) (lf 864793387331960848) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 630578720997998600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639371844329750628) (lf 8707691939896383438856) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 7305793459875714990136) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8117513249515194957880) (lf 1204359)) (node (lf 12416524455) (lf 117655261069328) (lf 12416524455) (lf 12416524455)) (node (lf 12322920488879339913230) (lf 972852292678778888) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211049) (lf 7969885227341442498568) (lf 7584211049) (lf 7584211049))) (node (node (lf 15944059559941) (lf 3449251) (lf 9003056050843736145988) (lf 15944059559941)) (node (lf 133603213631667) (lf 7822176177757792567324) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 909832139229970470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 8560199054298754662412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 107213658636328) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 9298113868637915480104) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832853205) (lf 972885278027612228) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527069) (lf 9002902902068126203924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 117653515730960) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 954868679756595264) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 8707773023381373927466) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 8117450201319434911804) (lf 10000375941)) (node (lf 12550791339) (lf 1116978477548142616) (lf 12550791339) (lf 12550791339)) (node (lf 133605361344659) (lf 846753702135431180) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 9002983960264349253640) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3441023) (lf 8560262138778398425162) (lf 5301985295)) (node (lf 7852204053) (lf 7084387479601361141788) (lf 7852204053) (lf 7852204053)) (node (lf 119311441649815) (lf 882810541734133802) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 7969741118750436147220) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252196339615170568) (lf 107214598438966) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 7822257252446690033710) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 945866978798223434) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 9003056024455457079316) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 855771900466610318) (lf 783718697226534928) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5302181895) (lf 1135012667536048192) (lf 5302181895) (lf 5302181895)) (node (lf 8121032745) (lf 7969741112153366380552) (lf 8121032745) (lf 8121032745)) (node (lf 3440927) (lf 9002857882564526833714) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 8560262131081817030716) (lf 11208417415)) (node (lf 1433647) (lf 95665028186136) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 1098983321835044876) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 8707610877302113878028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 116561319460880) (lf 9003074076237361938520) (lf 10403094675)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 1044940128856637490) (lf 5973385241) (lf 5973385241)) (node (lf 8389615731) (lf 9002812830075578630164) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 1135012667535654947) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 9298113871936450363438) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1044953873624399960) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 7969876236634862157862) (lf 8658034753) (lf 8658034753))) (node (node (lf 15302197380) (lf 981880382318559248) (lf 15302197380) (lf 15302197380)) (node (lf 7047159817) (lf 9150548947436481200212) (lf 7047159817) (lf 7047159817)) (node (lf 15906726091) (lf 7969795155348894924808) (lf 15906726091) (lf 15906726091)) (node (lf 3244337) (lf 9003001997752602951730) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11275411588) (lf 3195245) (lf 7969903274725300846660) (lf 11275411588)) (node (lf 7583686673) (lf 136347495546904) (lf 7583686673) (lf 7583686673)) (node (lf 121510330785989) (lf 990873288258060308) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 119859854393368) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136281) (lf 819747498674798632) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 909830485197799484) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 8117414150532183326740) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572230805) (lf 1117010368419266646) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 1116992771199991862) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1099008064269221996) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7231952432688632627242) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 1135009369000722448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663117) (lf 747672311309844488) (lf 1663117) (lf 1663117)) (node (lf 16980484331) (lf 7453331357280361742344) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 7969885253729721565240) (lf 286725)) (node (lf 1035927981531652230) (lf 1116998268757737488) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810629) (lf 828737104602660872) (lf 1810629) (lf 1810629)) (node (lf 1941733) (lf 8707709954294892953608) (lf 1941733) (lf 1941733))) (node (node (lf 5033271307) (lf 3285391) (lf 8560235113882099269700) (lf 5033271307)) (node (lf 1369129474180055056) (lf 1135023662652096536) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 134704470319253) (lf 1098959680724000788) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 8560136003903971360780) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 138551552344088) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639529) (lf 864783492666884136) (lf 8120639529) (lf 8120639529)) (node (lf 1126020317460381850) (lf 1044938474622804028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 7748515297854340235284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 136352529055856) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6936606350433440595976) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 7305757423382114566186) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3195211) (lf 8560262128882793775160) (lf 1089541)) (node (lf 128104447402121) (lf 1135026961187029008) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 1062924286098661384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7969903241739952013320) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 8117513257211776352326) (lf 1206980094371930116)) (node (lf 133053122240658) (lf 7084333436405832597532) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834291348) (lf 990896932522786854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950812216) (lf 8707836057283482812428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 954870335063883822) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 1134999473396514856) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1062957277017636932) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 8117513229723985657876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 756690501989793808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 1135012667535769664) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 6936804531906789441586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1613957) (lf 3391829) (lf 7969885255928744820796) (lf 1613957)) (node (lf 102816082649227) (lf 864783491727163416) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 909832137485139980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566579) (lf 9003056017858387312648) (lf 8389566579) (lf 8389566579))) (node (node (lf 1140973577) (lf 13086425104) (lf 8560262143176444936274) (lf 1140973577)) (node (lf 1387172460931514388) (lf 864776895597117468) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1108004270019068054) (lf 990885382885965866) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956185305) (lf 6936741465019331723284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 9297996778346138517550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810649) (lf 1044946171204460618) (lf 1810649) (lf 1810649)) (node (lf 2056439) (lf 9002812839971183280166) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 954855485616750608) (lf 4362346521) (lf 4362346521)) (node (lf 126457193447558) (lf 1135023662652096590) (lf 126457193447558) (lf 126457193447558)) (node (lf 1117020816129425576) (lf 6789167505832317108232) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227943) (lf 9002893911361545863218) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1140924423) (lf 3162467) (lf 9003002003250161090620) (lf 1140924423)) (node (lf 131403384971407) (lf 100063074762776) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 860285395295158292) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863572) (lf 7969795157547918180364) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013756563) (lf 138551552344080) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1116978477548830748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 882806688410271800) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 119859854393422) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 9298276001523035996206) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1098997064119607384) (lf 1990885) (lf 1990885)) (node (lf 2105593) (lf 8560199068592405823526) (lf 2105593) (lf 2105593))) (node (node (lf 88859811120685952419553314) (lf 864791188308672528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175328519692063694914) (lf 9150566962934502342742) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 7231952413996934955016) (lf 16846250155) (lf 16846250155)) (node (lf 3506485) (lf 7453331383668640809016) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7748542339243313807416) (lf 286739)) (node (lf 7046766631) (lf 119852807864336) (lf 7046766631) (lf 7046766631)) (node (lf 1810573) (lf 882780300131205128) (lf 1810573) (lf 1810573)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3228021) (lf 8560262135479863541828) (lf 13624270987)) (node (lf 1466419) (lf 1135026961187029016) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 860285396503117862) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 7969876222341210996748) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 107212853329948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 864783494948585512) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1098981670956818492) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 8707745989688981749780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 92361661284368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 9150539925943575281722) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 8117197971152999383048) (lf 15906676933) (lf 15906676933)) (node (lf 3260685) (lf 9002857878166480322602) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8707854095871248138296) (lf 1409392645)) (node (lf 128105521160329) (lf 756690501989793816) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 666609717040283660) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 8117513223126915891208) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 3441021) (lf 8707836089169320017990) (lf 10537246853)) (node (lf 3825623061) (lf 783712104586002460) (lf 3825623061) (lf 3825623061)) (node (lf 103366625961301253300994070) (lf 1062954526560845862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554793) (lf 9003001976861882023948) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48929945329673) (lf 1135014320159031342) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 7822239238048180518958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 909835989198389318) (lf 16980353237) (lf 16980353237)) (node (lf 1056891) (lf 8560262109091584475156) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 864776894657298448) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 963875880890449984) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 8560118010396182773810) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 7969903270327254335548) (lf 4765048839)) (node (lf 1941675) (lf 92366493253656) (lf 1941675) (lf 1941675)) (node (lf 64327403610195) (lf 972854491702034444) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121131093) (lf 7969660049559096819724) (lf 8121131093) (lf 8121131093))) (node (node (lf 10035172900632860393480) (lf 107214061027344) (lf 8707908153360427843666) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 864776897878818844) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 860288695843356722) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 8707628896098669903892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 8043645202929371578414) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752254075040) (lf 972892974609006674) (lf 140752254075040) (lf 140752254075040)) (node (lf 2023615) (lf 8117396146029278461990) (lf 2023615) (lf 2023615))) (node (node (lf 1581217) (lf 1116985074618007568) (lf 1581217) (lf 1581217)) (node (lf 4765294601) (lf 1135024762163740750) (lf 4765294601) (lf 4765294601)) (node (lf 136355080077480) (lf 7969759126551875895304) (lf 136355080077480) (lf 136355080077480)) (node (lf 3195179) (lf 7969903264829696196658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751602697) (lf 3342691) (lf 7453376426261984362564) (lf 2751602697)) (node (lf 1071961176664260750) (lf 102262098051096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 882810540257738772) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 107214061027352) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 7084333443002902364200) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 8707691946493453205524) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 963886881576763476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1098999268176199772) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8707836071577133973542) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 100063074762768) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 9298276023513268551766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 7969822176946659196936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 8560136028093227171896) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8707773031077955321912) (lf 1204357)) (node (lf 3825541129) (lf 116555749425168) (lf 3825541129) (lf 3825541129)) (node (lf 43435743043599) (lf 909801897895477256) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 8707854102468317904964) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 6420223628153316507676) (lf 3959840787) (lf 3959840787)) (node (lf 121510330671253) (lf 846767995786592294) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 8117459182130410602508) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 107212853608476) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 1116985074618318888) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567320846287716380) (lf 909834883244310596) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719085) (lf 8117459186528457113620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 105557411430416) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 9150566947541339553850) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876165) (lf 6272559592575707807752) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 8707746001783609655338) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 7305793462074738245692) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 954848888546885656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133604958691475) (lf 765688908842614796) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 8117540244724680163336) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3359103) (lf 9003002008747719229510) (lf 3154255887)) (node (lf 7852154901) (lf 819740901605031964) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748167) (lf 860285396771553322) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 6789149498030877360148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84626873552489231146975240) (lf 954870335600754742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 9150404811357684154414) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 1062958376529264710) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 8707854076080038838292) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 85769423388688) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 7969840214434912895026) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 8560235109484052758588) (lf 13355786375)) (node (lf 1941693) (lf 837765192095219736) (lf 1941693) (lf 1941693)) (node (lf 51132995624981) (lf 1044912086343999500) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 9002677717688710758412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 105557613084688) (lf 9003002018643323879512) (lf 5570453523)) (node (lf 101717107957927) (lf 1116978477548552220) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 909824987639660594) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 7231925398996240449556) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 1116988373153202222) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 1098993765584724050) (lf 827427) (lf 827427)) (node (lf 8658067569) (lf 8560136018197622521894) (lf 8658067569) (lf 8658067569))) (node (node (lf 1384581) (lf 864786790262095888) (lf 1384581) (lf 1384581)) (node (lf 7047159877) (lf 136347495825486) (lf 7047159877) (lf 7047159877)) (node (lf 109412288176133265261412394) (lf 6936777487219280986120) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326251) (lf 8707836078174203740210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9195012228) (lf 3260777) (lf 8560181070686570725444) (lf 9195012228)) (node (lf 7583686697) (lf 105560632983576) (lf 7583686697) (lf 7583686697)) (node (lf 119311307530437) (lf 945837291984273428) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 7969822179145682452492) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 13086867480) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023607) (lf 9297942731852075089960) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 882810542942093372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 7453331363877431509012) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 1135023667417153620) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 963870383332311094) (lf 532543) (lf 532543)) (node (lf 1089999768121016514) (lf 1099005860212703295) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3285391) (lf 6789203553321033809962) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 954865381221548048) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663173) (lf 860268901815189512) (lf 1663173) (lf 1663173)) (node (lf 1639378441600868458) (lf 9002839845076273135624) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 7748515317645549535288) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 8560235107285029503032) (lf 1597575)) (node (lf 11342766217) (lf 1117010363385823248) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 990866691188293640) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 8117459179931387346952) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 9003074065242245660740) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 756690506821730332) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 909818390569893926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305946681) (lf 8707773006888699510796) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 963862686750916648) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 990899676537126980) (lf 1810651) (lf 1810651)) (node (lf 139104664527037) (lf 8117477200926966628372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221199) (lf 119852807421968) (lf 221199) (lf 221199)) (node (lf 565315) (lf 963875879145553984) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 7231790284410349322248) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 8707809052178392956970) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3227987) (lf 8560172059089269456956) (lf 1155205)) (node (lf 11745452171) (lf 1134992876326060056) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 882810539720867852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 8560280116893024223240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 3473791) (lf 9002983996548232970314) (lf 11745222795)) (node (lf 7852236821) (lf 7822257242551085383708) (lf 7852236821) (lf 7852236821)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 8560036929110215540756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210760) (lf 1116999922186387510) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7010609527555859234970) (lf 7896044228741662457902) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 972888583004946506) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 9003074038853966594068) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 819747494782369808) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 8117315064743311228936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 7305793456577180106802) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 8707836083671761879100) (lf 13355901063)) (node (lf 3154468903) (lf 1116988373152940056) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076869) (lf 1098955282677751820) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641205973) (lf 7969759128750899150860) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 117660831105040) (lf 9003056064037875679324) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 963856089681149980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1062954527366152242) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615707) (lf 6936804515414115024916) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1135012667535679552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696767516) (lf 963865985285799982) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 876611) (lf 1044953867785855064) (lf 876611) (lf 876611)) (node (lf 8657969217) (lf 8560172046994641551398) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 95665028186128) (lf 1368103) (lf 1368103)) (node (lf 1477237858288320520) (lf 9298122900026426048596) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 15906726059) (lf 8560090965708674318344) (lf 15906726059) (lf 15906726059)) (node (lf 3309873) (lf 9003056040948131495986) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3244397) (lf 8560199085085080240196) (lf 1138699)) (node (lf 4362412049) (lf 138546787237912) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206611) (lf 1044940126843371540) (lf 134705007206611) (lf 134705007206611)) (node (lf 113038991888536552793096246) (lf 9002839847275296391180) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5704491029) (lf 13087146008) (lf 5704491029) (lf 5704491029)) (node (lf 4362543145) (lf 9150404808059149271080) (lf 4362543145) (lf 4362543145)) (node (lf 1126020867820241098) (lf 972882535489667132) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366109) (lf 8560136008302017871892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 1135007169977909302) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1099008059235991647) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7453313361573549899818) (lf 3350935) (lf 3350935))) (node (node (lf 819750800968704134) (lf 954868679756480528) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832722117) (lf 860280996443275272) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 7748479262460251439112) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8560181064089500958776) (lf 90119)) (node (lf 1384489) (lf 1135012667535654928) (lf 1384489) (lf 1384489)) (node (lf 1941701) (lf 860290892048072712) (lf 1941701) (lf 1941701)) (node (lf 2072813) (lf 9002857859474782650376) (lf 2072813) (lf 2072813))) (node (node (lf 5033385995) (lf 3441009) (lf 8707809066472044118084) (lf 5033385995)) (node (lf 1369155863667130408) (lf 1117010363385823256) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 121510599237829) (lf 1098983322371915796) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880279) (lf 8707709956493916209164) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 7822284270745919422504) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1044940129527726140) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 7969876226739257507860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 138551552344176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575929) (lf 9298023806540972556346) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 7231754255613330292744) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 7453331375972059414570) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8707836081472738623544) (lf 872488965)) (node (lf 12416524425) (lf 136347495825424) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020455122562727954) (lf 1098983321566609416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 8560199052099731406856) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3375485) (lf 8560235114981610897478) (lf 10537246859)) (node (lf 133053390676114) (lf 7822203199355556839452) (lf 133053390676114) (lf 133053390676114)) (node (lf 1761367) (lf 990883183862710310) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 9002983962463372509196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 9298275998224501112872) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 1062957271447494724) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 8560235087493820203028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 783712100156669968) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 954868681635692608) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8117233999950018412552) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 7231952437086679138354) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3359063) (lf 8117459208518689669180) (lf 1105927)) (node (lf 1053944579064422538) (lf 92364211552280) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 9003074032256896827400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957193) (lf 107212852920336) (lf 9002984000946279481426) (lf 1140957193)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 1044940128319766570) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956185273) (lf 7748398204264028389396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 864786791201767470) (lf 1548349) (lf 1548349)) (node (lf 1810593) (lf 1062960569982378058) (lf 1810593) (lf 1810593)) (node (lf 2056431) (lf 7231952430489609371686) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 963862685005709328) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 981902372551442510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 6936741458422261956616) (lf 128108541542568) (lf 128108541542568)) (node (lf 3309863) (lf 7969885250431186681906) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751537157) (lf 3228003) (lf 8707908141265799938108) (lf 2751537157)) (node (lf 131403384938639) (lf 1116992771199516696) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 860288693830090772) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498644) (lf 8560090967907697573900) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 85764256006168) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1134992876326748188) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 891817741928415288) (lf 16711885013) (lf 16711885013)) (node (lf 16980599019) (lf 7969822183543728963604) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 13087146062) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 7822284278442500816950) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 1044956072647655516) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 8707773021182350671910) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811084653856798556166) (lf 954863182198259728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 9298140915524447191126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 7305739390291907379208) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 7748479288848530505784) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 7969903268128231079992) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 136347495546896) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941645) (lf 891817738707189768) (lf 1941645) (lf 1941645)) (node (lf 7449960495) (lf 8117450172732132589576) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 3277173) (lf 8707836088069808390212) (lf 11476885643)) (node (lf 3959873587) (lf 136347495825432) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 801731999512805414) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 8560172032700990390284) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747780) (lf 954870333855924252) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 9150449844055423057960) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 891820491177246788) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 9002893894868871446548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414155484147122316) (lf 95660598820880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 963872582355566650) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941733) (lf 8559919828922833928200) (lf 1941733) (lf 1941733)) (node (lf 3293453) (lf 7305793452179133595690) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 9003002001051137835064) (lf 4630618117)) (node (lf 1044936279962468488) (lf 783712100156669976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 860278797688422412) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 8560235080896750436360) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155205) (lf 3473789) (lf 9002983994349209714758) (lf 1155205)) (node (lf 7852204083) (lf 9150368772665060474908) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038939215151126) (lf 1062940778773078054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 8707908114877520871436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48932092846101) (lf 878304194132918326) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 7896026214343152943150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 990900776048754758) (lf 14832803997) (lf 14832803997)) (node (lf 1056887) (lf 8707836061681529323540) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 954848888546885648) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9150548936441364922432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 8707691962986127622194) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 8560199080687033729084) (lf 9597689991)) (node (lf 12684976269) (lf 1116985074618007576) (lf 12684976269) (lf 12684976269)) (node (lf 48933972369429) (lf 990868890211549196) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 8117234002149041668108) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 107214597963792) (lf 9003056058540317540434) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 9150449837458353291292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 860290894866645042) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 9002776801278559600660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 107215269249088) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 864786793483468846) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 990907373118521426) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 8560118003799113007142) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 1134999473395925008) (lf 319523) (lf 319523)) (node (lf 7047159879) (lf 119854284357710) (lf 7047159879) (lf 7047159879)) (node (lf 7315742795) (lf 8560054936911655288840) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 9002920932959310135346) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751668233) (lf 3178857) (lf 7748524331441874059332) (lf 2751668233)) (node (lf 1071961176664227982) (lf 1116994970222805016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 882786897200971796) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 7305739392490930634764) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677893651) (lf 107214597963800) (lf 1677893651) (lf 1677893651)) (node (lf 8120639543) (lf 7822203205952626606120) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 1062954527768805432) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 981901280086278228) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 1116992771199713334) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 1098999263142862940) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8560280133385698639910) (lf 3195139) (lf 3195139))) (node (node (lf 96218610196615) (lf 1116992771199516688) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 1135043453861691504) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930661) (lf 8117396129536604045320) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 8707709980683172020280) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 9002920936257845018680) (lf 1597573)) (node (lf 7046897705) (lf 1117009263874179088) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339946054) (lf 945830694914506760) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 131407344877742) (lf 7453376393276635529224) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 3408249) (lf 9003002007648207601732) (lf 1155085)) (node (lf 7718002739) (lf 6862945485923151052828) (lf 7718002739) (lf 7718002739)) (node (lf 134705007206549) (lf 882810541465698342) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926621122665) (lf 8560181039900245147660) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184553) (lf 954855487496159272) (lf 136902151184553) (lf 136902151184553)) (node (lf 12839492372788973043740) (lf 945863686705791044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 8560181044298291658772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 5234688016) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 1116994970223247418) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 6567707497755597504520) (lf 1892455) (lf 1892455)) (node (lf 3391763) (lf 7969885246033140170794) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1122437) (lf 3539279) (lf 7453367414664683094076) (lf 1122437)) (node (lf 10994736874783047434250) (lf 963856087935844376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 860285394758287372) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8560262102494514708488) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3383707) (lf 8707908146763358076998) (lf 5301739535)) (node (lf 4094107669) (lf 9150404801462079504412) (lf 4094107669) (lf 4094107669)) (node (lf 119311441748119) (lf 860288695306485802) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 6936723450620822208532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054144109948558278664) (lf 963877534855512118) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001394393267) (lf 9297978763947629002798) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 1062958370959122502) (lf 16980353237) (lf 16980353237)) (node (lf 974959) (lf 9003001981259928535060) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 1116978477548142608) (lf 1564823) (lf 1564823)) (node (lf 5839118407) (lf 9298140903429819285568) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 7453232278088559411208) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 8560136024794692288562) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 8707809062073997606972) (lf 11208351879)) (node (lf 1941645) (lf 864786790262095896) (lf 1941645) (lf 1941645)) (node (lf 64327135158341) (lf 1062954524816015372) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 7969741114352389636108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82814444134824463330082835) (lf 107215269134352) (lf 8707908156658962727000) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 954848890426392604) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 972882534818578482) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854496202495295672) (lf 7969795161945964691476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627467) (lf 107215269527616) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 954858786031042606) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 990910678095855704) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 8707709970787567370278) (lf 8658067521) (lf 8658067521))) (node (node (lf 1876137) (lf 954858784151683088) (lf 1876137) (lf 1876137)) (node (lf 5973254153) (lf 138546787516494) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 7231925392399170682888) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 9002983983354093436978) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92368171745412) (lf 3391851) (lf 8707755023276515573828) (lf 92368171745412)) (node (lf 4362461201) (lf 1116998268757737496) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771155) (lf 972882532805312532) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 8117396131735627300876) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190542357) (lf 116561319460888) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772715033) (lf 7084369471799921393704) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139091) (lf 882808887433527356) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 7748479269057321205780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 9150548930943806783542) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1099005865245966440) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9002812842170206535722) (lf 3293443) (lf 3293443))) (node (node (lf 127004935774343) (lf 102262098051088) (lf 127004935774343) (lf 127004935774343)) (node (lf 1810635) (lf 666607518017028104) (lf 1810635) (lf 1810635)) (node (lf 1639378441399517284) (lf 7231970428395444469768) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506491) (lf 7969876246530466807864) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 8707809059874974351416) (lf 1204363)) (node (lf 15637749927) (lf 1135024762163740688) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 1044940126038065160) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969261) (lf 8560181037701221892104) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 7969903275824812474438) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 9150341751067296202780) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 945847187588923430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66527500640313) (lf 8560235083095773691916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 878301994572759086) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 9150548923247225389096) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853149) (lf 1044942878508122180) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 8707773011286746021908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778267) (lf 7516389392) (lf 778267) (lf 778267)) (node (lf 581699) (lf 981890277923471424) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 7305577260705321746440) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 8707836073776157229098) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 8707746011679214305340) (lf 13221601413)) (node (lf 15772016811) (lf 783718697226534936) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 882782499154460684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 8707854069482969071624) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 3506559) (lf 8707908148962381332554) (lf 11745222791)) (node (lf 1387141674337452052) (lf 837755300114546716) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135804116164759) (lf 891817740988891178) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238745) (lf 8707610881700160389140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150620029098) (lf 8043618181331607306286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 972888576562495562) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8560054953404329705510) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 837761893560287248) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 981901273039798350) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 8560036922513145774088) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 7969876243231931924530) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 9002983988851651575868) (lf 13356032135)) (node (lf 3154436111) (lf 1135002771930857496) (lf 3154436111) (lf 3154436111)) (node (lf 64327672078421) (lf 860278798225293332) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664461525) (lf 8560054939110678544396) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 119859854393360) (lf 9003074078436385194076) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 860290895269298232) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 981880383795314734) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 1062968272133914712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 8707745999584586399782) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 1116988373152940048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1117009263874408532) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707664918298619166728) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 9003074055346641010738) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3260781) (lf 8707773037675025088580) (lf 1006739467)) (node (lf 7583834153) (lf 963886874261880856) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785941) (lf 1044916484390510612) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 7231970430594467725324) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980732527781374738436) (lf 136347495194648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 7084387486198430908456) (lf 4362543129) (lf 4362543129)) (node (lf 990912328639266970) (lf 972880879981101116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 8707709960891962720276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638229) (lf 119859854573658) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 9298276005921082507318) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 7969822195638356869162) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981531660455) (lf 963875879145439248) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13624713357) (lf 765686709819359240) (lf 13624713357) (lf 13624713357)) (node (lf 1941739) (lf 7969840191345168711688) (lf 1941739) (lf 1941739)) (node (lf 3408193) (lf 9002893914660080746552) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc27a44af8a8212ba259c541096512b62a084ac8963150425844178a86105a20dc54308350f9e1d083e687d70e841f543e587420f92213c3a3084d438e23290e287670e941d95203843a47521ccc1cd073147061bf91c0a3a30eac8e851678b62459a8cbc5d3232d45b631d916ca2630e74898514f8396453a8a9c05522a5456e1bb915aa21b161c886426b870609aa1f9c3a907e50b7e1c082de85c70e0417142e587020b9221ec3ab08790d161bf8344867f0dfc19f433d86fe0cf2222c3ab088910fe1d5843e85bb0e0416e42e187020b82335c0bd0cd50f1e1d383c6878b0e9c1e243c1874e0f021e1c3a70785110e1d5844287270df41c9439586fa0e521c8c37d072147be1d391eea403164c8b8436f83920dba89dc381227547fe2c286628f47226c3d151fd81be04323dcc7b9034947ee2b58662a3f31fb4426c86310991fae44d87ea83ff07f40ff80110ac2076a8fbc1c9072d47d602b91ed040147ce2d785a70d9d47c63a88267037547be02f85b1078d47b605f80bd004547ae8f5844d08ce118c78251eba3d6116c22b8f06a3d73c8c237908088830eac22051e988b6420a8f3c46f08b642123dac8070f6947960a486e3083e13d21d9c0390765226644d8898a3c7478c8f28a4505ea29028f2c30d05f62bda8f1c30f05f20c2c53051e19c06363c0b28da8a3bf477c8f0816902d635fa8f0cda702ca36322e2c5a70b89477e6cd8d8502ce38028eecf0f2122113c84451db9e6e425c22c90caa3a71cfc3a28720888318ec22042f785ee474a8ecc14d014e061a220c0e90881475e1d485e70ae90d061bf8340a3ab00dc039c05300e52bf62e880830abe08dc43687d58ff61f5217bc2f706120bcc57e42f7961e0bdc5b551d394ce293c1788a76a3a3037c22151cf802e007403951cd8b5647228e5c01b00e5472602982028b5716bc2d58750a38f08ec19f51c584f62d428e1c3ab01be11028e0c6eb068146fe1d58440a37b0e9c2d283c4a377169c0ff434386fe0d0a8dcc37f0dd60d0a8dbc14f031946d63a986490e1109be1c1826ea3670df40e48390a363469c846423383a2020c11951af84d646b630a86130ae942360e88083047141c68d6908d07a641c28d6c3d9079a42aa8d5d1ab026604b472451ab9cea04ac72643998ed20e628d4ca23136e143451551a790e21e1a8d2c0410209468e3a2873d0da9468610c820b1cb1467e6e0820d1c8546763aa8708a33700bc8c9519986fe18b4318833ea32f07440448238a32b1994317849ca32715fc1d751918afe17441ce81d1010600bc11c87cb075d20464308810a31f165402281daa31b164c331518b8e3e46262448664a30f204c3cec7fb0f3946167168e4108ae383a8c1c5690ad61bda880c5b12201460607e816ea2ff0df43b481cd072945f63b18726a2f71da40e6839686df0dbc3b18396a2f31d5c1c5483f8afa20fa8bbd1630ebe1d428bac6b50d8e1d428b9c089046d45c602081daa2df09d413f89d4a2db03a422242d186f20b428b5c781101545a61d38059078d459e16a9100a2cb008c882829d05c11eb645587aca2c71b9c3728574a2c3177c30b515f86fa1d9c1898398a2bb0df41cc45298dd214a439344318dda10c4280515b8dc60524196514f8a5e153289ec1db008a010425241918c7603a4152418f831e069c0c851398abe453c2fb4781914a1e0236bd139227a37b42ca91568da71b5c39f86d2a2b3211c45b879ea2af0f647fb51558dfa17da8a9c5670ac20f128a8c55f229f21e44518864a29b18742f9514b8b9e17ca8a4c5d10be5451e37f85f4a27b44f48a2c03700e9450e1e58ff6a28317dc89fc80d10fb224443e513d80aa40141e585951fed44de0af81068f9744dc3e5513b8d1e049417051398b124092411c823226f228c4045135818e37b2899c019002601d2898c581006211bc1d7512f8c721bd4153512d8d1e0494262479b910a1e6a895c82311461e1a894c6ad0d721d42893c1670149449608a8673027a448e35491218f4e218c44f511f892201ea087c1ab035209bc3a582e282131ba4280407b821e0054084407980f6004403c511d8b8617e635986c50ea10b5e2d3822305ae016e02d82028beb17e42a885f4a2371cac08251198b9e17da3e4c5750c2e18b43a8472b81b603640dd426d870609b2394c7290e7a1caa3bec77d0f9120763e38861103920ae41587ca902b228c411476d8eda2052438c8a30f95001600280010ba208da41fc6ff0bed1dd63ba883e8ee31dc443848178ee2205a88bc827112220f288ac7790fa5444e2fb9111904620ae45188788f8722943e14269870609a23bcc7791055443e3e188a50f994436247910a8f83228c3e0510b874a0eca3e7c8910f9d442606f847902191e564458794a20f047c0918022a20b048408e8022872f0df41cb510382a21402880c05f040543fe06e82a48cd71d0c3a0823d04d9199633585650cc943f687e90ff060e0bbc53050ffa1fa2dac1768a76a1fb0c0417482ff14cd43ee06e90f98c620a9287bc1a9035e063287ac1ab03620632879c3cb07b20f5470d50f18ad60a6c10248cd919a255c46b892184f62482466c8cd125209dc47050ef81ba008c2b982a6a1db09e4875c28313a543a617f83011205233613c82831199439e02b805b0375439613c828313bd438e225845d1e49) (ReplayFast.packedGroup 6 0x12ae26d8f3082870df48bd83990ed214ac2a684cb09c2050c28682e7037e12ac0ce81a1016e030c0628a7b01ea04f4322d1e302d912ae140835f05ce06fc45d88b90c16150c1738755037e051436f84ab058e0c4404d8a4f163e1e7c0359214895705141bb81bf0cfa12ac322832c917706fc5c48a7b17960ddc0a2806b022a04f42a0929e82870d7c0a14831a47620c233ec1bf028a0a3c25580b716dd050e17381bf0cfa050c5c48a6f172247c407a8115244220c20a1c281037e0ddc0a2800f09560c4458a8a4f02862c7a007c6df028a1d540df828f065a1fdc3f887b3114e05bc38580f50c32240447f8a7b0a86003a255c4ab0a862dba45cca6f17221ef68f8806b022a04f433cc7a9106d0a5e1bb8145052e2f445458be5028747c42a18142852f19e414b8b3506222bca33ec1bf034202dc062929514f622ec3d742978a7e0ddc33c84ab25462c545278297163d19e629f8377051e456c322c7f7034a044c08d8a8689572dbc5bb8a67052f47c40a1c11502331edc41b409b8a860ddc3f8882f0ef6219c197832d0832106c04485d3052e12ac2ce83eb0ef219f204cc6df0dba2e52007c6df028a0ddc3aa81bf051e0cb43fb87f10fe61ecc0d288a710da050c0b881190c8a1c2c45c86790132026c00785ed0f794a8e188915d0e7e1d0494952a1916605c294dc7b30fed48760b788b323392fa60a286df243a05c25eacbb906fa0e648bd835f05ce1da40df8b9706ee05145ea8543016e4a6c283850f0a9a2f7c26584e1151e2fa407a806b022a04fc94fc7a30f2d4a6e2a1814506ee4a6c5ef864f01fa46043d7929d8fc60b1294dc52b0a9a13845478be901ea045490f816ea53322cc3845297847a09b2948c1ed04d609a43a59290a52b06740618170a52707b41379291836a0b8a922c42b22591b6e1af92448c8b191436d919ca51f027c946c79110254a2e3bb87d2828703cc0a15289904e1dca943c7490e4d49561bf9254a50b417c77c846f20714a0e24c910aa503054428f818ca4ff0374085527d8a6643d293dc5630ade199a14cc241053149e63d98802a4ef14cc8db5275821a054c06e91c0a4e716241149170a48b491411d8397034e06ac92152718e8e488a937c1ab072d49b610d8268a4d707e414cc299004549060a29240a4d3052c0a68022a4830d4c9205267822604f2932c7370961498e0a581010315498639f87450e4d497e3c88882a4bb1d843758726a4b720bc20c5259843e480292bc6870ea14956377834124a718d43a8525187e6104a927c02f0145493602a8074a4971bcc1a152498bd60962923c62b0ccd491611d873d0e820d0c0d89222a487488c3a38342a4831b7c197523f8b22442a91ec88f0ffd48ee42484b0a41702cc0ce920aa4731e443de523781da04da056c0ad0206062291ac77110f548ce1c591dd027948c688282e2a45f02ec20d522d8dea1412915c0f70271050e0a1816ea4530edc913c67b023612c2912c6ef02a60a7c1a25223847609b2910c7a30271487e3d687b8a43b1c2c459c7b51165486e0a486e3065d48660298200a42f169c1005215822a04f2909d1e3026d484630584188ff71fec458520f82b61bd4281520d81ee05ba905c32f046209b2904c03703b5481e1ef8412a40b16142e451f18c160edc20d51e5806e45ba8f1c7ad0f4147763d38802a38f0edc1ee51af828e1b7420f84f48f631e543d84077806e01da8c9c775101d45e63ea87bca2e701048b7c58903b5459608a8138a2ab122c03d5127809e01440dd5125834a21aa57ec37d073123063f8832c917f03a431d82a6917b004400d810c91771e8c09e48b98e1215f438548b7870647c245ac1d115f922ae1c0916491530e0c8d748a589ae4492451d1eb23b9226e0169126912715f48aa48918a7e4792445c383238d0bde8f182f690c70a048b7486186ea45e2429c39d2325201e2e99172821f06b4087423583a208d211cc1d1047108de0e8823687db0e841f642d386f20b4a0f4c1cf03d107960e781e483cf073c0f341eb839e07aa1f4c3a107d10b3e1bc82ce86570ddc195438b86ea0e2a1d7c39d075d10961d18424877b0e7c1de442187461082214c3a30851108e1d184228833150c20c47b7900e1eda402c80710091fbe40387ee8f53201c3d441a590c606923d9c8630f6520d643188348ff7218c42947a790c61e9a007c7fb001d1fe63fd87f88f231fec3c847858ff61e123bbc8610eed1e3e430878e90832184420488991162222419c88b1065208644588208fc7226c3f14849913621222eac8ab0ba9035e45580d6911f22ac4544845915621123f9c8ab0fe51f8645587e090cf22dc433477b916e1dea428c8b710a1211e45b8846905f22dc41747f1916e1fc23f3c8b70fcd2216442888e90bb221442e485b9122216a413c891104d1f6e44887da8f1722443c547d9914a1f623dfc8a30f7d1dae451876a9073228c41c473b917a1cea43bc8c10e7521b645c873a90d722fc39d486991761cea433c8b50e7519f6449867c8bab21dc2ea455f90d2157a432c8670abd1efe432855e8f7b21b42af47bb90d6157a0d2c7bd03491ede3df81a48f2f1eec0d2477b8f6e069206bc79701ad003e3bd800e8eef1ddc00747738ee6003a3b7c76f001d1dae3b5800e86630ddc198432986ee0ca2196c37706590cbe1bb832e89eb)) (q (ReplayFast.packedGroup 6 0x442a971c5850ccd4b862ab85bca38712d48e152df8b4a0f1a96ec62901aa109296dc0df02154b662c8848d07654b5e2c89282a5ab0dfc1be85f701464b3637c815f06e50c6e966831aa5a7010c88552d18b220eca8e8c62f23a14b3e1c0837d06314b363a183810e9a0df418c86cea5970e041be92c5191a4b3465882af25954b369628c8d07020df49008c5f055a4b2e18c8c90a59300dc963c59303b54b161bf838105460a842b292c3802a076a0fec3810706014c0fe521589ae4852960c35710c14afe1bb86df10cd4af63f387fc887315ac1e284390991494e31c9252a5771b7c3855297804647b494b52b98cae197c8d652b784da09bc11f81f10ae94ad633984d30d414ace0ad86f50a014ac63af865b0da14abe3b286d0a55b14bc955c76524c94aa60a292a78dbe0cb2952c36723714a6e29887610c0e0d9c39352958d1a0b92932c1cb0a9948ee3b292218a56153290ec36b072d478e18b91e2a42b045433984aea4171fcc43651e38ece45725f4c35317d10b4e17d81130cea0b4a8d4c16902d639328cec5b7164d43be09284c8a0cb19cc35240e381ce038c0dd4fa9838a0d5c3ab82ff07152f961bf814f03752f560a7834297a301ac93349018a7202b448080228133046c04c4bcb82fe1caa5e1c7f30ffd2ed629e8726972b053c8e04b918c62199a2e6c535039646da2e5c5cb0ac217325c6c23b06852e2608d867b034a1fb41684b85817e07e41374b77885613125b9c14506ee06fc5b9816d0186031c3cb87a302692dce3d787ab0f461dec062813495172a2c0aa82a096df162c3314b55809207a2571c06b02792a2e0c88a8b05452b6607a81bd02dd2b5636e870a95831e9c3f64a238fe61e82197d29b02dd003e007867917720cbc47fc5330cd50cbe47f831d11fe0cbc5d4864f0a661be43328a77064603ec5118151176a142483281791e6d288e1c08ba90c9e1be43328a0504f62d440f680b10312288c2848bb515822b6417280dd15a92b660da812504de1d04274854c95ab0a9c897863b0a012b063a286890d1e470c2804a239d5a031c5118e40951718e428048ff970a0cbc5d4864f0df2199453b80fb11fe2dac87e828f1dde1ef47d848ff91fe2812511d127141f00d403a48ff8a660a0413d8b0f16a207b494880b111fe06bc0d882e30e9609ba47fc249031922ee08e82dc865f14e4197866b81620d948db432f941e28145c28a770cd60c8c18e86df238a070c1bb853912b207b447f8141036205441378269176a1d04118853f0a9a2e8c19784e1016e1fdc45d8bae91ff0e0429c80ad23da06ec134823d220919ae5078b850dbe1d5447f866a941f14e405889008cd72e145b5828f14ee044c87e8a050a7201ac4ac82a11ba609ec03c8b511746182c3358baf09c215347d58741141e09bc0d880ad23d9283e0f781f1044a0f147d683cf1f5123fe47f8a049203052c48048ff816214e44ac828104f62c3c5a881ed252208f447f82e305ba1d2c344826f054e06c4480c101031123fe29c81af015a441245dc115034922e6147915a90ef0a3c1964851823619aa3dec0dd054119f609284c68cf30dac8bd466b8a820ddc33d828f05a21fbc43b44f5816e02d45aa44ad888a128a255c82f108e499420d4399a3da09ba0cec3ab075213fa04cc67b05a1003e0078acf15ca26dc1be876907320b9c04c8ad90c9e12ac2a684cb15b228ec0ce81c301f601ac3f287a7027d12ae1be839905ce026456c864f0a0e147457186dd233a22b43f1819d95b228ec07d82c3050209ec54f8aaf25461b6c55b828f158102663b4852b0a9a2b5426584e1016e28ec56f81c30f79003e37c800f144e281404c8665142e143c32780fd033a13d4511419d895606f44d040998ed24574173852b0a9a283c26584e10c16268450e80f5037a04541db81390f3e1e843f8882f108e1eb48f88417095a12c40ce80bb07be1074399816f13be46a427e87470dea482c4fc400f8df206fc5ea8099001e19945d4850f0c9e03f42558bb509eb147403d82968957051c36e921c801f14ac5d1800f0a1a2ed405b8543037e29dc07a806b09ea12ac2a687410e7a1cfc140827b161e2d440f6826b04de08ec0d881b50a0210c41728433054d13d653b80f5037e2dac87e8379022604d43cf87a50ef605863ca81610199003e5d180b7037e29dc07a806b001e1534255c4cb09c22ebc08a91f10cf204da0a1c03500ea026e00d8104801f1d0439f8a7700d603d437c828104f62c3c5a8866b001e0c740f6826b04de08ec0da80bf06e60b9477d8e01006a43ba007c27b16a20a0458787410e7e29dc03580f5174602dc9498b6b21fa003c6f78ee9170a00d491180bf00e902661be814322f60e643b480990a0e143c2a68bc30996150c05b82e7037e0a0458c831106be2dcc5418b8d06f2044c035813d028a4a7a04cd17b037e02640ce80b71786193c8c087b31162467436f835f171102661be839922f61be4332809900f60d7c04d42978c9e03f479b409b850222e407a8f370c9e2c645c68311001e2dca04cc37d073245ec2a2851d0df2199403d835f0cfa09ec14081bf013222e407a84ab01360a5a255cb8d0c9e12aa04dc60b0a861d540df8377028a003c0b787ab10a21dec433809b09ea0444336841d098922e61408a6f149e003c1888a668cfb2f0c53d864f01fa) (q (ReplayFast.packedGroup 6 0x1c8c6348c7d0dfe097430e8b62a5074b149418c3d04a60af467a5283a596094c94152cba5de30e2941c2bd19be089c1148c07980e0f646834d7b994235ec62092832596320497982bb19dd4bce96282270452308c1ec8d70a597310412b92cb18724b14977c22704522fc41ec8c52a5970aec6155283987a095c6924d7b98b6095c6bd51bb875e44fc2f94d678c460a8a69ac811226132fe2c185c299430dfc1c0840298af01240958070988b0a349774c4186fe0e043de4c3384ba0e1c142428784ba0a1a607c5d1112508e604284ed07d507fe8dd8239186631140ff8c53260e009c60f41ff84724c1c6198c45047232840ff8027188107fe11c8c33188a34c42ca8bf1005a2fd46568ca1181e0eb462b8025263a1874965887310fa4bc42e792f303fd315e6198239260e32fc62b84071a6334c40158027187934c6605802f17e1315e62b8027184532fe2048239260e32fc0158257184532fe11c93072376328465f4c339866311697b8c44997f4c2c68f4c45988a08e42049308988b46ec2048d1e986707fc97b91bb0472328498c93071866347c6988c1f1ae2314c0228595018e10141fa8d671a86173c042809f0f22220c44983d11aee442c2468d5a986708e49838d35197e17442e78c330c3a4bca619cc3325063112979c239260e4bcc0638c0b07ea304a979c21b07020df450189ed25e64c341748ccc9a6b08e46508d3507a6308a65fccbf25e14b2e2bb859922164bec696c61d0b7932fe11c821b260e081c650888110f61e3c3b89309008a165462092cb0aee187465f85990b7a4bec8854cbf847232846078cbf018e4a0c04f80851a594bee1e983cf25f6123460c52cb90f61dc4440878f10f221c411c8083046e027c2bb821b260e081c1c0837d0c3a09dc0638b692596300c17785bca643014c5075319a5ee46ec98c84071a3d4c66203931898832fc41e98c40a6334c2411c41ff84720e0c1c081fea5ef08e498391bb0472328498c92f6a63f027c13d8236a63b0e041c1820703fd4c6e13d828314ad4c668dd823919420f641e68d30a37708e41c08383043e46ea98bc62f237d4c562c2848d22154c4e37e9118a6231afc2e1530f8106021465d92831a254c361bf838113ee0a3c4f653099942343c9839308a617343c984c3d318154c1e10e81fca60b0614083530381aa1daa980c11520ca4bfe8908138a5fb0a0c13d8b48a5f7309c34d8c02a5f315bc33152f7983e0f2c60752f58022006c085431b87020df418d52f386fe0e041c182a3054215ac00d8204a5df0dfc1c08d2908063342975c083013d4b2e65083810706165c2cc820500a6303a941c37f070644362f38093048d32c62e983e8995b086c8b84ca98a8602ec0d24ca187020e0c64bc5b100be0812649c4b500aa0f1a648c0890ba60faa646c0850145322e3f687a70271317e317866085530dfc1c080e90c760aa2617c04322192fe643e85f6880301142ca910a84730dfc1c092cb080200940eb8239185e009c017802d17f2325c62f82270f7a324464682af250632c211cc40100024b2c1bf838104ae092c1298cad1916324c2e88ca118be1ef464682ab064e324411c822910e232a464dc87925e110062008c5f25de1004979825306e230bc9758cad18be4b2c64d8c91044e08a45fc8ca9018e18744da80f5133d4bce20092eb195a317c965837f06fa0dcc0af824904a6322c61785d115721e444418c9b192208a465492f18aee453264dc37f07020ab415d8c9aa5df324c650c37f07023282975cc5f06fe0e0412a8c9319430af41588c9b99623234201c631054510061bf83810f7a32342008cb119421004658838106fe1ef46468403080217ac64d837f0e921d0c1be8373194b14c43904c9b880232c41c0837f0f7a323464d8ca1995a09542014c9b87020dfc3de8c8d0802326c645815f196217446508253030a30bc652808325ab224c846d25f014532862018cb0993732c412484038566324a200c37f07061004201807b02be326c645824b185e028c03e808525d5326e0af8ab9016230ba55cc0830145100e55c8cad0802111c24c8c970afe214c404880d10e221f42018253049230bc64580830ba24b5255cc257185e0934645808304aa324c20080a302be05ac652849700f510061c0837f0f7a32340d681b306fa1e1c4388ca119262ae4656824d04ae322c6178327232e08cc64d8401194a06340b58abb04f20d5c3038ae6957332843c888830f0e21c4201cc9307020dfc3de8c8d06fa2ae4617824b19160c9c2e89197046a326c201908d194a1c0c5c382790be9423624b818300f5100e2f587490e86100c3934ab999260e041bf87bd191a2ae4652908d1916125c03d853d0082164c1bf83830cd215bc12392ed803e042a846c3270ba2423255cc0970bd61d241bf8743035a06cc1c0850702d61c0c0c6872715720a3c5614ca18f22220c020859306fe0df412a8249195a322c2e88ca106e61be497785f699430954656879110260dc46508665088e12644298c96994301042c9824919161e1c4388253185e020c12a8cad0ba208dc3c8888325da32842f992ef8afe4a0c64b4ca199224b2c1be82790c3a09ec654822b0d7e2fe4650813313294bb6965822704524ba45fc8ca907b63282975cc9b0bce091a96bc04325ad4ba61c0837d25cf1b0c18e52e58b0e) (ReplayFast.packedGroup 6 0x1992a1dc48b26f950e69e9801b00e93a667578d9107a63a62a1bc3b7273942de7219099079a42daa1ac64920d54cbe2cf932e866b039419a543383820d644305431a15a38e471083c91c2542b6856907707a2423a856c3cd07ae42b2a17d05d1c0a04b477f470d81ea04d20c9c6cb0b9505ce0b9819302e91a8e32487550f5e1ecc44c88b1236a1c3439986a2a85b137c09f419589c2453a09fc6ab113e1e9c09dc13f032a04eaa15c19b02dd50a6270939a8d4718743515427a3de45a41345425878a02fc13454238eb648caa10d421060e0bbc4c8542193de0bb44d0541f860e2c8aa0ed41d060e0bbc532541d96f60bb4547430f861e29d27a7cf4f1be208346d84f4f8432082c7a74a7f89a6136453f5233838a48caa0dc5250e4150660ad83448403017c10051238cea448c5e8408b817a022a9fdc75b038a4feaa0bc38b18c61aa29f6c7470e824fb2a0ac64d01f6137479854138c9241929b7c64926dd43ce71b90f31c1950467118e4507963852007c00f17dd503e02e84bb078d0cd619a82a6a81b01ac8c2540b974e2ecc2848bbaa80f1e8c3f58899280d502636f8850a80f4f3409c82b50d49501614793cc994b1d1c3a08ca4a7673c2c9d98f3aa80703ec32682c4a8031d4c32486a4a7ff19d40899124a27f44fc42953fda21e079a98fc6c30645471e3c8931e903f0edc8e384b1108e207a9fdc2d3257a0e2a9f2d1a725d522763ac93e49043208444e53f9a7b21f2c8cd53f78a564e6a045c08b04d14fd67588e51056a399a9f9c13927e3066c0b653ef87a60f6483b53ed8a6e1c829f5c5630ac2185a9f4c219233d02963c587c4814319d43544001814a000405053e780aa46f27b9cf73041639129f2c6750c421aa4443c899110d4f8e9f1830105fe2a3a9f1cbb9060e29d29f0cb0d16460c3452653818c920c047f8530180aa0f1295bc2d527024c7291dc4e72475473626b930098af46b495b4b898a822e22455c5731155083e1078c5697a3070c5e842978a1e0a5a0fec1fd2399311622a8c44a7bf00bc1d753dd8afe4462056c539015946be28591aea7a308949e853b782424eda877c68f21dd4f6e1099318a663164499852a986a64aa28e1c47923854a6e375929aa503072c940519b873a466a403c1d1100d474624291d0a55b139c95653d981064f5e2e88236a60b010498253d58e5604329e9c035021519f6347867ca7a3161435f85c4a79f16842d18750a43b072490e53cd8cea0b429e5c36504764cd29e4c03900e94f1e2b685670b854f0637693c0a78b01741e153c3835e06a40c453c182a210dc29385008873006c08f8438a77f177c1f953bd8b520f129ddc74f0e96048c26393b980b206ea9dbc1f305c54ed60858188a76711a42378f32a763089c03c53af8b36079a7b1c3d9079a3d8a8f2c22b23c90c6e90091710b120c6a9d6d253054d4eae0e28138a7530e9c2d89162a1df43bc0928477098d23e647c8574a74f07040e381c513154e9642d883ca7474e8c07e80f514e54e8e51980fb158d4e8620f850b1e494e7e14782c2a73b02dc305841aa73707343b4854ca7331d043a38720a72f1d7c366439583920e52622c0d318894e5641c8424a72718c43315391806601d29c7d065271b211c44a53898b264e229c5c593007a4e2610d81daa65713b49958238a70f15940ed4d358b2634d29c2c44708014e0e10e92c8a703006c15251d58436463a8e4c22723a9088611091c8a6ff074412e880690eb21d42de537d830a01ea9bdc61d064e09745a05379816201ea9bbc2ff26eb04e48eed1dd07154dce0b580a2a6e30e742348c0f227e466a9b7c64d17c14db6103918ea6d7007c08653698fc61fd28a6c5d122994d9e06e8104a6cb2e0c9b1c27b16714d861d7928d0145472e01a91cb02151de62cd80490426079a08cc1190831003627683a1047220a43bc87750f7600342134073806a0884039535f89da4a0a9aec63126b703741535359844e48225fccab9251a214a350c6a1113221a2446c6510ba22fe44465357861e22929aac82310a54d4e2e784ed07c94d462c8848d25a54d3e23a83b2a69b15bc222534b8b2e0f029a4c0930bce0fca9a3c631054d461e01680d3074611648c3919aa68b031c4c5534385c60a8a8c3d18701fd1dce3c58772a4171b8c90588b8a68348f4384533f84ba079a43ac88510e94cf62c79170a67703748d2516d875645b299cc05507854cde3b0853524c94cd637a815b06854cce2e791bb8afe46ea998c48107654cbe02681e68b931b2c2e4532d8fe60cb2995c55b084d4ca637484fca64f15ac10152e1a5c217c2992c085013d0fa604285cf07d14c8e1e990aca63b0b5410153198b362d523b7c7c30edd4c3616a82a4a6171a3c8775113810a173c88983e88b9b0da42e6530983ce0a243ed87c4a60f0b2461c52fb8eb60e2c97bcc630d494bce2c2862f25df1afc33352cb91321fd2962c2c919dd4a0e06a8629084d32a6654886a9af717442fb4d358d86199a678c6c30cc9318e40288a098b700cc9264c4589da109a619c209186530ae69a88810bed309e6208ca1258a30ac6228c8718b6094c68582b719e2089c1148c2707b235da615cc4118c60aec6158253057231a2631c37f07020a84151856f0706007c12392c51af617ac6508c4103fe1d243a192831856319c63182530452)))) (q (q (ReplayFast.packedGroup 6 0x5d2ab3d567169d55c64f08279145155be1e690aeaadb10349cd546d97a21d4ca36556b8c8a556aab4d1c509be4c6aab3c2830eb2448c595555983825562ab2c9d513ba269c3ae951d81ea4dd40cd951ca5ff09e43ac89ad25fe1aa2ab1c9d513ba269c4ec875d2a4519164f789b713f2044c07a834f0c895586aab89ff93fe2762aabd55704f609dc5d6555796960a0c5ae49ff93fe09e450d51c5aaae47145dc827716c1471687291c4aaaf555c513555f94ca09ec529555b951e297413d89a0a637556c98d899504f2263aaaeca0329d226d2050c6a9014219cc4f4555b94ea267c13b8a5aaab30d54a0b5557a1ca2812aaac0df09353976a3b82832745395e72b80c71b9a09746dd4e579cae097472e55539bfe031c74155519d260f4c751554f944e26d451494ff13d955360b589b8aa9706342458186aa931e3c04f554792620bd44775545851e0cba8a1d00522864092aa1c0f51c9205aca6155418dbe0cac44a545181c25142a9fc6730c924afc44a92b4aa7b089ca9e5531811e54c2a9ec21d05c554ee3ad838a910f16dc3ac8886859f044c16755398b520f1aa99d5152a65545ea8b8b83069e2b32a0bc75b282d393601380291c9954de21784c4a15b42b471c4f6d9eda09747cf5535aa6a0f541ed8df6aa6b40f41eb8e02aa672eec1ad8acc97b7416c81c83d91bfd29fe53f84d509be136c5ed4a7f94fe2a0c2668a86aa631784123552f8b0a5302a96c5a9078154ae1588fb0a1532eec566835317052a367f88edd056a3e92538ca6914e222e45464e35a15243441e98e3491574edc45550a1a94e4282a94d0e912b20c1c479552792b219244af4ac386920d541ab8ac2aa4b166c7b05523822a4dd2a70d4e10639548612c8341048d547e3a787470e824f3ca6085630c2d4e061ab9380aa3b07041aa94e924f205b2a8dc87126fd54661aa83491545545e1aa8349157d53462b694d0aa2b545413c835506ae2ac2a8ac35506ae2b9aa89c34506e542d684b90dd079642d2a88c5b71c7a543e85883cd21255436318918caa1701641e241a18ce60edc0d084b0aa130a3c04c550788761402a82c5ab0409540e3268f00aa030c3426e94dea9ff03d40de87530c925372a7ecb37166222ce36e850d028e22caa7dc7df058153dea7b87e8a9f3137ca405403a8062852a57c1150ce6137418394aea9ef1f8415f54f38ea653caa7ac4dd295d53ce0de84dd01ee191ca6e52ff837a4bfaa78c0f50c9204faa4dc113293653c44d589af279a193407d87e90fc24e7aa78d49b051e26aaa4dc1bd022619d407a94af027227d43cf828f2935501e0898675280d24c647982fb126153be46782fb118953b628384a2a9d71c7433454e983820d541c554e78ad615bc30b54e58e66538e44791b4a85703d41aa81bd28560e2aa70c21b05c9537e07b81c506b2143c430942b9002200c3d187b3285522ce0b788b323695376089867529014bfe07a92fea9b71d1c215930b09fa16a48b052f7861a3ea432492f6a9b30d3c5b954d7885a1312a6ac1a7072d524e2879492a9a7139433e54d18ae2185aa67c145069e4602560c0f5051e04e456093cca99b16dc35454cb80760412a64c539031d531e29b8724a85750ac09c54c58a1e0cbe9548353028a0cbaa61cee70a8a3ba2a60c5a10b8552fe44c94bd8b6e1a9aa41c4d70386520aa54c4e1295152ee3a986470d4952e629887249e273c1c78983cd1b4952de17f9374a96b3cbc30e8f2ca96707348f15121a2424eaa95ed2bd2799527ea4f945ca96313849fb5375838a4dd2a57c0fb0c9a5202a56c835273952ae0f6831528814dd607a835526e952a62168123898a130409183c4a94f0eac1d384c0a94b0eac31d8574a5470c4495181ed021d528e41a91f0a943147427e549f8ce6211c44a86a8906302dc418549d81f6193409f50a1a20e131a355c62f0ccd1a9e355872f0d4d41b670b90a107b241b2a4dc7e727992c6e32686491635526645391b4a92f03ec54d40bb817620c608d8830a92b1b740a394938e1222cc0b75491822a48caa47c11315ed51c644c888f0c9251c2418c3b70cf620c2a46c7eb05a1522e7b18f5ca9130d64a1154878b2a164c84e5485822a04da281c1510a4e140aa41c06b28c91dce3b980a2a9034bfc352547f85ce0c4435286751321482e29f920a86571f9c195547d803e006c060432b8fe20b3c12e832aa8f704941725479823612baa3bc0f501f62b5aa3ac11516e5482e1bc920aa8e70c4c3674645828a1912a02c9ed13ee044ca0254718e0e1ccc352489d8b6e2272443c621110e1aaaa37c0f5027151b63d3889f0141517e0a2945ea8d7069c28048319062106aa34c4df09b62f7aa33c59b0b79519608a945d027b456409e484b8a5a12920cbc113076e19ec258884b109e20cc3d491f1032e04f2a31cf071e260f2c79653b5803e05349da545d89be0454a2e546182264f32a2fc11301ea1912a2ec3b728b719cc2584645837a191409c50f38a5a15320d0c1a1083541c683890f2a8b31cac09354578cea0bec35454559c6e187471c5453a53e04e28eec1c501ea0d548ee813aa8a303940dd544fa24204f2a26c7030dfe40baa25c25d265e443c40354498b3e0ef2a23c15b02a6110a866c0d32199511609e91210d49510e0418557046d510609282e2a87f139436a543d86de) (ReplayFast.packedGroup 6 0x4e6c3f8850729311fa60e187e90fe6507455a8b7d01ea1d4c32488b3239a2de45ba8ac100f619945b889eb8a3a0a5a3f9c1c30eb209ec5508b29166e03d418381450c9253f48e68b2f15822cb428786a323011fa6304837905f619d44fc89eb15ce2afc3a9828f0dbe51843f487eb0fe621a40cf832c93d70bec0e180f513d62e643a994f30c9222cc5c591cd17262b045c749eb81ea044c17d89ea93f3044c33a82fb038618243ac827b13f22a8ca7a8aa9154e2b049058aaa93f309ec17d81c313f253cc07a94ff1166132c9cd85070d4605bc0a28b3b0a362cfa4fcc11305f62d1407a89eb851e0514a6c94610e6a4cb43f4400faab6003cac38b7a801f0e144f5827b039a003a4f5c11305da2d0c5578b65051e03d495494d90fea1ce4a4649b18c1250844fc89b1133e26444c5899313461d641bc8675051e1b7c4f4d2a90fea1fcc3f5886d03464f324d8c60913f2508450e89ed135227c43ac81bd01ea192445991cd13d627a4560807b0cca26c44f384cb28292b0628d9428943b18244fc84df022627e433a9421143a269c4dc89ab28020a3caa04a1da9fe06f40898ac113f527e6a10955b144e27bc4db89f9145606f407a828f0dbe1d5419794c510a2141c50b94291439338612f8347238a4c6c7648ce11cba0d9c26f81c302260bec9f8957b01ea04e43cf87e728c20a3c9b24e5d99c24c6c8e28ec904be0d1c26f81c3298e4fc4ab34ce1a6363b248e2825f068e33841b384df2596044c17d93f1135a2b044f94ce19d9253c4ab884df0cea0bec97b94ff1359097e050917b238a4c6c764831d04be338426f917b26360beca7c807b1cba561476e95432af553e63a387410a5a562a670d17b238a4c6c764831d04be33849f984df298f1d4c33a82fb25ee53fcabd4ce18386044c33a82fb22f61d1c3a082830eb255eca7a80f525fa3384ab3852d0e4a18fca7c540583521532670c2fb09be53fa12fd17b1d92044c8e282fb06f21d1ca7892cb298e557450189b513ba20043fe83550fd64fec6709461280a097c3bd828d02820d02a63d17b238a3b2426f917b25960bec33a811329e253d43a38741280e2004ac189ad13fa03d4a7f94dd2ae218fca6353f18cea0beca0b85b527e15026ac789fca7e3044c17d942327f6018c0ee95989d934fc4a044ebb9d7609747644ad1869e0d445685599863a08baacbc35b116555b61a6835913555596a7393eb0ccd553e3248753038e0c049608c6320c9028605880a0a6eb436c2a290de8c8b132c26e914f2b21028605092ff0e82191405080970e8e4c6c9ba85312536181c393834709be0c1c0e194892af603d4ab2954f1705559607a81c304f62ce4aa7c14502da1ebca8ec7a3293701ac09d5489860e1d6ca4d50ef83861d1c3a0852d0e4e1c9431f8657239a54748779556a6eb4c6c3a086450142025c3a3957d0a624a6c3038727194a0d1c31f84df26364b2ca78956526ea280c4d689f301ea05140b694bf0f5d51fea7888cd0e8e1d0429687270e4a18fc32b91cd2a3a27fc877c5a921dd51b697e87958f2a2e9a965c1c5037a26b2460ca2f14be29544608a52814302840bac25322f5028632280a1012e4c6c26f8307038605d4965953327e61d4c324949b2af603d48e688b32aae2ecc28e94db00f6199414b8ba6a5970c1c96553f3aace09dc5b152cb80d616dca36479584ee2d5a0bad3f10226070c9f9806b17a216dc3d28795019a02d45a78aad29122d8a050c645012e05d457e917b06220d7cab684cb0142267c4c589911346264c3ac8649051e4aa4965947e814345ec1af860922f60d1c57e82e72a9e26c429585b7273613840505595837a564e07a954482eb191404b931b2afa137c0ba5591ab2227f20bad5710c924c6ca78956526ea280c4d68175037a03d41ad88b3239a28044ff84e1248a53fca045375a74e4dd2ac8ca152b1f09e44eb4645a38a191497fc36d22f519168e2955b012e191457e917b06224bfc265956c8c8b26dc51581bd01ea2bf48bd82e706220d7c4f7864513f2132c147939b0a0e0cbaac6cb5306a22ce2ab8d571140d56261b69588aaef0d445c1551d8bae180e3018574a9370a0c13b951d15594fc6abb828329354dd613c955d136a200c07a937506aa1ecc9f8558b8c0e1c9aac4c60722f91ec63d880ccab0f09ec59a5585850609dc556835501ea3b72ac1d4e92ac709e44d349e3aac2135c339811513c6558aac0c0e9088555fe6fa83cd1ffd55f6abe8a05060e2652abec2ff06022682abbd57716d155ee566957984f62a92ab3cbbb04f62d4a9f9c4df2af2559c13d93f2aaf3137c14182770eb6448c5995449809a5122a04c9e5281227b2abbc27b165555d6324864d143155ce1b6917caad70d5c1aa89b8a8bf14ac25152ff870a0b9c1a3835f06da0e34a2f49e3a5fe278aa78c75b0eb2280aa4dc2771665502613c89d0918319d4a0081450dbe0a3c460889495631d4ca9f4aa995422a8c55894091551517eaad800f04f62abc59a945f168551b6141827b0eb22a94a788b52a7e72eeca368b6893c726d4aac8a029363553c3ac949b1352279c4f889e3037a143c35194ce814355ac050899f1336268c4c987592a7d0286aa787590142227c3d987a727e626e44d889ab2a7f1504a9f53f3837a03d49f9417584f226b44fe93a3140e06f4287835b0d46)) (q (ReplayFast.packedGroup 6 0x18ac3a855498b2619a28acc101020647b2675cceb037512be07b84d10272456425755478d0219fc2ba46038bfa180aaa1c67309ae1aa2aa0c68309c61b32a9fd32522560fa2a2dc11509ae516a571c1c315c554ce3af8720aa6317d492f8000aa47194c9cb551f8d06131a578c2e910a1145e236913124ee145a4ddc9bb15e2272c13b8b0ca8db51b4ac8551d878254b4a8ac5ad0ea12c6e9e785c296332c6c58c54fd844e463aa7cd0912ade38ea576d57f201526ee576828304f226ea576caed04f62702a79d1ef2a5a09ba867c45108d2433aa72c02323da014c13753b3a48a479c9d94b199632193c59354e1961e27341418b22a9b70ea41d28412a183430486e84ed219d535e2b58666a98f16142e1856b25c553162b585c2a97f16942e15245a48a426aa55c56b2a1520c63058830a9372c642db8b16a9330dc4a44c6070e514d061ab875726823ea2a43c5370e5151fe058818ea8eb086c19154618b4a171aa27c223032542be86c83d3215d51062d09310a7d70e9c9f5542995322c441a98afea82b0d34573420f8052083a965c1c32595502e34394d6a8131a14a55540385f651829f9c58f290d48be308922e88731a1c21c53f18d1e5102100c5b104012e561b48b948233150c08c53eb8b5215d29ddc4f902b9185e2d08616a6cb228c8f5846508963ca2996c5a926014bf60d78500a53b0ebc288927790b62032924c09109f60572922d0cf08b23cea919c75d246545e62e99179100d48e62d085890b8d48362d4861697b754d45ed520b9b120f2c6c751dd87b20f3485c51818b7616e45ef4cb1811232c2877d5490fa538ce23484511c653c9676f8eef08ae3b9272ece5d08de11648104e5d9ffe116c7fa4ce199c236746d184571b593386670846f08b238ca670ce1508b6382a631c5a10b06171a5d9c3c1277a2de45c984f927752e4e9de8b790036110a5c7c63b2b012dee17d94dc887f038c21f4b798e9616a4091952c96eb3c9422b8f089263551c186893095bf0f3474b4ac1825a3b7255bc16702712aae55b809915bd287611d814f06ca0d0a4ffc0df0c7927e62c593928a530dc429449eb803605724f4c8d52a2a0d6cabd49b1a79a066c19648d5a7e60a0cab347f38fe626d2460c64911823ea2469c4df20e1230663186a68fd3318ca00479589be2f42338c4df293517b608994d88a070d6c5034419917e4c2a05ac04d03d1028694e8800801f003c32285ed0e82003c90e931b238a028433887e9016a132c26e914f0f2902d69f9866f0c921d4c18387470e82182446088d317062d3c5d386df016a03ec035813b0f3e1e84417888f236a2e84a05841907be140a469c30727e61d4c32488c104ee3ea45ab880101f65472460c1c3032a558403588b3822a513c83247e98e8248748e2828304f6559c59c87e925fa03ec26e8741243a0a0cab386490eb20c1c03585b7027d1fa63ac87410c120654ab085b72a7d19c60e5836524ed19be1ab95768bdb003c2f6864586e21d1c3a0853d2b1517b63a0800f243a55f48e294f12636057c05095710c8a22cc1a383650bda280c7d492f7100219cc3f189ff032a500a2f6d1c52ae21924a7886090fd21b7c46087070c3a17b42f786a7112a2284a7393eb2a3e20143318d791d623ea495f800111aa234c33786712471230632494bf115922ce3a0800f243a471498d80a10c8a55c432494f1250222cc5018a211f520d5c97b86dd0ffe19cc44789ff0e1206542848a14916702840078741243a4714abe931b0c8a072cab886490c1222cc299818d2a62492444348b38142003c0e59276801f003c459831115f922ce45989f91182003c459931b155655ec07a89eb238a0c1c4d88731143a4a6c5c189e916e60454ab04a1da536545a4d8d31b01ea471418388cd21de28741a383672ac226c45c14aab93d64c6c8e288c1001e22cc183875b04ee2ab407a8aa92aae28745ab84dd23ba031ca444a1da636471418388cd21de0d9c4f449eba38a230400788b305061d6413d957b13f24c6c07a91c5060e2334877834706ce27a459c956113631504a3a48b3a63623040e191c5001e0c1c50e93f32a661d4c3248aab2af603d445991cd1766555c4d8807b0cca27ac5d34aab8ea60c1c0e18277155a03d455495011166555c5ab89b116bd287698d91c5060e070c141875904f6559cabd864906b603d48e688b32aae2d344d8807b0cca27ac97e49e38a1e483240fc06b0b6e19cc08a881e91834c6c8e2800f29e24b2c460957d13c6557450189b510020d543f19403238a4c6ca78957d14062aa44ff8a1d13d12aa626b9522943b03d41b3947e93c723044f189f98c0e559465249e3801e4c6c460957d253647144f485b713c527a6092874b09c244b445f94e12275230698d92cb238a53c400795712afa19244608a03136a54cca8080f5142a22cc8e68a2113fe26c627092449183192496594f10e961fcc07a835b116647344ff8125118228044d886a302de066c4f48139290253943d049e9899613745bb89fc9363141c28794db13f923063f9835b259603d445982792a02276ca04851b29b51fceab189ac8fd343b44f9425faada26b41a989f2801f182412f834719c20d7c1b689b1001e1fa4aaf83790cea0bbc3f98a3914da2a4414786df0ea627a23f9c2ef04f628bc52a88c114be0a3c36f84cb2552) (q (ReplayFast.packedGroup 6 0xa3c7dc81ab0c3a09bc1118fb6950f0a3c7d2432997860ca253dc7610131214604c876101321b945478609070626841418a7706da555c391409981322684549956714de1b7c54786190eaa0a0c1408a77149e45ec57e836b25460b9c51d8a6710a20a3c0df8a8725521fdc3d98a7b299e52c4541409993422a4c547875505060a0453b8a4f22f62bf41af836b25460d1c1738a6f1476299c14792a90fea1fc43f588a701324aec5438a7b8a0e143c9cd84e115051826aa18a7728b20dac4d08a3b037e29ec05b954314ee0734a2c8543151e1d04304874b050245741af836d149e0b9c5378a9325460ddc36f81450eaa299c147885125522a1c3fb87b3106a06949ce8111076a131c2708a830a1e533aa2cca8f22f6516453b55678db629dcaa1ca8f28b30a0c4d0530f824a1a3c89d82e503da0c8a219c155086613fa395c72b02154a361bc81130f6d173637587610b9a0da42078726a3a30c8c1714a6b94d62a02542c733065929ae4cc8a6b150607348f18281149129ae8bd8a6b0d260db454286650c922924349899900f201b42dd85cb1c8929ae57e831114c645ec1a3836d06be2a144d88a6aa2fb1bac8be512186da55ba870cf8f0cf93c961af917a9cbb15842b586689a630d444d84d298626349634286d49a3f39747924d138b7e17042ba4d0fa8b206ea67ad28d0001338e2bf857b0b024382187c30b061d0c26547830917712f765ee84cf09ba2a225eecbdd09ae2a12668c5690ac6170a65dd12d220130f634282e098171d6c08a91212a851dbe27386d283c31dbc0f341df83fe0dfc1c0838303be32ecae88d0f187a309c6688d1303c2302c105825319ea0c9c5948aeb059208a46714d139a1e309c66881df2ba2559c692837f07020e0c68f861d16820a3c59941e183c2343c6138cd1187a077cae88cbb06fe0e0c129822b19ea0c9c57541e183fe08340f04d0f83fe344c0ef8cbb2ace3494ae893d90f9a1f0c0ff932f1a1e077c65d95671a4a57449ec887110f217449788d1f27ce077c65d95671a4a57449ec87d30f1e4c3c04b8c0b1a6231b6063809e83bf092c61e81df018e302c1248cf52bba3344aef8c6c83bf077c1248cf483bf34a40ef81ff07020e0caee8cd118da4744574831b2ba947461258c3d2bba3344636930f23a2027caef8d30a3a334a40ef87870f121f043ec95db2ba60a12636c2b118d934a60ff8d138416083460581e1a3ca347a0efc1ff07020df40f0827104ea077c5b441e1849630f498781e104f609dc0638c0b049233d4aee8cd11a2622043c78d172bbe31b268bc02d02ca028a689d5671a4a092c1c1837f221a344c2e7824919ea577466881ad03660df441f92f10bea34a468f86f92bae08ac0c3942883c30e0c1bf910d1a26559c692824b187a173c1248cf52bba33440f08d311a2e4c946948791110620fa0f0d1d1049233d40f095dfabae0acc69455d7a402089c1558ce283c333d41c1837f221a344cab38d25049630f498785cf074207fc0e781ad03660e041be8c6d030e00b40688165264a1e1c3c8876b110607842f9827915654746ab38d250afa15dc6948d1f194233448f28d1787060dfc8868d132ace34941258c3d261e0e840ff81cf181634c402493250f0e20543b5921901aa03442758d1723a231b2ab3d5d7049a095c65d95d12ace3344aeecca1188234a415e8c6caacf30f41a381ff06fe06b40d9838107060c9cab38b290f9a0b243e18ce32bb60c6c636818702ca2a8aaedc1ff044e08a460587791a3d576600f80130209575e12a8cf4abab0b2467155d3870e338aae8c1ff04ba32ea902c6bf240902ee30880baab9f0744041876aab9b0bb476454718eae0c04430880128e21ffaae5c65b272d109e3128426a7fb4ff411b55c98aae21c411b55c7949a03d454e49b185de0a3c36f864929f61f9c3f889b0ab8b01ac09b50f389ce43caae1c1a922b9570634184c0ab7f197432a8574ab7b0e0c30a8750ab7716941e055b182b256c2950d2a10e1156e6384923d2a7556de316862f2205056e0ad86f5068156d643c9148a533143c94c89e2ab67161433055b182aa008a21bc4370d0e048a891c2fb224548b62958bbe8de3056c91645258a4a13f2376c6ed0de215d2ad7d55b087956b62a1853f09c22efa9b5c01326d556ae2d186870ae956a601c924cab4f010c241910aab4b11a46ac51c3ab1e059c414885d0a2500fe01f910a992731248e18c4317e615ac64955a38a8614fc04485d307d9324e6498c4cab435644abd959cab3f1a0c366558f8a8614fcac751c3989230b462191c31899567629f9598ab3714fc2a0862508414e9629f85410c4a114cacd93a50841566e29f86fd08a614428c9c53f0a82115c312919310a5566637e8510a327464c21055918a8614fc2e783e4ab1f02141f3558b845601daac3d1172b0156160b39581274a144aac1c1670a25560629f854101a6108aabfc3e72af7205442b55778352130aa4cc53d293155be3b18392aadb006c0f982a0aacf0c9c12e8232a433173c1f55209a412158490c517983a245e2a2bc3810d0a1d42891c4df22454d5e0e1806926ad3e4e26f94569f1f017cab34dc99f1e3e4c1e98dc8aacf16c41e255658d16131aaafd253054555766ed8dd90792375a4bad55d12ea19344c4555d8c9e19244b9555b8c6e18cc3a855578c5a) (ReplayFast.packedGroup 6 0x255c46b80b11216103404b9603129e096c1d483ab0df21d542ce89410de2488c4aa81ab028e143436e835b2542549c327923b12a11676485895711ae00841cd83a5002e0eac2ce895117d317bc321c105093917be26584e709c22564479881f12a516761a981450dbe0ddc3aa860b016e150c287817117d24a843d585ef0fe220bc4338643248248449ce859d22f1278e4f188f2abff1b64aff56058d061394a535603838623cab00c4ed1c5d14961d483ab0dd21492293c5272be557fe27e8954abfb007400b8074abf70e941d590a52106116c78450a5874e0eacafd83cb214a116478a55fba192116479950c3a186422c22b90d4abf302c420955f784564802afac8eb003a0e9400b88c700ea01ac6d18e2d1c1e11646d34e2d88aa11446ce4da3874a0eac6d18e2d08d6382aaf9c151033957c61d283a72126383caf7c3d320e557b682383cd1c0157ae3058960abd3579447b55e7816e2582af2c3a70756044c08a95e3926a4c2c4b655e18042005c058810b031d577e77a8efb09da3bda9c6d347117e0394084521586261a1417081a922bd33ae2708cea887b18dc21e50df8c8e1374a6e48878ce60c3490a938d0d4921862db81c5061a1a9c44388a10e0620144304fd99e6a3f6415a90de978749045e19432abbb1ba4ae5844290434ef413743dd90420f7203bc05500ed576e17f82ed15ed175e2eb85d90ea128fe51f827b1319358e6b18396abaf550c140827f132957563178668aba718142ff8574aacf28a413e8bba93fb09fc4fe4a39a8ee03f451c5415aace2932854c68525610d2e854834b157e0d645cc434b8696505297cc56325f157464da8277155957360d5874104d93e967d2880caacf267c13e8a74aa8726345228283149954de08f8cfca9c318bc22154cd8d0654daa58c74b0e821b52a3dc36b236534a63b38d28a8b30bb459a53e5a9c24f94140827f14094f96513827d17714ebe880826ea6e728549b98b16a50b4a149d78ef108c63c029d7c46508ce41029b9c27d174d4dae1408283160d4b261ad8b8695e72bcc13d89cca5771d1c135528f9e1e117c784526784ba17449d78007046d465611392c8a323466c017928e9f73573498d4fa590fa17d26afd3e5055133f634184c490c7125c9be456f8ade33f2138c86304e2357a6b1c1ab04dd09c613982711405357e4ee827d169d356e7a5825d1efd355e053936a85eb270417a89bc94e729ac5394d4b917e44ea09ec4d7022a04f4a2d4d3d8d1e51ea67ec23f115133ae29687610a9932ee65d91ee85131f343ec828883cb083430e859b0aee0aa412e87cd0f861dc43ec81e50b7a0bd41434cd784b64f62661c56b0aca170a3dcc0d70f7131de12e81e0989719cc26994cc98330bec26f889c82e305141a981708833106489d4a7b8ac615bc3344a6f85e6499a38dc71b139e0a0c588471b84fe0a045034327a32a198a002c32719fa094c625871b1abe092466181ff04ba4f6443888790fa61e3c537800515724bc40138d5b23ca306238dc32704aa33f2002c32719fa0dfc1be815f06e600143038d5e800b1d2438d837d06fe0c9c67e815f06e61d0c2f587211aae00140ef82531896059c63b849900f529be1bf83830ba2173c661910d1a791c6e002840503bd0dbe2498400864f0dbc1938c770562328466b460995862b4455d436f864e0dbc63b432786fe0e043de8cd7064e0acc6b14327800a4b5c0ef41e3810a4dca002c1e318ee00146af825519fa0c9c66b8ca106df0af46b14327800a357c12a81e318ee0ac467e41e383c6025c0028d5f049a330c0ff837f035a06cc1c1837d04aa310467e8cd7064e097459c82b32a320d5c6b1818d0e362d120f1c0051abe095c62541b988d24f7a002c37f070200146b181b90806335a0dcc0051ac607fc0db81b9035a06cc0f18cc306de18243e687c30b2600f41298cfd0556076c6758229044e356c60c8a6784ba1de2304c36f03c6330c30485d103fe0c9c12e823486df312c01781e3198615fc2f58a6702be09640ff837f06fa0dcc37c8d7b06de21e2533c1ff157221463c3836f90e20aa612e93d883c7078c017824b1895078e0f18cfd000a358c0db81b9035a06cc154920106de0aac675436f844e08a460c83d91ab50aa60f18cfd07060dfc8868d3d18ee0344125839d03fe073c625808502ca028c3c3876b008e01248a28c1883c70e0c1bf910d049e00146b185eb075a104c38f853306fe0df41b94005800a11bc63b84691aae115c6a580df088e0aa466b82b303c500162bf839d06fe0e0c0028cc3221a34f42e7824b1896466c404836f18ee0af41248cfc86df07fc0e780411882335c31387bf0b36356c2c481b7037206b40d982af03b608a4675400586de21440028d4a86df31dc15a836f19ad21461548cd710a2312c159860890a3037c1548cd726e246446ab832708fe078e9828cfc800b0dbc66b86270afe07fc06a81e3075e466c625825d000a21c443c885083c717442bf839d03fe073c404880d10e21efc43e88511896020c9ec81e3005e1daa428c5d1107e18261298cfc86df17442bf83ad073a07fc0e78c410552309c63b8d4b005e020c8cd80d30c4a20243b588710f7e078c9ec409986de181c04c436f951e0264304885114f62684141828114ee293c1b786db254644841b68a3b14de299c1518397069e))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac26c8e8c9f2f02dc46d4f9392e614bc48b44d989b6132c47984d912053e46295896d0ae6159c2b8856d09b623e27b0c35915b249e47d44f5b8c1a259a0b7c1c1028e05ba756c6dd0eae1c22749c4d712e53a3626f89729c831a1416f4e1b8a0a2492706c14f0679373682283cb20b51ec62a0853f085105ce0b981bf0f61278e3c389b1902a08e248ed5fd10a123361d283ab0a72126a428c3a510a20e9c9e3907090a30e941d39071115e0e944668e0d075241ec114821f1fee3d6c48e903904a609541248e8d211e3e4401380c710a24c92466c8cd079a0e9c1d29071278e159c2b685c70452401448e9045043e3d8412a90ad074e00ac12982491d263e5c0638d5e923b0d1c1c385ef12371d9c1c948cd93c60e9c1d290711c36246c0178d8b115e081c114821f1bda36ec05a87c50f9e4f1c46682532aba0aac6ff491b874e0e9483885670ada246c10385c692370e9c70d83a520e20eac6e6821f13624c2c48e83b7123537364f183a71c3636ec05a87c50f9e1f1c02681cf075238941d58e2b074a41c42b3839b0ada171c9e382291bda2334aae80d505561ddc6ff808904923732466c3a91c4a15cc01082a5054e1a1419282e3232e06a46e6915f047623324f1c573058e008415283a7074a41c42b3801703b626c411483a713c60f347e3900505923d824f1c3a5074e55746f682c91b7526c600e856d043e080a4afc4a10e3e12724abc4970825251e3058968925f1d1439e86d0924313b464840b58b3e02d2483c3a5075647ac84888d79e62116486348c98e8a1c8a385c93f261625f2322c4cb26c917be4ab88d70a0a24822cec909123234c448345058b3a17bc322870b0a6614123d5d21d0ece0c7a282c8af0a0a245457e82e7062e245c47586750eb2070c08994f50a56243a385c6450b3a159c385801711911c2e33c89068c8b16742f785050a0e0e9c1d581bf0c8a1b6c4af870b128e26c4499892f0a8602dc1a880f506ee051436f816f0f561ecc3bd88b1022204548da893722f224f24a3c567002e232449f470b92be1b6c282815f128e25ac385894c928f06fc28389e31286150c05b835b15aa051c28e894695ab044c1bc921f15b1278e0df85072b25257e282895f016e23d24afc50512be23bc4d8d2a3115d257e4ba86db12be051447849758a8623d24afc6db06f206fc48288f106a6257c0d287f7051e4aa24afc5730ace15c42b683a70756044408d88f909921a0c4d8890292b31d2c135495391f61bc447846458a6217ba282d17b068e23843b4921d0db60db446388d111ca051428287550a56236c5f481bd118914161d483ab0db21b7c37188e511be1d8c1b694d50a0917be2ce85ef0c89232695181da8c8b2364470860b0a86007400b83a712a6238c9e387590b6e227446d939b09c2132c46e88c500ea19141db949f1c3e4a8c10a88c8913b23842db88d90c16150c1d383ab09b225541db88dd26161916467867506f216dc3ac801d074a005c1d383a9075653bc4628075113a3e4c0899511112a1f9c43393cd0db21bec14684fd11ca191446f86e311a125561d283a7075642c483a8451214d254e47088d90ace15b41d381cd273613948f188dd239e231446485c7076e01bc2dc8e1e8bdf167433c85ee92a315cc2b383a50756198c24d494f930e25344b589831312241449f860b0eb20ddc0a48543016e1b8c0e193fe8bdf17bc2ce494180420e9400b83ab0c8517be0ba85ee9217241c98589108bdf17bc457c567002e076a42ac73d072d1ed61d483ab265117be2f792a30db61ed449d8949130e34c4a5989848f6b181ca6d45efa5460e941d485ef0db6104c303896b129a24fc385c5431232241408980f505da5362322c76306c653548e045ef8eaa4a8c1d286f90ae6008400e8567002e0eac57e94b32736041403a82e70cc6132c25189750bde1914382d5f5121d191637c8975037e143c5358973126a03d4a6e45ef9d5a031c720459d874a0ea41d5894f0b3a1d1c4ab87b509fa2554322890b0bde104c2f5860712be1d5436e850d06b622bc38545ef87560ea42ce87470f6a13f44aa86451216235c4ab870512be143436e8755012e051c0df894f074a0d6c5f492a112a218fc2f7849a8e0b025c48581bf12ae253c05b8021074a0eac94d894112b217bca65849c8c8b0e943da859d0752255c46b80b1082617ac322895f0e82253c93287050bde25423dac59d11ae1d2c28e89550a62257c299890b028e14ac4a8960306b61ed48d789530a8a529a3dac8550f6a278a479c683294d16764a788d700420e9400b83ab12ae16742f586070816257c38289510bde126c24e81050ae6159c95686628e0b255c3aa894f11ae00741d2801707562b54485852700ea23cc4aa806b0dba14248c288af0c7e1c1256ac9570eaa253c1d483ab06b6143c457870b15aa57fa457c60b11ae00741d28017116222bc41a8889273a18841e583d300ea383a2cec8d72c06255c1d283a90b3a104c28e85330a6214ac4aa890b12be25440a386dd06b61d545f4c0fd0c9e524a2cec8d72c06255c4a780b700420e9400b83ab012e1034058859d12be4a6c4a08be912b3242c4a7895712a247c44ac93c70b6e15cc0108567074a005c1d5810d0cce4eca8f8c14506ee150c1d383ab069e03f40b687ab105e1dec8f8811112a645e627284c28b3b) (ReplayFast.packedGroup 6 0x25b21a9c0c506a623dc1a9861b02821d4c36f814506ee03140de95e50c4224944b085431951188606295e5037a0504282896112c6150c4018f9703490d4e1a981410c8e1d4c36f870911621ecc4568899028a133456c892b11de1a921cdc52506ee050406288870a7e1b8c0a488cd0736188430d88db12e206fc05b87590c1657a48924621910e0e6c298850b278e057c06285730ace199c3da439b8736148606284cd003a005c274852087370ddc44386e3119a4f1c29881490a7e1be40a0801d002e0e9c1d5930b00ea0e6c444864b0c42231a444c141018a236c4b889350f2b1d642db91228c9702dc0e1806b0c8224ec08982fb253e1e52320c3a5074e0eac2db95111c2211447174621874a0ea430395f887374f1c29f8141018a13341cd88f711fa23bc46188c50eb2182c39d80b70b6e20cc44489550d42484431083b90c9619041f09138919b23340a080c5121a236499b84e911ea259c25387590b6e448c49948cd910e0504062801d074a0e9c4b0850b0a62259c9e385b72a22424c50790a48c37050406283a70756186a443c14112fe1d64062896f074e0eac29888df278e25942db8955076e25dc9858939224623ea428c41f28f1186e33986752bc518463058611125113661d383ab0ce619d426c4141818a25cc2b98567278e050433089890c36260429389170a1e14743dac021074a005c1d390b5020e57ea30dc141131215cc2b380c50cc24f1c4b9801d074a0e9c1d585091206186c85a95fb141e5034471461b899a007400b85450a4105064b485310a4a4f1c4c28947003a005c1d383ab028201d449e930b20d90506481801d074a005c1d388e300ea01ac0a085239c1e38741e58e3c8283238c0e180b702260de429289810a7e03144b984cd0a16245c2e6894b029204643bd84ed0f3e48dc6d140c5818a25a406288e31206148c0a08981003a005c1d383a90ec214b430d897b00ea01ac1db8e191c2d1a9e26686a50d4e19d474640c58ae215b406285230ace15cc3b0852d0c3623e44bc85b72bfa148c3b0852d0c364f1c0a083a911ba41ec0358e268c370e9c1d584e12aee1532290c07510a1050629087b4818b03142918141094e1ed400e801700ea4f1c83688f4828314dc29140c5899a247446685ef038a1d6c1ba8115060e19cc2a08523099a0e941d593c70ec21494296854b018a18fc25180ed26ee4eac605834706921e7c39286d90dd6219c30d8948818b17bc3ad8307155207141ba81150ce6150426683a5074e0ea44439065239a511444f8895114203b4031884d100a516c1c583470692031448a891307a654441e684ed20f903160c58141029e1dec06288d0919b4bfc2914733837a070c4634523899a15cc2b386630e66262448e88cd0a562414270897d070a141401083a5002e0eac25181050392261c3ac852313060c1c48588951895242e49689870c1a1d6429f88ed06f6219c371866b129923b61d383ab0ce63a4a466c7330bde239414189868e6723b41bd84cd123a15cc2b385710ada24ac399890311de1d4ca00889509c223e42a088cd10ce4afc48548cd8c1a23f2399c5730ace198c01083a5002e0eac8bc87330cf217ba399c937125615cc2b386631f5220043d18733119924de49585730ace198c49b85ef0eae3e4a49bc5730ace198c00b802102be041449588af074a0eac2518507099a03d40de891d15fa0c4485687530c9253fc8e684e1126d42b649e917b2a8a0d7c4a5492b85ce2bf4a94492785ce2bf2485c6dd12a523b648590e90a0a23b4183892a921715cc2b386631216240c49585050eae42b2485c4cd0ae6159c3318753124e242c339954f25ee2312485c4cd123a15cc2b385710ada1ccc27088f88e670d5c3248753099a0e941d492f71f260714399890b28e256e42f585072bf1249e28288ed0c921d4c266891d09c2249c832889f109a51744915179820a517a856cfa910021e8c4668f93899a00841d280170756057ca15810529d9233622384cd074a0eac48b8f93119a128c27080ed12f604549d548ef8ae6159c2b8856d074e0eac339867511f24c2c47745238a4657ca853c793019941b61d283a7075641b483d83b7215a38648bc806b11c2429c4715179874a0e9c1d5890311fa429e2db951109da429a70cc3a7075638742768e18a15b133446f897f11f6207c4c0507b8ae6159c2b883a50ada0e9c1d588f912f623744bc897700d616dcb009510a0db15cc2b385710ada0ea483683b711f225ec46e897900d616dc713506d874a0e9c1d4906c92c70c34a19495387520eac4a94933874e0eac499930b12c53e461e983d920dd1c2e1d383ab022a044c3854e938cea1c2a746c5b71275242e1d383ab0ce619d44854ca98c2232a24a8c4cd123913664bb930b1271133626583a70756133426181a909b2529c39f854c92231d942a647f5a91a1fd2321c44f2105133626c84cb0ae6159c2b8856d099a23e43219337255625444bd84dd12d9190e26c84cb00420e9400b83ab0c86133448885710ada159c2b988f909b200841d28017075625b408380f721c63c244a0c4491e09133626c84cb1d1a25042664e8d89b2132c746933712a23a4c47b84cf12053a4e2688e929d1b136426592aa91e70a0c13d850511d9136626c852b099b135426688f689b33e44479852b09b223da479c4cb11e6)) (q (ReplayFast.packedGroup 6 0x56c247dc01729c923e600b915891ef005c93448f5802e551a479c01724610a6600b829891e3005c95c48ef802e4a5a476c01718ad23ae00b890091cb005c8d648e3802e49aa470c01723e922a600b88a891bf005c8bb48dd802e458a3e4c0170f91236e00b910491b3005c8834023802e008a2bac0170ae9235e2db92b48fd714e433542d190021ff43f587f105a1234631b84f70889233e37e85f4919b0d94082485589ba21521d2c45f0749231e3ac8c4a886f15ac21b48c58b0a510240fc75b103d1c2e343870a9187138ca6641b98b0206e2457c76121e522b610e9208915719fca9148a3802e47b244ec5a91765068626981a091131434a4a488789aa527a433c2ef280d2156183949c90a31354a32419789aa065a40fc30d15511ed618095588f4b1a24455473385de53fa385c56b29511c16186942286f30de45c446fb86922b42378c2f327f51a9e2868ad88d4b00bc55c4645862e246a308c14517d117be3a0926e8b3b21c443c88928ae734f4274457189be207a0b7c50d02dd15b616f82dd0e7e570a168ca8505a1159e19e81a710aa0cfa293c52b09ce127a255c3b70955149625a91ee89fb138ca8f44cd8d5e1aec3a8441f88d6116480d43ab8e961d0436643a98d0216ca1d3d1eb1146191446b43a588c61134841437b88be1174224908884e309c44dd419d86ae0d5456d4161a6e64dac4fe89c4818b575ca0a4021804237dc1e9903c80430f341e58e02803b005c32a865d18ad005e00e801700ea133448e80c509ce1514b0281610a4e005c010810b0d4e0674266837b074a5794af088db068e0dac03592330bdd0e961d280fb074e0ea403588dd083e237a1d4ce2d1b4d0e9e1d283a707560ea46d1437b818a15cc2b38571074a15b41d383ab11ee23e447d841f0b3a368c36586c31f224eca0b0c017018a139c010810b0a8a58142b985670ae215b41d584fd02c223dc47c80fd274223ec2928669052e24120b0c0c52c0a0674266873301ea18441bd896d2bca236c2a0813900d6579c3d28da702c2514a308c0f5018a581435285250de225dc30888dc8de30e9c1d593a111be01ac4b283b71b3d1a962b98567074a0eac3348ce1052e1a9236cc31722411a9e47e801d002e01d4470806b12a2031401083a509ce151408589711b4638b407d8da68d4b01ac47246a1a9163d8c1e98f588c973fcc7fd83d31bc919066f383cb1be118861e683d9200d173611285c68b3b06741d283a70756400c7fa83cd1bd5148633d88508a0b1514209419d833a141447988fc8a0b067446244d98a3a1bda0cec8af033a0b9c290850505e6141426c80c50ae600840f6859c8a431734290461b87b23e622e6c19d018a15cc01082a7242a0bfc2f7459d854e3902290c521124e17ba290c2f3119e09dc48f44d992760a0c467439ba21e465a0cec2ff05ce03142f78767033a0e4a1b4c68505c506761af85ee82830d841ca40c5873606740628021003a159c00b814111ee23c44a983690a62041c47593c70a1601d485295f082830e6c2988521003a005c03a84d9074e0eac985839b0a4a050406280210ace4f1c444859d06d2041c27e80f70b9a25fc47086118a1601ac6d345cd874a0e9c2db951108a23c2a2cec19d028225242ce88d089b30e6c0ce8141018a007400b8531278e01d426c85cd128a252446888f10b3b01ac32044d98a42007400b839b00ea4f1c29883a707564c2c0ce8141018a00841d2810709fa136447b895311fa142ca8844fd8042005c083870489b322241d283a70756368c07b83a99e220f3478243698dd61d841b48535172a2e44392439b873605041d383ab0a424c2c4828987127e1e54472439b87360674308850f0752167426c84fd033a05041d383ab12fe1484305930b12a6306449c459d828213342b98567018a19841cd86470a12186c2ce90d48c37050426685730ace0314330839b0c8e142426c840b26e91366308839b0a121bec28781410c8e1d4c27e85430ae6159c0628661033a13349e383a909b225fc30585b71aea1a821d4c3a907561bc429389088c230e6c0a0864712a215141cd85730ace03143308021074a005c1d5810b23b516761d5839b0282191c2b98567018a198401083a5002e042c2a291da89fb0e6c2b98567018a19840ce8141099a0ea41d58967278e25ac4a185b70c8e1bc486c89650a8a43021cdc0c512e2236c141827b1c350dee1ba837b1c350d4e4049130833b03141d383ab0a424c2c0ce888911ed06761cd819d0a660e9c1d58521261615cc2b883250a4e1bdc0a083530ea61b7c1bb86470b3a14142f7837d0ed24f1c44e84fd29a21d443368927099a1a9c44f88950f4e219c0d18ae312e9167636f8385069a24c42ce81c7038a23122cec6470ea613341c595b91002142444c84d9297506760a080c5033a243c2b985670736198419284cd0042005c1d383ab021a241c2ce930b09d113f63088f5b12450d4e1d383ab06a64c2c29043538736067448c8527064a253c472419d82820e6c0ce84fd06a61d644c344fd87520eac36c86e32942260a1a9c39b033a25ac1cd819d130e0e6c0ce88e50a8605041cd819d11da0ddc3058145037e02dc892870b120906761bb8141018a0e9c1d483ab0dbe1d4c1a985070a1a143c4b7861b11b625c40ce84fd035e1d144b095e72bd613242a1886b2946) (q (ReplayFast.packedGroup 6 0x10ee21d8108a653123433252f78ac215ac33048fd812223f41f952d580c223f295cd1bd07820044271910a9ea7012c0248f528977248c25d81baa56b40fc70283d920cd43868708d3ca54729141808a4e964f29441838b2691a3234425048f780c223da892d0c105c1322e0898c8b05a535fe6bf912485af06d416b826ea54301ac4d2529f80d6273294bc475080149e686082e4a46f48dc1839458a46f48dc52e4a6d8bd215d2354c7590d5128be07d80fd145d29965328a91151e34c453651798b0a1c4c58d46ef868a1bbc8bc526fa20a3cda935c74b0e821b42934c6ef0de6241292bc5a52ac9490e2f48900a4671d1491950099ffa37cc1e69008a48323d4366523785de294a919c5e921811bd637a941896df555c5b7523181ea565a915d13b23dd28e6a3b8a391501352e6a5912ca43f555c8c649778ece25da908c923078d483e0c89086a41743043a852098e8a0cdc1704057870609ac13680571d1547e602b820291f7006447d4d87927a572a56fcd8724160f6456f51f589ca248c1e151f180d6272a8f6ce39211e0f6486b51eb922a09ba8f1c75f28ad473e25a952ca383102c9cd4e8f84c20b92745c5ab0405361e7458e8f07a6361a48ec191123946c6235897aa35f25ec23791daa35b1764377857491f7004447d5073a4ae1a2c2ba506f803645126c5c3d907a641bc83c845320e527d6aa88d8a93cf286450b89e71a6227d28d5d225068a45e63798574a2ef0e0c2d491689aff46ac6bf812f1b15458e23b8d34a2b3072c0c440e381c646fa8a8c537082544968d58d82a247448c235846d1ffd448e7fc846f205d445e2348ee8a20f11bc236908aa20b11942338461212d43ce2d483c4a1d343a47858da9079a3c5a874d0e907b20f2c6cf50e99b3a0f4c78150c18d1a1a242ba50b78c2a184c48183aa8bc7178c3a850b58d621af43a84d8987b60f3c6c44bcb81d6228a348c751068a494c3484127979605fc0bc81268d9351dc51c8a6a8d6f1adc3648750a15b542c1374e8985763a22801cf8f00413e6680181331f31429e6f18fe1079a3f8a852cd831cda0f3473750839bc63f841eb8fe88d37420c34d90690d3a416a34dc69b0d3e417a84fd09f207a0f3c81a509f87920f548244c07980e077a6e5c8d92789372685b93ef1c260f2c710461b9b92427c30d8dcaa13f0f2c1e68dce9ec723d4367402180423d8c81a50839fe23fb434c8fe8a0fb16cc46e507b8ac2080a836c46920d1419617689e4a007366c0978dfe9f3304ac77c4ac19bc62b047f44f978ebe1c8a47dc01b11f53e4e0d881ab03153e463a2873d0d9d049e09381ba9ec741241ec8df8853f0a7c2ba4f5ba22e4d7a7acd5570ae912ee25d83c29e2312443324e7f9cfe36141ec8e849e130e4c3b385c29e0b03740114e938b221204aea4e8d9d1a03ec07e898a9d1b266407a89ae9c5b46c49754e258ebe386e46e87209c331bb45684e17836606b40c44da3848617a2070c0e1024d35d68e284d32ac1344e47990fc99530da417185a30b8521960e7886498ef406c0b38e7298db00b404285cf25a9315e2f389030b85312e43c914a983308ac8c740d781ae21b2605c815107248640058422976723642614b958e9a1d0c3684b89920625ba5bdc07500360e625bad10d25664d22568c5e307e52aa638185f490cb173c1d0857d0c4a45448a5455f917e483c8b644278afa173c1d084ed0c4a21942af88270eea109a542c7510e420dfc1b943ef87de13fa0abc15702a6008a4fece2507a6427a4ddc02718d926266ff83cd2089261e18a929089f30f0421b9348848b09140ab924286670ccc45f44f7897a13dc27c875112464ef24c2c7610a6215324c1c48d0801260694a811d088925fe0bb81ba92fb131408f810a92f725ec4be8f2908d23c124bec45108a63c3a4bdcb751e6d25e626e922a92ef1a14a39470d83820bfc38649758392053c1b0818692e75314330497181ee13745bd496f91ea1b424b6c76509ca567a4b5c56b0aca171a4b4c59f0f7d259606983a1039e022463b4487890e10020e8c08303a201244b24967a63603eca364965a5160aa204dc0110135258e020849724fd25864c882e91329255624593d292a7205441c932a92a3162410f9170929f00d4082494d8b4e171a4a5d34d07e5109e90c800b084d25261e185b2928f16dc2dc8a9e928b15ec01883ae926707144994943a3f2542249fc2792a3124f629b865b23a5244e0e18912927714cc95548c1860e230249cc8e50731180633d94788bf717ec30088f4884b034c22c8424923b247408f84c2926f1ba4a0d49358d061b42499c11526ed1a9e0a386a69263135ca48492d9e56438c784492b9af64444648492989ae19cc1839400924f162ca7549258b0a19a2491c05d2771247e47b81888c231b7c308491d898219f434382a485130a249ec49198b4e16940308022922f2104440441988323e3c9f849158e961d043674913816e045403584ab214d243e28d84e10a9a06a45bb490d86e2063a485c04301be120c08549098b0a1ae489495570bca15d22e6c5a70b99241e3188593268e0a8c00a81ed03b516a62d49514903b167c026825d077a207499747e986021fa49604017802e574a301c0170c050e6600b83988adf005c2b74905802e344a481c0172b7d1bb600b86ec9203005cad548fd802e) (ReplayFast.packedGroup 6 0x3aa284bc6050bfe430484482e4a127557ca7382a2a10b13941e150818506271281dce0120760f648305073a33a2c921d2d0cf20e50dee1bd83a4a0e74214229909aa0db41b481e4e33a1ba424c22b90c89c1738cc70584531c292346897910286f70dec4688469210123461bd88d1212118de39f9072867f4cd45c7833e874b430c1d290970896432a19fc33f067a18dca2354d182a213fa839c7450e9641caa08c3d921b149260739248a48b1d143a5874d20e542062299080a3cf2d441838a56a3bb0aec83c4f27a48a479c79384571e1541e6a0891dd20f20f4c84d54a7a94e006400d94d09f0f17442e78f86aa8f031ca9f54cd9bc6031c7354fa59f4a466a769d4cd05760abc76954cd9e020ab47dd5255a4aa5334aa3555989224b8a825c3cd20955546018802b1b35553e46e8722a27f44fc2fa5547a4aa4eeaa1fc0dd275944d6341943e95072a0c1808a72942744d473a464b89d6144a320c9af1426143450c46218c9618843205545a1ee552c87a88f6a7f74ffc9fd553180360304a284d1f888e46fc68f4fe19fc2378c1ec8fecaa5312240c7544da89a40cc380902c8bcb0cec2f2552780d62912a91c78f000154666e0825d1ba14b561fd900e8a0755ac28189aca24706bc0d892d4a22f448c76f91171ddd21962cd88649f4f0ad47d35515805e46eaa89c02f265717448dd45db85be0b7486081b50bb64caaa88c1b52655542622b8dfca51f06ac47c8188822304449474ed185660af47684b1195fe0d4458854ff835e06c403053ef8cae197c2ba40a78156029c47952579c820baa480d2570aea24049f754cd848615d29ffd4cd27fe37924c4c989207153d601e916ea9df161c96942eb85d629020aec01b02b953b68098699202d53ae202939a8bcb179437b44bf897e038a991cf8f264538261ed8e0892af12644ab42f585ea2732a72c4ed26ed53769e78574a6474fc41e093c50b5a0b8a86bd0d7264638e29ddd24b0ae9439e00c801b2776248a0aec01902ba439aa6dd0c105bd536601580311b3153562f085e5225153460ae89229483527c52049258d721ab446f9557124916be89691010982130c2d7805aa99b0f5c1e48de6a98b101c6f95407949e16dc52650e39bde1bf46f950c581ca0d0a4a0d451054d0e563b38394925b0f4c862419d833a501a321d0e30c8611844a04643a1c6190c4964f239e0e3c8c2288f2aa20b441484554a7a94e0f1aa54d53320fb4e6483e54a7a30616a28d5c1532355528e3a687430d9948ce3a59232a3f715848fd51af8e7e0e4a844c2a729ce4eb24bdd1af12f611b484454a181f624caa38c7650ec21992692c7651a49517e34286cc8fb71f6c1424a4194820ba45225143a8e2240a5dccbb928bd3fce7f99142910f1d64443549f8606576aa4ec1fb0751524e3649492a92b1c443748ad10825508e19a82a706720962530c8bf09350bf6965942285d70c0c17e82eb14c1524eae38a3f01ea2a564d2827b15291b2674682810d911b3e3af86cea92328fc526548d8c6219a22f1d4e72aad177e2ef85e2853b0a74172548b95a24efca2b52a381ea04ea587c6c3231129de53b92a305fe0c1c58754798cb2237aa39c767243951c62f285e12169519617e830314e5508e07a88889fe73fcc7fd83c9200d3fce1e783d51fe52ee62dd94231771517ea118b0ca4170e049054ea19d420594795545ba37e0e9aa0fc23f283d4f860dd826106d10c3e381816b2a610c269f0830f061145d63a2873d0d99056e0ad910c885b10b42ba415b82b64d22863c52b0949234622890c68b1b23448ba43b38b1a0ecaa20c1ad030d251e4a38ae50b762a72a15d44128552ba613d8ae8a8b3516413a828113c15166514827316c55106a2082750502277aa20cb6104e6289aa15caf3164550a6472826ea84f3f8c7f683cb1fc1508e2dc85b7161d24c63ad8930a83f07ec2ba541ba18223ca9d0c2010b62509a9bbc807222a324227cc56b09f125c60de897092630c34498461186a2184286fc75321bd46c63729376895f06f4257510788ce441a46bc75911ad15be2b1856e97f300bc5fc48c3808246c21f7c639274105660ac83ee848b02f4122411f823e230a2d5c1dd0b55218626f886095ab06f456a41e1839e078294cc1bd2531437e17d90de97d30d6c5f453778e8a5772947c1c526ed12be08a84aea4df0c0ca0f429f82a60a7a882c45d24dd422e8459105251d422e845909108da3c1aa0cd33522d949be231926ea46306f49185415828a2b6290bd217002245baa06c8db05c14e1e37a8372a3634e1c9ad508988aa46c4844540797560d6c563495f86ce22fc4af4ba9860e2ea2a00c30105fe2a0a9ffc3d11fe54fee7fb8ded079a40129f7d55b09894f361249512853f0a7c1a153c7a64a497c8a552c99fda08646f146a1862e0dca21cc6a11b690a2612e828886830a8421c82a2853f090c14f83408df71bec96451e991b213128edc24b233255227a1cebf056a3d0a047c08f048d46be8ed91af23d225ea468c8d109494ee65619428a76703d48745073a0e61d429d5c8f52b954e8619b82a2a73b555c97153758e8e1c9a4bcc1bd12f1490e3a292428b5707fc2d5523d8eae1c1c91e8fa8a6d754347db53659bee3f840958ef0a69b5504271848119f94cae0d7809511b529de18182fd060a29da345c68b0b65)))) (q (q (ReplayFast.packedGroup 6 0x15dc2bc909ca2d708bc8f78020975b2eb47864c2b9c86082c7b84baf8e864a1a5d6c2bd21392e8e2be8c2a96d7196ca43494b80560ebc8b58070927b24f4958458d8e7e1d1493084970e45039e360858c8123039c04884fb12952da65b485b717462dac5d780bb16a12e862bc957896d32e845a78b6901762eb2ad8c1670a3155e634c865095d72c0c575827b137d55c687383c6a08341047d982b51de1559e01e81da9edf3e540418e909b7b3dbc10c820d1b7910be00f842f23d1247633e891caab305e40825177a2ee09ba9d3d3a714653fd622a8ff4aaab00ec085554b8b560812a2cd0f528b1540e701820b1ea91bde8d686f6a93b16cc3765405a0b2411c1e790609c67042c96d9404874b0e9471950cfa19e130a95cd51106d1499e1069266a20b132c88249138d7e5562321c4cb0c85185630a949c88771354489415582aa10ea89ac7652269315e2c28c568d230dfc34852438e96490a8edc25323b545e62d292b892e71c648bc442788a6109a459c58512e5074601381d089af135c459523d86ae48f2a76c3932b9a0e42867c1af036a433a860d0c1271d539e074863b24d952aea10816b02d239228d3c0831572469c11b5459812a51420a6d0dd029a552aa28c1030202008a862c2a5218a0a8aa10cedd1fd6059c735540581b213229ead237283a09eca10538faa220b8298ec2a5054603948dc48f783da4fc20c6d0f521ee23dc0c6526d91464916472826ca36f2e140fc874b11e5461639f9244a15f041400f940ca13f46b41a14e0b9c164612769cdf51bca115c6f54a8d9da62a3274ac2df05ba1cfca02429f854a0a7c1514d8d9d2a3aa41e98d8c93cb53b4807430ba05e408c34c902a85f30c2c17c89e4a12f01049ea506da38a0c1c98d503ba8a20a8204ac14d012940e627384009f8f0a0cabc44b189ae19cc08a938f09611c6e38d956716493efe8578e3a9bb307bcaed4dcd880e0092631c1ef11dd2bd6343897c845b08b403c4025804a2bd403c4b81a13e373481c4b6f802a4c342b5931c95eb089c01245738ae60c72561c17f02f2449a55bc03509ce042a3f5c23d2bb907263de936703921faa530c6cb2be12356acf860891a755747df83cd1f8d213ea128c96804b095401247e98796376209ed45915ea2c9413d89ce804b00942c1917b027a172c631894d0eca1b2c205854d035609bc138444589365554222414b88d257b209ec229004b00948bd8271004a45ec303813d2bf2052c956931b28da136c83886c320f2193c0c0c8d52ae1052e012917b027a181cafc91c5029615140c08665092251fa0c0c1cb004a45ec83c864d04ae086c8ce946c82974714469931a827b181c012917b027a095c12681d50296152c2a286c309ce0604335d5b1031d060603d9577207651b44b3906d17023bc20a5d17b127657d209ec02522f606042a585450a9204f412b821b236e063487b81b30296425c18e413d83020ed4303802504ae2b0c2a4854522f60b9c26589e9001e471498d8e7f20762dbc965950309c255843398115027a12c4063884f0fd21ea455b4181804a181c8bd81d50436163c12b95f503960c742ff840b0cd651fc86090f7266a0b94a738a60804b49b430380250302102c99e947e804b49b412d83250476103c30294ab267a076c0108adf0c3643a40128083046605948d380a2830345ec30495ff00420604a79d4f3017e0f0a936d603081e49f4126926cac07181c8bd8605049a52ac010821b03aa1824b00c8a9244a5772affc25f17b557f64fc84a2abf70d441ad95d313553dbe71e820b1edd5096a558f8f0ac25092afcc9e9004157d64f48bdaa2474c3c18e45018a3a448c28044ad89c212b2af9c1ab0a9917be13485ef04d557c611485caabd743d487b8060abd310d45e555e780b20302af2c58323f6170a38ac70f0e2a2c6aaaad5550949578e0b3816b1df95786aea905f1e620ac47eb4435915210d4aeec8a304d1576e13188eeaba70a04ae94dc3841a08646e155d7a9560802574cae915f55756aea82bd056a3ed2aeaced705663be2ae9caad04e62a728b6c4e722d9570e5408999050629ca5decbef177a0a0c51548ff839623faa81c07b13d2259ca369503238956fe252849b2b73037c8d249e993d2140a920c533031d45b63b29240811f072c0c691b7011d26062b5916d130156c608580db031956ae0bd88bc815702ac011559f8076532c9b380db06794ee68f7912d192d2a5e1a48a9697030f646cd493f97020d3c563434b927e545a12fc34b27721c6c140825ea9573e3c45494ab04d1565e0208cad13fd564e020927eaaef0674304833f12f51fa64dc87e9135955ae29d890ca7b74f6c01380a51571559699d91a501b20b92aa2ce0720d20f6482054e793f249e2561cac3180d49e697c927906392f2e13481b1036a2f2a4acc1b10356061a14ec959053927fe13588a904d21d2c3a388a301ba27faa23c8a304d94cd686e810b11b60374172429d915209a40da829d114528de1eb83d11f79134e26f84d3146d4bb626f84d313352b0e1be837f0c111bee1ad92ec8c13182456186faa5db0d4454b519daa8a040c0c7512fa83222fa60fc1df000a0f5c1ea8c1e83031394191417b830205ec0dd50dd80264bb2867c09511b118e631c8bd4a1972b5c5638283135d432646d82e4887b1ba421e50c382ca) (ReplayFast.packedGroup 6 0x60466c86091a11336604b840904a6309c60f8cd89a030b247644b9587060df4138431b972a528c114831a99b335b466c82b31a01342668586fd1a113f5e24784009aef35dc37f8d70983f480460f822923ca4b5cb0281df07020e0c1be800507ae3ee46014c1f84ae092c1298c1f232a0e0487d81ff06fe0e0c7e88fd7199a33b4677937b196d3f5e1c0838306fa3ee27e8c38107060df47dc8cde983f48040ff81dd045e4ba496b8c1e9f9f0dfc1c1837d1f972d048758b389f8b51347f88feb0dfa3fba7ddc4db29bd3ec61bf81a70362053c84b4f77805e4d8238ac58b0e293d168a58edb810a4232734c0db2ab137869fe8f0c99af122433448cd81ba23343de4c4b82ae46e2619c0f5292d22b645f82de9117045490947dda4e2222a3ecd2c9042e085470146378c6e130226cc56b0ad2261426c854c807f1644246803e85c7544491982e28f17087c4a647838b4a10462c2931087fb010c247927e872300d48844225844a01e2145c6850d9d083e107825504a609247ef8e691eee17441458de1004e031c97587870f2221c444182a927b24bc47a2825b242e3f72145c20f04aa3f7c1248f770ba2094c7348c4b1f6247947ee81e525e23d1443c88ad10e2335a107c20f1cd2092c1458fdd29ea087c6258fb11eee3d1412e8391123653b42b692368723083c734828b1fba53d4125821f0b123eec12b803d072202c4206872913d10e466258fb113fe0e42145cfbb18963ec41458fc507b20f2c6f08fcb00aa283c1c8c2b71db50a2e1078e6904ae3f7c30e8c4b1f62083c734828b1f760e1c12b8fdf08223f6c394870317750a2e1c8891b072606a439f82e12839083e1078de11f7647947ee828b1f8a0f2ca4c8fca851747947ee8401080e0fd42028fdf1f9e3f6c2bb861d0b9e02148a58879110220543c782391a2e3f442418eda850b0e1c10a8049186609743ed95c90fad083eb0b824d1fbe083c7e283d91fba16241428f45043e56ca142d617049a3f7c013820f1f8a0f647ee85891f76312c7d88387042a031c0ee83cd2b663f2c2d285c30c8a390414587890fb20a14187c25b1f710a2e000932502d63f3c1fb8fda841f031c0138fbb18963ec48c7828b1fba087c7a2820f0f061e2c000932502d64242107c049042a031c013820f00e23b6c09994ef091e3f5a145cc4b1f620e1c10a80c7004e1874187828b1fb61f743c7932507fa3f3ab0bc0972c2e3f142038258ac2f3ddc01380c725d61e243ec8fbb18963ec41ec8fdd042a0e1c61982851e8a096c90bc21f242d56ce1e685c70b4a3f2aa08c4950801312e6e693b11bc2312c7ee8229231e3f141e683d71f9617247eb4c4ba76237847ef857707b20f6c7e28fd708024a5c1fa8409080a111c85d8fd11f9e39a47ed861d1db6034c4a98c4aa13708a48b750919f9e0ff47ed45c98b1208a42d285c89c2b42447228e1507aa38ea848d09107ae5042848d09b07b642427b9d0791f1e370e6e18f72aa5722fc69e54dd8b0a1afc24494d72b65491e3a884cd248d526602a9144a80312449e951e7808211e2768c04125b5382e04293dd24be493a5daced12a563bba5d4d0dd23b12a0e8f3830105fe2972053c0a721ee0b8a48cc685014e43dc1b4490d950650045d4453ba5ae52621b8d4990b0a181c70583710a761d7c2df88dd176914ee2c285c30c0e382c1b880b10a76243487a90f7298e040408184990456246412c809322a114ee29d94c691931cfc464544183665102705c371016252649008e0aa9af1c5c388955729b93d66709820b1ebd14d6a6b85931eb114a61b885290a6a10240c756158e521c9ca6b859311b94d461b885350a5251fa99bc7212c261b9c37289048a534cdc1fc933726a21d842949348a6a34cdc1b883fb04b149de93b83aea66f0dc499b85350c0e02c49a856139f221c82985d32326154d463949351082558463618b90ac1f2ae492f8d7aac1b377c6ea86ff1bc1549622391bf06f5534e3a187490e4950e601a9438a56f15942b092b6951706449598a8aa8f307740ff9478a8d720241d74ae3822a1354571543da646534a23cc47925b54fa688f849128794dd623f92daa6d30b7c3188574a4af495c53b404d8b3e0132954c74126e942e6147939f26d24aa2487c51b0856243c2a6874528d542ae38185f69c3f1afc4594e0b8a7a063a345c4b50d1516662cc95252155362e1eb83c91c3d0e967058d8b0749388e85c83cf07b6388a615d3e91855540ea818219041a36cab05d51105c942e685c83d11c8954162dc8beea35314f439450bb8916123c20942d98ea20b64a8242e5a4660b924fec9fd21753a86b0591a91d41582e77c8e8302ce41623edd33f04ba1f6c3e256098d064e5ab03c49f080a1282929c97b0a8a0e9a25bc61d1c79038e25b80e28bcb494c2f28750a7fb0594748404d84ba01349fe45998b32167c7b5492b89da24aa83ec72123a641f2568c53722a224dc5688720ac0b244c35f8cc2ac071afca6355ff8e821d1c39155f98ec21c8a793c5a9078d3386793821919c157b610d824b04d1576e3758f96ab9b17445d1549b9d7a3da422c8f5ca3034604a4d4f159e66369c1e98f1480bf017c0114ff99ff2107c77455798d7e172aa6bc56129ad4c7687482b7004113268c284c8a50f18c498e4ce3856a41a22bccce30af2426c2be90988af3)) (q (ReplayFast.packedGroup 6 0x5252072c0e528452e0e1c193e096d7081cae942fb85f6322a25fc1b5097d190e3218f2292ab14c4a4447bf862a42a23dcc65b2a6519de27389108c7b4c8c33e45e58086120c8fe45e1837a06fc0e08994897312e4a794555a1e215d40fa82a489e752aca108e7702ca3ba2278c4c5098616b41e24415888e516a1a0d145045d0b2e8d194b10bd1035e08b8f3101ae3c3c1eb83d51705045e06b8f0f16d636b408b82cb1d81045e06b8f0f16d636b41ec8f3b0b12077420a8fb3079a3c6c2d2940f0b8632a43598249022e1d1c2f093eb239e483431e83c104760d0208bc5890b861b1408b954f1e02321c20a86b31dde447437685e50556083a20acecf082a3b0406b8f0f16d636b401581171e7a0f6412e8f3b09e20f3478d942509e6395404193d9018e43ba279cb6b1b5a035c78783d91e7616241e68f1b0b4a170c36281171b5a035c78783d91e760f3478d85a50b12094c780954f0c8a02c44f444f18b12035c78785c70b4a38aa20acb6b1b5a035c78782cb87b23cec142c5890f1504c646e911c822f035c0128b6b1b5a163c777811704ae39540638955049a09547678f0101060a147ef411781ae3c3c5b58f291b59035e7ee80451ef2101c79e83f51e42173c1d08fdd0812395404291e51b5a009c2028f371912321408b8f1b00963f847f380d71dde087c2aa8ec1018e54fc99284150f0e1e243e088150ed61e0405a9219047201c416482cb09e604c43dc41179fba47946d684091caa009c1fa8f210b0e16942e385c30452087c7778ec10092031c992878922f21e04798813300e1035e2038f3d07ea3c842e783a11fba102472a808523ca36b401384051e6e3224642804b1fc23bbc7f3821f1d82073c2cf80c7278e4c9430f86190f0e1f0440a876b0f7e02d490c8239022e19dc16484f109e6035a7f3c04522de3f727f0c04521363f727efc94d1d813f767ee8b6b1b593f767ee84091ca93f7679d8fdd080e3cf27eec61d0aee031c01393c707ea3c827d9c3d7079a3cc42e48f1a9ef3081c8b74f2987b23cea715c3cd1e35355e12d93b8970736b48f28f3a96d701e40eb8b6b29323c6a5b5d1e51e760f3c1e58f311e1e101c204840507ea4d3c79e8e551e6e3c8479485770c3a452c2e789b1936221e24aac257049a087c12a8e551d9e3b0478080c701060a12496c4e52a3d2366851892d1c55235683789548f5706c40d581888e4b124403d935119e1038e31780e28df72e0c2c6d36313e5132646c84c888631d1c88193be85cb074c98142dd82420b7214ec2272365022e18891b32bb24cec18891af281900ee129917b26f2060c2c6821b03ae092c12b803b0e4a57b4acb829d115209ac04580b10362125c87d865508624efc172458d8e4a02c4125818303ae095c129803b234a01ec3d588d50df61634a438657223e1264454842f24b247bc31046fb8f5623540c1807b03ae092c129803b16d625444ff911f09321bea5b5c4091fbd23560c1807b234a036c06f80d901365764125825b03ae094c01d9203045627fc454826b223e125c32b843128164efca9c88d51fca50147bc94e51fcd1eae0c1807b04964a4412b8253007643f43d58b6b02864a4487e807b11aa139c7ee47ab83ae25442df89ff0ade240a37dc18300f6469406c824b04a623540eb8fdf12a222a41348fdb0ad6502c8b44183a402095c1298d570df6060c39487ab06320bac7e2871a8f571eac8d946fbaace15946ab90ff0ac2463c8b980792402092c12b82532b3e01ec04d8203290e1beca818fe11fe217bc5758ae9051e58347db83d91f652ba657489bc9fe301e418c82eb1fbd3f8603c813d0bde290418c8fde8df701eca43959f11aa17bc09e95fb0df5355e129917b231e45cc900824b04ae094c01d8ff11aae29dc7f080b1267642ba7f0c079119202c47efc8d51fc1355e7f891732402094c36986850d9e355c2458fdf014e55926abc03b24fe355ca064ff1a402095c129832326f23fc4a438fde9fe30c8c34280b12ac93f7e8c7917300f2092c12980b1234a235408f93a1004135b615582b9041d307e18e832304364cd2392c72501ba02c48d2472584e2092c12b825301da1c9460f80b11ada3f7c8e28ff1043e08ac848906d211a18fc98d91a52b3e026c96588bb1d92044c33a91bd1fb64ffca8b87592901425e661918ca12341b48484ff19fbe35b4058872504ae094c7f8807b20da12648465091a5ae42363948fc503013fc67ef8d6d0162307c392827100f6469483695bf20de12147f98feba77208ba7efcd6d0162307c7ef4fe3959a3f1c4d64fdf84ae094c03d931b234a24f406c811f13d230f4ab08fb909aa3fa26b6c0b1183e1c94138825704a608a41138d6d00f6361c20495f49adb09c46b689e904e2089c11482531fbb10245ed42e5a34a0c7406c82e49adb086c0eb824b04ae1d842a683fb035235b27edcfe91bc60f447f14c1f8162307a6b6c2e50639307eaec872504e2075c125825704a600ec1fd807b0922521c0c08c1f0436469406c82e509ce0c7260fcc1f1f723f12684cfb9187a41b266cc73f0e8a1d2c9234c1fa4665032392c1830a5601ea18dc37d07061d340db8c1f04a602c43928cd908fe122c002831b098a35d266cc74906fe0e0c1be82572bf20604a3686090c9e342a392c74304a6307c3a4872501620dfc1c1837d04ae) (q (ReplayFast.packedGroup 6 0x3b3475f8e5304ba299c8878232814702748ea8595064a4d641008dd12a3236441198083005a1f4c3c784050146059c71f420184020a541ed8f9e852b027412c82011cc20a541b282e486c71b0c99442e59f3a031c24392b31f42059c1fa89b309da3e6a14ac3db252e3e7a100c09d23aa0c9401482011cb6084e0638e2d0ba60fd47b3420184ba299c3e287cf046603ce8cb83f51d39029679c8e431ee23e8c75780290092031c0e7825d0106269c465823301e64a2a04ec59526b247548c780451e7a094c12596010162567c04e8f391c86419c7b88fa3005201240e783ff217e02941d0808926fe0c442b387d3032243343bb409da3aa16549ac80b10496094c022917b013907860ab92252775039601480490b36259204ed60107fe0c9404e80a5a53627a204ece051f163d5c828839b14cd011e79e9099040240fc052804701ca078410982951c1a3e54748897500f20c6470982c705aa02747af41e183c2084e0728f0d014a080481f82b1175a3f0c9638015268d0786052807901ca3c3402380a5040240fc79e90991c260b946f081e1145a0ac45d682131f864b1c8cc8ec11ebd07860728201207e3c34709812d211e0af40f042e581ca080481f80a5052b00f49638bac83c3011c0528201213a4fcc8cc86c31a6a0c8c331848906c5056eab3825881cb029402382010306096204ec15f27b5011e0528201207e3cf484c824b1d22027483f809303c2384c072804122e215949f98219018e0acc7e192b721fe3c147af82c7008e166c0f487c72676057ca9140e582b6423c786809d20fe179c049824b040240fc15e82b1175a4fcc7e186c30c6258442bc939308ee039408483f282b707840ad8e1283c3029403c409d814a027403c8e12813b0274847815b9e7a0f6c84c409d84963a4404293b1014a092c7488201207e3cf484c815b1e1a45c49f9809d02be05ac8aa9094813b384c74880c704321594013809d0f0e1f041598fc3256e43fc7af82c72631056e1258e91040240fc0b280ed014a3cf484c82bd05622eb49f98fc30d8658449c9956b128d0296100903f1e7a4264103821b044e3d7c70980490b360a5407680290aba029412d81e70f8e0f6c6e4908f29e612d484383a301a607840ad907f010a0b94748415b87f63a446f09522814b02947ca855d044e0a5479e821b1ebe081c100824b02b515e6244961082b703b481f8de11d22384c01490990b3601240e780010f0e1f045aa82c702b641fc1d080850ed60344069920f1f85056e04985e707ee0fcc545815a814b089c70982951e7a426410d8f5f040240fc118825d14ce1f143e7880720fe0fdc84a8169014a0fec748455d9e7a426410d8f5f044e384c0638e9104963d62172cf5f04b6079c3e287cf05ca092c7ca42e584b60b9214acf0d03ae0a541138f3d03be13bc7098f79213113be02086c309224fa466c8c1e852b3c341138e13040240fc79e9099213a00ec74880c7052a0f6c8479155212a1ca44b44295840246a47868201213a40fc14a82b31f850a561138e1300763a44063820104b23cf42bc909d0082426410d8f5f0b3640fc06e82950216111c27787010a724252277c0dd040e28ac18b8315140e0a8487f823b0c462784328827910e90a5606e815f040200ec12c8231044e384c74880c71e7a15e484e80412132086c7af859b039e40fc6938d230d321a5434b908f08f2564c843848b0746189484a88d10e02548c51287c70f7613bc27687790c1e17544364201849208049d88e1284033cf41008f5f00c63e3c6e4420184a63a447b78201068e3cf417390990426166c02481dd004e018c7ca80c704ba299c3bf87db26121f140de875d07161f3c3fe8233046e1fc40a286e10aba0cb414a81e09ef30f6c84742018402094c7484f599f2a097453387c50f9e0b9640383fb20fd080610082271c26086c7af8f3d21320924052c027018e025c7ca8f6f14ce029404e42019e7a42641298e9104023c340209171049201e49f98f951ede384c0638027013a1e1c3e0883914ce3d7c95b8fc307b6423ca1d8479212a421c22982e525ba012c25393a120ed080603c82491c263d647e180d104a63a440168f3d21323e547b780c7013a1e1c3e08a671ebe3de412d82011b913de684c8f950f82299c7af8871005a08dc2ae95cf00963e3c83b4f5984a63a4479e82491f2a3dbc03c802d2132384c063809d0f0e1f045338f5f22ce372279ec229231e16248f28f3c8b5f16bc9d0477f9ebe3d64024825d00e21dfc43887c1046e155c99f4f3d8b8e172c2d286cb28613cee2e78085107e497c68b4eab9e7605a40b28eaa9e773a1c0b390629e6f187406393c69e633cc40b481671d093cc6861906089b350a4ade81ab09b13ca68459107220a11ac86a4f239ca63bfc06b8f350e52063c4b4c7012a9920ae4158236873f0e7c4b44f218d323be278dc5cf264a1e444418893080a3bea320c6411372142c5124f0f804241e415e90e89e03469499d80d918793bbe8e9939697431a645d085590b793b3e2ba88dd0bae1c9a760c01526193956a9b912d05490b961d182e49c5715fc8a5442f802a10ba25fc1a9097d36b63b0893699170c5403c436386c645f2487c4e1121d25fe0be831b12fd32269c99278990f0d1cabb42fd86b60bf2642d49312cd07260e4927e924b1614492470f8e1e) (ReplayFast.packedGroup 6 0x21e4149839e81e7101c0724005972a07fc0ee80f3045e0e041be831d07064c6c1be838301ca06dc3a18401269a558426a84e7000903ce0b780f301ca01141bf81ad03660df40c38c2f262a077ca69818b0c123f420efc0f30e921d3c3a1874d06fa09541298e171509061e0798743035a1532079c52b0802039607285b503be03cc04b831b184e061c9d8825307b2301c60082b117e903ce1c1837f01e6443412680e504260e041be824908263ee47e88cef0c3a545c337853d0301084e9d8838106fa0c741c1837f01e6443407281ff041a166c0ef857b0d2609341ec8c231826187471592350b7903ce0798187830e03940ef83cb07020e0c1be91451f720154673418781ca16d40ff81dd07060df4117827081e703940ef93b101e60f645fe40f3a762084c0798255030d084e07281ff04ba166c0ef857b073a0dfc1c0838306fa3f3c764828f04262fc46118c011ace22d2109c0e507b2077a0c3c0e50b6a09642c79359180d03ce1a3802504b103960c381df01ca03cc1098cc70496314c1c1837f221a350c3a48743049a35c411986f9175e1c8c705849702be01ea119c0e501e6084c1bf8d0706fa18240ef80e501e6084c663824d1ae215fc1c1837f221a350c1258c53010a341c0d6815f1c163ddc6bb844714f62ea4123418781ca03cc109838306fe331c8868d430496314c68381df06fa061c63e8165049a35c470586f90c11084e119824b05220b940b78c4119be084c66742e5852231a40b78cdf0426333c65082bb1a150a461c1837f221a0a440c3816f049a0dfc1c0838306fa18248a889671f72319a148c38306fe4434126837f07060df41488371052b06041a883570b1a19ba148c37f06fa18248a8807a846732e41198259052231041724233812e309c148418781625102079c29503fe097411980f301ca06b40d9838306fa0d3463e8d7104ae061c629802502ca33b41c38aa4869b05bc1728c81056e33ba172c37f035a06cc1be8257030e181c304429581ca341c0b78fd08467039462082331a0e333c0b7821319bd08ce0ff80e504ba0c6c118825906fe0e0c1be8fcf0c0e06041a6958c81e708c407285eb01e60c6c12c40f38bd608c4072823302de341c63e80f3012e309c1588cda846717ac11880e501e6025c613823318d2337c1568cce846707fc12e823318ce0ac4666423383fe0e041c1837d070e0adc59582c918c903ce12c80e583be03cc072825304aa0924119429182de32d41098cb6846705bc1c0838306fa4c6c7dc8c3918ce32dc67780fb01ea2fe2109c1ff07020e0c1be8d0082df08a496740e581e60c6c62081df073a07fc1c0838306fa095493991e504923b2410980e502de0b241748cb51802097406389d482df07fc6668cb702de300a109c1ff260e30da0e8c2a90fa621c43c7881110f21a941d7850f0bed05be14881d081e7077c079802f03fe0dfc1be8255049235c4663857f05521f4c438878f10f22ae49668d7a81e7094c62940e583fe4b1466e40a5a79e1b52051c91d225d023e051808f0cae1002047c0a3011e1954200408f81ca02941b1836f011e16549ac8f3d01e618241b98e0520ce0f6c82e40f382de16548ea93c3191103961b7836327350296129917b049600ec12980a30c5e023c8c782070b2a4d648ea8f3d016218241ff8e051eae419c82b8eff1f16039482840a38812165405280a30cc6463c18b866909320dbc0479359255a18241b98e05285e3a1c1099344814b123469a40a38802028c1b7859526b247540228f3d0902126432d80a501e622a42b7893911ca09242ba801b24c22522079d5730a521d8439382531aea434c71c8f2f1d4a059c07940a5aae644b418e40a388023cf48ea859526b20294389836f091a1b9c9d5874511ba14a439e808f091a126424094eb130a136420481a9238a084c26284d30145029639e836f011e463c2ca935906c619a43318499062e4aac2a686090d4206ac2048e051d0e23b410980f28147028c797408f811e14ac20040a39d4a38e482e816501e502768c291e8811f028c124917b013a028c12480a5046608ec1218f3d04921654200849922da023c4f48181286a4712119c0450a761ca424c9274814b028c124925d0149080624086aa81e7031c3f940a5813a028c12482131e7a0294079863f1d260d8c959820084273aac77f8e5302d63cd2100c18f0402031c4dc89b30dba262c91e917b1359080675783db1d4903ce1008eab01e5080672980c71e4503ce0c780f31d0e419c831906b018e11b44dc83db135e192482e84e7136d03ce15e8eb3018e45ec28140a5813a028c124818f0b2a4d646d5859526b2028c1248e05014a0af472340a58b2a4d6405182491c0a08ec8c780a5062e27a2052d50d0562377a051c09d04b20d942ca832526b2028c2f29411014a38fc6e88d911c6203cc1fa8e28814b027412c80a328220d9c1b2835f068e475402285952c023cf417380a482df126433240f38ba6465c88a8238814b0c940528e5b1e82009c10940a5864a02947578e6114ce1f143e780f2814b179407680c7014a09747d18fa102de26b413c89b482df141c959816f0c82123c1ed8f6c82df14345008279144102964d389d513c250cc40088030fc61ecc15f828d0dea05bc4ed40a3813a09641b291d5008a1654b00832526b23cf405280a31b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec06b4975a732463c13581d703e2386a277c0f50425001600284ee814b00140524973800a3b3a071c00501c525a60028cd8826300140984715800a1c524b2c005158514d6002853492c70014a6b4949800a47d24a0c00529b918de00286369273001479342d9800a0b62492c0052285248e002903a92130014ab840e7800a039a480c0052b5505ee002817a91bf001484948d1800a50fa465c005120122d600295ae91670014a534875800a4e7225fc005097d21b600289248fe700144a0415d800a05723f5c00521cd1f7600289088fb70014a6a47cf800a42222efc0050bbd178e00285e28977001425d47c9800a25ca3e2c00524211dfe002921e824f00140934779800a43ca3bbc0051d151d4600290b48d6f001435b44f7800a13da3a7c005124516a600285a8899b0014266474d800a557a2ebc0050bad1d260028d0e8e57001439545f9800a17e221fc005087d1d0e00293ac8e47001458d46f5800a556a370c0052aad1aae002951c8d4b001489346a1800a237a34bc00522511a5600287c88ca3001488d4641800a1d420ddc005037517f62fe88c51b59183e35f8477116517f600285490dd236b49e78585223917965bb842b25f90a4623582908bc303f42eac64d01ad055600f927b0cce05541f945c9891a48fa2e2c0052112007ca98458d869e084a2bcc1c514dd085610a82091b25159e00292f501821caa2b2c55d041e0af476a8d9707b23b622aec2b10566035a2a3c54d0a7b14ac299807a89a703d414784d3280514ee009801f07450fae00983ea835b0d940d64529861a54ea281c21b03ae07540ff44d3851e0d3ca7b43ff8daa17045c440ab839614bc8ec92630156063a1f5c01f0fd50e8e6318398873f151c2a584a487370a3490a4383862a50f21c0c005279e16ac117420d8f72196c37486e5088907ae0d68608813f081c03c809e830734c4572409f8706060c0178381073e027c10681eb04aa30ac30e932b049236ba0f5c09f041a0e0c1cf8381030600bca8181eb185618748cd9333101a36dc43e85f50e060e6a0f5c09f042e3d3c0f58382813f0e7c1c08183070636fc1048f4f0746027c8cf81eb875a009204fd5031b7e025c103919b1012204c3e08791013e370c90092c71b52478400a8d170002001c13982812a2a0ac42ab8ddd03d60b1c87c409fa336203443e88130f2220243e0802f040e0af48a3883f056636a414082750aae37748b8809f0aca001c87f82c703d50e8e1cf8dbf0702060c1c182551856466c404887105520e861248dce873f0e041c18183005e085410c80c704163d3c1d082190416031c1cf8ebd075a540c0b280251ee233d48cd43a184aa3dc48cd88130f224bac1248f3e873f00bc103933d1ee2466c409879125d600049928f3f1eca0924a81816b07370fdc6de43818706081c1c082150432082c7a7839b1d7a01049008dc308c6115c7b584791ed10e6e1d680ed08de1194a4d8dc306fe3daa1c0c383070236fc1048f4f073636a4237846508b2370c71b837f1c5d0e6e10380412402370c23184571c6e11e471743818706081c10b820d1e9e0e046c980412402370c23184571b7611e46dc438188de119422c8dc31b760dfc6dc41838706081c0c18381073608341cf8d8108de00f49638dc287370e041c18183040e363c01e92c71b8600ec2378da887030e041c1c20707060864105918f1eb90e0e1038383041a463c6da4383840e463c7084183840e0e041cd950307060e7c6c781831b510e7e103820d1b02060c6c9439b873608341298d808737094c6c743838702081c1c18d8f04ae00f461592c71b86092c37f95cd1b9d0e0e1c0857b041a25146c0880d04ae21f41258c2b229a36ba1c0c207234208641058257007a094c7aa8f71258e092c6e18f3f0dfe17440c18ba31d790dfe317916286fb054c0ff81f123590dbe10d92b703b50d8e90080410b2618c487d80dd12c649b41b18019276e07cca0d8685231a17f4930436392c6037487d863126b64804020859302ae312c925950d0aaa246499d4299853207cc0d9434d93120cf619e83d1079237da19ed03507ae37e2172c96b285209c2119c45f1741084e1198ef105ca3bf460c8d9b04263bfc20484051c960fd42008efb018e009c77a85cf1e364c9406b87870902205411c8ef68637120406b42e584663bc417284091c950b961728d9b04263bfc2bb82331de2009c1fa8f371de90b961098eff0c3a15dc1198ef10b2a0fd49018409080a3bd475b8e4b0b9e452c042820d0b3621e443d88150ee20fac2de95df26624d3c79080d6848321c43e0926684670b946cd82331dfa0f2c120423384660b961e683d707b23bcc77c8efd0b4a503c2e485891dba0a1465485c312363ee4149c4e529e50a4623480d68487087c2e24213880e3bc4012840f07f23bd41098d9b049a392c0428edd1d8a174c9018eb704120134120d4991de508ce8f28d9a84270f641e683d71dfa3bcc77c85a52b76139465f41ff847658020efc50d0dba538c3ff41b7860e504a0d9c2430482506a0d6c23b067a06c43ee4153847609141a1815303aa008c0c5c1ef2bb9061e535816f81fa28b2079c4d117d903962f092cb274d0016072800518324ec40ff81cf06fe0e041c1837d1d924c6cad482ed19ce33b40798cef0c3a15dc1fa906f19d20a842e7914b199a) (ReplayFast.packedGroup 6 0xfa4414885d2b3a167c68e852b0a8614fc28e8bbe8b3f10142a183e910522174ace87752b3615f46a78401090631ec0168f3b1a06150c1f4881510f220b43ea85cf049254fc2f98cc504f6201a226c1e3088e167c3a7844d14de100468e444d8e9e0f9c0f1844d150a2c0420280df16362cb61fb8d149637111c2a185cf07d2205443c9305107e33da580ca851602119c2028c6e9603101468d4a85888e15f42a1846f08c631e406f83f71a7e444c37f930519fd1136202844d005e118c8c98d4c889b346c2268d188e9f15143a74a598a861504a24474fa70a167c22381e307ce3474104802f2326353c06f8a85005e150c1e68d2f0122551c6a0459f888e078c234845308da1d3c2cf84011a311d3e22f8469088e100468d459f87ce078c28380970b3e10042888d110122104a2cfc6fd0a7e100463780df0e9e145442b876d01be167c52c474f808244da2cfc04b0a8615041e983bd1a42167c1428c9887cf14443a78d27270a0f9a57cc0850a8614fcabf8a6a87cf14443a78d2707ea351c2ca80850a221d3c69381e30a8614fc1f388290eea2174acd8d532b4e320c53584051ad51d3e288874f1ac20f546b983c91a6e4f9c1eb8c248e9f078c2c0851115f234dc5808d530122351c41184690a8a35aa048c4b5078602442a5874e960314440f1858108ae208cacd8d470eea0fdc40781b91ad52be628883cb1ae60f348f28c2495df0fdc68e4ac387ee009c68a85432a8d2ae61fc958f1a292a9e69083d318192a169e98c1c94df118cad24a6b8a7e560a531c53f182a470c60e4511880e1442512c0852b1e44ac4dd4823ab1e208c9ef4511804a078c2888a6b19c914462888a2503c614fc2c0802f08160fe41d78809101e205442e958f1a82144c12a816b19f51c068f28bf28a23078c2078a25049a095461a8c3b08160fe46278c470e02568cabd8510944b102c20781e3144a30fc2238d1d08da114c6378a631a3129ae12a82b919ed298e06f83f91a2a0214ac7882d0f2226ec52cd3d318192896231846908ae102c1048d59189e353c01783f91a8228941268cc4944b150c0418cb1105a1e4464689bb02be0e4460e498189ca1d9449a45118a7e1442104c46908de31ea0f1c2091afa101c69582091afa102c20783f91ade31746a4802f2b1e20b43c881e304aa3432104c5431302479461482091a5610241fa8c5d1a92009caa34209841226048f28c290b120f5c6b285a50b8613941e049819af228942048d2b0c3a260440ec81d2b2128966bc85eb0a8631745128c2907b60f646b28d2b07ea4a5c2008d491aaa111c85d83e92b0e035a512d499041120768888e2a841314fc2a08d39041235e41e583cf1a5635941fa84010812121c24784751a92111c62e8a251add082669c85430a82162452c8c5d081234ac1e68c29044a4d641258cb319e6332c104881c94b334e429f854123ca30a41e683d11a563594200840507ea123c23a84471ade3524512c0d71aaa059c60589d790ae144a4c0c3fb1a9125d65f287f292ab17b41e086ab029e460a478cf03079e3c2a3dfd0710f7e0f546c547bf8f7e0f441e78e108f7f382483a45ed8e9e0f0a27ec0f5160217b457c406989fa51b4a5984fd28da1d9c90e8aa70f7e2d6c1ad807b14b203d4109835f1676275c577807900d251945fb8d9916e60c4c0898b2c8f7f13f4a3689d722420c5c577828116ad13f65ac89d716ae0a041418aef09fa2d22378c64901ea035a293c74f237913f657e89d706222cb43ca8a5889870bfc1748a62896f12dc71f44bb83ae23b21a5c24904d10b7e9b78bde83f70d3ca0a412182420b7c0fd82fb8d8257c20fdc12105be4a6c2ca81fb05f6123435f931509d200549a3913a85f714c43b0854d03520a1465441fb83f64d4497f87610a62048416f8409253616542a681ab05f6306496b85c30f92330c2e590fd0b4a23b47ed84f306963f8a1d8c54b09750b7e09082df05f7196c20042dfa536181c090859526a214c497f8761040210241fa81fb0a9a06a40d582df0dc2199c1d882fb063a0c8c89688ed05b20c642698713049217a4905431987860f0400d934725290b660fa81f311ba0b6217dc6e125ae08048c788ed05f656a47f542fb89860bec18c44d3a4c216cc4b94319a63641b46ba8d7f201e40946f690271c9a15dc79b42fb80c64e0c03a906f268e0b7487e8d751dce3eac1588d75238a558498d82fb12622da216fc121080223c4007918e83f7260c09041dd8b56552c2ba88e50bd10486200860703ba0ec429891d30ec21c8437585951c364bfc18c93990dce07ec0fa82df0452048224fc0c71135048629893990ec2165470d92ff07620c6439091d30dce1bac0fd81f50b664d44ab2849f252a34f409083c2893f22fc3a1849f003613841e141fb86460b7c0fd827085bf506c16f801f0e850c662ca85310ec2139c45784071b0e1efc0d489370e42386c2d385a512d613f4375929526b6260429341dd8b2a14c497f876103ba100427384071b0e24f470d85bf0631077620083b1144a4bfc87e93510a621d848c78607253625541a3824912ea07742da82fb81ca3b2498d91c50cea137ca0b8fe309a61bea0eec31d045e07740728ec92636471426f86f105f603d47f14a258b2a14c43b080752b52014c60c860720f926ce58b9081160d26269a8807a930b)) (q (ReplayFast.packedGroup 6 0x16143c542098f1a206c414958f1a2a082465e82111f1e344401985850bca173460645e58b4e00cc1e88d1b043e4812108c5e7012600cc2c28d1d1932296468891bd27ce1694008801b181a475c1f980c72b6e226c62b810718dd0826414958f1a2a1f441088c9905520822108c0830f1a08944dd8c0c83cb11b40f181e50422349c2f288291571179642e85e48c5300cc248847718de1a7c68c45e5888e347429f851302d6095467b42898e7a1792108c1e5088e11b468e81e3006614fc2a082110eea2174289815f02ce31bc24284911a32346c21183db019e253c606421190fe15dc2368d1d0c3a45242fa8cbd0e06092467b41e588da34740f186291a4e079467b870307ca217443f861d0be907963808d150c52349c108846d03c618740f28c0d07a6031c10c8d111f1e024464c80490b360a249848cbd04b62dd20f2c6291a4e078c019859326b24e0c1248ce51932079465e470188da481c314c1e30c5230341fc8a251a291456019853f0df21c7428a816b19ed18a6108846d1a3a078c3148d111572209440b8a5919324e0c019462980aa18a468c84b5078518a655c88290eea18a434fc4552b0108460198d1b07b630348ca8d1b079e34441ed8c0d03c6339434f870110ae216440a87711572349c2bb8f8f260232642cb82111a591c0668d83db181a0f3c688870108da34740f180331a4e0f9467b93010f621c4c38c85a88f6300cc72e93008e03346c1ed8c0d079e34440f1805507f23454ac7882d0f22021412a8cf71a2e18a65078c6e88db11b40f18543158630341fb8d1507d2173c40a887923ca4bc469045518a3e05448ac4511ab1e44ac646446d8816349a1f2c53f02d61c0c28a420987f2349a0f1c03303c630b410492d7187d082610483d507ae1c0462a40d58c5203543d84209989a00cc0f18c2d0922082470f8c5507960f945f981e3185a310c02a8a0e87cb313401981e3185a12441048e1f07b23152104c1e3185a00cc248898883c700cc2a1853f03c6111c1048c3f0062144462c83f9188e11b462684771892560441e8775104e203c1f28551075d11b6104846d187d14461048c3f0062078c223803310a6202441c9581189211dc626846d87aa31541048c3f07ae1c02104c1e3088e00cc2408c492b0220f441383f5188e56442038c5883c700cc0f18c4f041211b462a8e1f0d7e1be438a8c590a221d3e29f846b006215fc94e446d88da310c3a783cb187d1d3e01992d107a62fca2cfc819104e5642236c46d17e60f64288c401187d11b610481e3189e00cc9688c3f08d6251440488392b0231241f3c4b5267108266268209187e2c048f28c4d041230fc1eb8bf2841300cc968859117e60f44621910b00220f6c8de8c5483c7078c2028c3e83c7078c23285451899078e2028c3f00620fdc623840b0be63162019c3e7006608240f18405189d078e1f382090b3e30b42888c590066078c23695a107ea311a2cfc20907ce167c624851118b200cc0f18405274a313a2cfc033090610040194209881200ce1f381e30b3e00cc1048c3f1a3a11b401d8c6e86a7564468a42098066167c1f381e308d2082401d8c4e8067167c1a9803300561f5428881e30e9e0f5c1e688151072566c1fd885b1a8e568c1258cc88e9f0d4c019802b03c61604a3543538b3e0f9c28881e3187e349c3a78d1c8067167c1f3851103c600cc61f8d271a3a0d4c3a7d5a107230fec68a4353806630342cf8d1d07ce30fc0f1845f08da114c68d8c6f06a63462019c59f03c62c6c019846908ae08245378c1d1a9e0d4e507839100a2013c4bf40339636167c0198353007631ea1a9c5110b3e35ac01885f315dd00ce58d851103c62cb4018874f184a14440f180310e9e2cec6b98225195e00cc9268d3714b21db41a94b3b8066078c018874f0a220f2c9268d36965b2c6c28881e316922cec596803b18f2320cace93a510ae31d440a83cb2b2231c40488c7296772cec58d4b55a3ca2fda5a4c3d5165a2cee8f2803b17ed2cb601d8c7e9637078c2cf83e70a2231646278bf308d24e94ace87d510ae00c43b69203186229646498c4307aa4f9c62a4b0187aa3152577c3fb1a811d3e2c0874e950b138458e485b83c616041d7880f10ba17ccace8d4f1a8234bc0488d588fab078c2c083e70a223164627874fa4ee56722f9d3552b21167e1f3851103c610341fb8c59187e311c2e79591105220543ba880910f244c461685f32b36312423f859e8be70f9c2888c5903c6111c22b8c490b3f037c982883f1875113606f930487cf078c1f3857d089a167c0179193075e208c407885d2b3a17cc69d83f71a9d17ce0f183e7089a167c017857d075e203c42e959d10121db42f9874f07ee35641ea8d6923ca0f5c60e474f81220fdc69783cb079a29646b48c1d044a329a2f9c02f0afa0ebc407885d2b3a208c6a085f30a8a34fa2f9c57d10460f546a291e507ae30522cfc44d07ce078c2cf85f30e9e0fd42028d412b3a217443f8c0f19821f5415a8cd5057a0ccc67d47d58b3e17cc1fa874f121631ca3a7c5f30b3e11341f381e30e9e34ecacd883d10b656742028d408e9f0fd42f9c59f03c60f9c68a85f30b3e345422683e70a22078c2a185410e9e347437e959d10ba21fc6078cbd269236b45e6842b17891d3e2cf8b2c8be734649d28aee8b3f11340f183e70a86) (q (ReplayFast.packedGroup 6 0x2a9a1a9c5cd1a4d000e0048003012200cc68c83cb079a354460b81e327a2354c64f8a591032209cac88352877b0fec048435387f634ea108c091081e0fec1a98d2681ab11dc979404b87f63512004c4090121000e04884090012000c0198d1b01aa31bc248804a81ab035400480031a36560441d881714b232641c8821100650e4652c8c991a420f4c9018c0c81ab000c048844700960f9422a8390809700240018d1b07ce035441d881714b2326402593211819012e01985430a82012c1e983bd1a42165c20843e781da334c06e83e68013000c0488009089210241c8c40d1a390026004883b102e000c0488409044b296464c83d1079e30341128d208013000c04880330a8614fc2a095810846108400580090ab615641de8819104e0fb41f292d707210f9e048955507cb02440f2c40918dd000e1e48091000611440f28243881a35620f2c00308a211641e682430122079483783e4848702442068c1c83cb103463d4003800620243b688392b02090a001c53f0a82079421184210006154c1d743e5a80200ca0f2c83b102e0794121c3cb14b2090c8f28c7f264232aa121ca59079a2fec5fb824307963082121d2590065079641d881714b20f3401983cb033e07946108bfb0423161435f824283cb00c41e5883b102e29640f28209a40632aa0f2ca59044a078c4298cae83c7103c048419f9836328c1128d5c8123067c1fb809127360f942a181e303ca0a245cd8a0905062f020f2c09108d9078e048939b0a8614fc28a409187ca067c0f181e50a7e0f9c104821102ce144c42b885d1072203c34f919b07f2067c69b80911aa5084610881e5006631c42218bf707b21e0c63f420983c607940cf8211006608242888c7f07f2320c8cd853d101114460f181e50a8614fc2a081670a26215c42f885d0eda1e4440793df0a9e0ef4003924e87cf0f940cf81e503c60f9c2218d2f079635a42ec876d07f220248cd8d6a888715240198055277a4ce48a990850ef21b8427095ad0dd219821f3cc1d03ca0f9c1ec8d6887cf00cc60e859303ca1afc2e185a5079a34ba1f2c1e507ca110c23584591ab2353c2888d2f07ce08246b443e783ca110c23583e51ab211646a780330c5e0f9a2ecc033079a296460e93d1194d110e1f2821103ca31ec63c845118ea14446388209088631fa29ec76d079a29645fb93d118c11446048819e888700cc10881e518f6114463a862f07ca31e41f3c4470b0a4bba1f2c211088607920cfc21103ca067c1f283e70887119422e8c7a87cf078c0cf84432b1e20a442e83e5042207942ec83d707ce2d52221c3e50996067c10881e503c614fc6a08c730a7a059c289885d101e25141eb8d4507cf479453143e5833e08440f181e5006614fc1f28d4118e634fc0b3846b0a22144c42e880f128a466c6a28d470d7e1c5430743e5833e08440f181e5005e00ccac7882910ba110c1f385f307ca176435f85e58e2a57922ecc1e503c6208c2bd82111ad229ac63f43e7833e08440f284470bb231ec2288c750bca31fc1ec8bf707960f9c63845e5833e07941d685e500651766223819f03ca0eb4019846b08b2353c2ec8d690bcb387c35f8715082517660cf81e507b230741e583e71a5d110e10881e503c6356463c846b14d5067e28e819f0a8614fc916419f833e110a29ec21103ca14f463944438a8614fc2998ad2833f00cc39a85430a7e067c0cc873108861c7c5f48bd28887111c2a2821103ca00cc2ec8c79089631d4317844307aa0f2400d8c7f237a31c22ecc1e503c605942328cfe8b9b0f2c6b9453d88ca34fa108c0330422125c248853d051211b229ec2110a8614fc019849709224e6c28a42118a7a17340f283ad0066150c29f85410826176438e821128e201ec33294d124ca13945e345d98a8614fc2ec8bcf141a0a0c8bd8b9e8bb34a0403d45cd8b9a01ec01983f70b9a4d4453d90dd07e656dcaa445cd87ee00cc248846d0a8614fc9cd82890a2b2f3c5cf828314190a26487873f051111b69cd85430a822f245058283173909469ae863121f6164c90080412a923ec45c8831505324a92108c4850c5e249a104c3cb03cb078c0f2821100664b5c20283f5080e082412892d12662111c288846d07cb0f9464145118a7e350463995851a7511b6ac785cf102a326a128c03325ae09445fb83db130631e2128c033080a4e1412880450b9234fc57c8d5887cb35ac57c8d46841300cc96b8d6918fe08246a2425180664b5c1ed8bf707ea298a108c1e507ea07940f1821104a200cc96b8c73080a35040b3853f1832305406380010f1a21749c2851284a300cc96b8251144a30645fb42518066150c2028401088e120457c8d4f2b0220f441383e92b4635ac1288cc48423079420284070066079496b81e3042231cc6a08d4719f60f9442b88390d3e10042408d3a842300cc0f292d703c6084463d8d03005a059428842118066079496b81e32b1e20a442e821119060f94635421183c60794104d38515f107960f28d2108da078c108820910ba1dd468e83f91a4e0f9467b91e5181a00cc28a8d1107a2346c31496028a2b16142d283c10b861a0c35c82490bbe509434a4211842232640f1846d03ca3484104885d0066161468e8d152b1e28944128c0d0826205c28a8a591a2216949968cbf0d2e18b42ec86ed0ded08460f28d210066) (ReplayFast.packedGroup 6 0xa443c18ee08def3bac1ec8d990796316c77046ed88123b7c77386ed1dd647941eb8d988ddb102476f83d51dcd082e75a820b00921bb41268ec2867f101c76f833f0d32103c72483f91dc60214205857b1eee0954279433f8b1e102c774840f1dbe111c22891171dca095476e818f0c0e093462f833f1236182234cd1e51dd51a2e2de8edf005e3bb4775821d006e18741ea83cb1dce3b8402a932d0d320fdc9808ee907861a2c2538ee508a244cc8cd91bb004620242ad80cf27291a662de8edf1dd60f5477380970a0916f67758eed0aee0fd42028ee31dd2173c03c82070802087475a861d25e2166c43c887b102a1dc411c85bd1dca4cc423a80d70d323b9a376d33f04ba510a34fc6bf08221f248fd46958cca2c6403d80d68c53193c06b42158d620794329865911c9082e10a8d9904163ad21a5d15d072606ac1a5419395fa0c4c3b3921d040e064c04f8629195a026c83d4629840e064c04f876700f23e3c8c7921d0f7e43a427386c883272bf4103918f0ece48740c9909b24e60a1491c8011237a18a4330c26b0492358a314c20700f211b48bd8c85071a4882311d1330c1f0b9c0ea821d1a2517ce1b482ea8be31c4438b86408bb307cc16e45cd837a0c1ca3745ada4d2468a2cfc57d0b7a21cc43e88ce8ac72e94508828317ad0436020954926a204322acc98914f5154e0e392fa888b126c37a84448a9f18bcaa445438d861efa2a0c6312a91000e0018a9a8a7f14fc1eb83d51c8514fe84c83db1c2514f66c48e9707a2363a1dfc5ad077e10bc01145158ade506a289c10927251446aae8a3711a511b6789846d07ae0f4478144fd92a61e1c64644f1806a283c4b2810488db36741e48d9e88930fd47fb4443a3560dca19ac6bf118a3344661894085b73f1cab1415582aa2a641a78afe82ab0d5454b41098e3e1c4c38e81090f721004129844906ce055420941098c6204842c9866702120d9c9ae895e82131c742c9810882ab1c7c38c8631054e4e340aa41098e321c4c31884490212515c472854b06ce1712084c6310e3e094c0908413066a199c23b810905b64efc00f8367268d0b6e318871f0cce094c09084130e261c6422482db24160d9c2a5844288930d9c20144438ade1712214ca3b060228ca16dc7190e2616ac16d85df27dd055600f83f32916158c0aa401380264ed2001c00309f9108e0018ad48843000ca2943ed80064a321f3c003257d0f960018b72877b000c434439180061e5a0d2c00303490d4e001877a8487000c3db422580061cea108c00310d5079638c87130c81078e34b8874833f3c14a0641998ebe4cda048d1ef22ed012e39284910b2625a4020807b25ea00fc87a93510d7e1aec66b80750c5a01ec9a88a7b21ba09440da9201035606c4a9088b7045d00fe9a88664806744148458f2905223caa004c4f1078500162c286e10ae9000e01980050b0a000c2d2800926220f9a004c211012200241218211001202441128211001215fc04883fb1a7e56442e7881510f242ac1298cfe8013001400187830065000e0018091081234440f18d3704a6067c67c8c7103320d4a002c09104a6001400483e7007e33dc67282b703c9002600483d900950a1e11781a3a456213a025c04b01210666381874e80130244004804b833e0fec63f8d450062078c2068d731ad211ac2f94009800600240258c111f1e2fea025c00903c6480c0488caf07f6012c64e400983c6024412580088097187440e40098122002466483fb0c3a20746604009812214fc12e800907f64ddc6a340098af6090430e95b4800b00cc2c9809104a600f4108863f0e7206640d1873105ce46549639389040e092c12b80091836308460483ed17f62ffc612837f000a00fc2cd87990fae21bc43c85770ba2187460b8bf7181a0a1c2de85f108b2034c018944506b203fa01fc033007e0242004c3bd012200cc01e93890b26094c29f85410096111c1f2839107ce0dfc69a96110c461084069842910861df40048c8f05623252004c0910066092c01e92c7040e01242cd8009267e32f2210c091081234621f3c2110122102468d43e580960ef4108803308b20f646ae837f1aa1012e02583bd833e07941ec8c7e83cb0794048404b8122095c025839100120244019824b007a4e241088d1b193232f41bf8a671a321f1c4209580872302442048d20809700a404883d91ae617cc025421187220f941f3821107ae3082108c211012200cc01e8229258d084610883e50122094c1de8c05056e30221f6c091006600f49c4824b04ae2fec5ff824118490f9e1ea839087cb024462d839100060ef460883d523ca34ca1dec3d70723000c0488391012200241de8c5b18190ef6048825322f6084409683bd284a4c6a1dec24b01210846048821103cb067c0f24391881234421a9c40d1a5d08460018091033e31c462d819f07ae2fda104c585297d067e01d8090800708240cf800304220f2c6ae4225881e3582108c3c90413067c00180091a420f3c68d419f800600240cf8d1b0422209440b8224833f02441fd81e30006067c40c882707923584ac88d3e833f16d400183cd14b20f240cf40038066000c31782090d7e11dc971420981220824207800906a508261de8009041234542cf839084130f941de83cb1a8a5644412881714b208221f2c3e507960f3461043e58012)))) (q (q (ReplayFast.packedGroup 6 0x1dae27292aa8e9f181c49e47438d0a1704350473b8e8a482446882e08e731d942e0869712dd17ee3af85fb0c811cd62df886c8e6319048d187dd0da11c7e34288f28e3b3e9c7ff47198b6e2302311c6e12a91167e26a8932865b1b7c1478351065916666d28f0707b23cb21ccc64929790b2e0a28876807353f48bf84010596123c10583990072139c9e49133236e41b21ccc4e721f90b2e60c83990da6100424c820b0426349483790f905960ab47da42cb98320e64369859107ea101c3b286d511ea0b2c20094eb0932082c109812f047e4c6a1ccc399141e188a1ccc039080e306420086230932125434d920300aa120c00c8bb300f2081c2cc801b234a0a748a78741073235d22ccd05b20ba416482f85990c3a167a311c0390c46013c03a462380f245fc105906d240609bc3a586228e2b48cc9c747118b0a170a380c631021219a237bc49525a508062c88200821b037c317810c8ddb164cab346d78d7e104409092f68c771624a5f46398c7218ec7f682ad26d518ee15882b72a1a3eb231cc07704260aaca868ed88bef01ec9d1807689f3199431444498e7e1d143a58bd50e850ebe15c82b701ad033e9f284df018900ae0158ded23ca033c8139025005637b49018f4b0b36073c01b86d700ea01547f983f50416101480792d72b4e408c81484272031033e203840f08160fe47fb8e752046403c01780cf0dda09347bf8d5b0ba6469a067c02b240637b2015c0cf04964b5431c90271efe17442249025050a356c27c8ff70afe00ac067880726ee1f4c438840d102221e481183af0a1217da31cc40f019d13e620480cf8892409406790271cea009c031824d14263dfc1428f4b25d60fe43c3951b201d033e73a8063142618ec80286f71fee1c047bf82491fd2009c06793250002403c0b583f72045033e2bf839d089240942d2802700c61b5c3c387890f221e0440983af0c72081c10f81d51e96073c0248071019e1dac042900f01e313e48eb40cf888e033c078810b00ed1c060138449204a4bac3c38871050a0aa47a546f7889240940318a131cea009c31c821f1e961bdc1248d5f1efd1bde3808fe88c771bdc7bf82491fd239d40138449204a18ec380ce75080a01141fa902325ca403c0b585cf191a1e1c3c88815110608e441f9019090240a237bc0631cea112481285d1010618e4103821f009a3d2a31dc3cd1fed112631d90270aee0f642248ff7201e102434c8e748c7717ac31d91568ddb05ac12a8fe888930f64224468b8902100231dc407204d18e68c78ded1fee1b5c1e683d9200a5184812441f9ff2107c7fa45f995fa35d22dece8d27460a0c51c417982f205fc0dd451b89ca24ea144c51b051113f6a3b807b042513de2fc872289e71d6c3ab8bee8953139c957447594ee0a2c175445ba8da47144b385d487970a8431c82a4867f190419b874285f3006c8df42f5805a00a46c2423385ea0be4119430ba48642820aec15d04050bc60d8928e852319f489684f7171e4382119c9cd140a0bc44f7420b880e00e403b820b01a210142e492d12662102422383f518320a44016823300721724185900f1832404cad483cf20010c2e03b802d18324cc42e7830b20564bc443c888110e21f043c79203191a3d34279926704923e02185c5cf005a059c76d830b01a613f2185d2f120390a4673b8e711cf639cc73a8e790b9e13b497888791816129c25493391cdd08ce73d9015203e40b40698290841718fc1fa8409080e034403b8233080a082c15a8faf01d218ec8c7855f054a08749f84233880a0344204840700ee082c2be82332022173c60c929720560c2c30e92f110f61dc4901809f28ce3d32119c23318324a5c901901313ca027c7a4861d0b36167a119c6fd0afa4464440887f10f61e3c44287710466059c0168c8c84671bf42be8c19252e39e473a861d26da08ca105c077041639cc80f901b18ee31b4806420b80ee034c22d820b205a39ec80a831b805a0a460b384fc841701dc60c820b2056404430e920310ca3d32105c57d0c4a1bf41058e712232245c622420b8dfa15f422d80d3005a059cb0782bd0416254c7f282491ef9082e3c38879191a233c30e901281a303446fa8077080a40bc2039033081230641fa8e7d2062405c01681670b9e32343c8888325e10346202902f00ee102473e849f080a101c204840107ea405c03b902f1cfa059c81985cf088e00a43c3878d102a1e6c11c902108ea40a409680ff01a2083c0c883d12646402a03bc20b00ee101476f4077841601dc2058eec80ef082c03b840d1c9101de2f5831b00ee0a443458d9880ef0c6c77583d91b3201dc1e58ee0863747946cc82918416141c1eb94c284170a447248ee904160cfc77683f51dc602142e785bd183210046cc89bb0f0e1e4440a88830472224c18d8ee48b7b0fd47718eed1dd616f42bb8d990d33009c79b433f880e082e76f8699067e36641ec8eeb050a0a447248699067e36641fc8ee3010a26ec3c387c110e2082a34ccedf052239243768eeb0d3236640638d990b123bb476f8ee9079a0f5c7708ee70b4a1044add80d7222e171c2e184e30dfa066450c46998d321bb61488e490b6a0f646cc868b00f10a4620786ed08123b7c7748eed07f63b8c37b82910b9e3b7c2bf911921561bf476e869f01ad0a46440881123ca3664a6c8853079a) (ReplayFast.packedGroup 6 0xe6e592839b1642051c1978b0d1ec229321cdc52b13960a2458e8b13073653cc1db80c700f238721cdcb1305122c744e5843b14990cbe8bd8a4d06be2c0c1b68b25139606fc07a83fd065e132c27384e50f6e2c5c58e850f1116533a197c36d07fa03d41af8b03164a07344e581bf1222141caca832f07362bea1fec0f5164a272c0df815f027e49bc34a87530c9248c48e68b2105122c721c4c323005507e6008801903f223ca16dcfe305b657421aed0ed168209dc4fb432581a613b44a989d685f31b042f242cda0de13c2123d291047a145211bc6d3027d08d67cc8ac082d30f041e1856b05f102e62d28cbe810f168c65f407d80fa011420085c9090e4a5c2478eb11d523a7c72880871d5e15f437e82bd1d0a092472f892b07ea3a6a043c07d0802123c72880450b921fa4758407d80fa39e46e684010b2a01f473c935923aa01140db80870ade0faca79809d077e10b2043ceaf0b2a01f473c935907ea3a6c2028ea9036e10048ea8e59039e08d41fe8e9f010e3ac49a58426810f165403e8e7926b206dc7518d8f07a2100420283f507fa3a7c0438e67231e18c41e1801b054a0c541888d74810f16542028ea907ea3a6c2768401088e01f473c93591b1e475472c8049039e463c1038c51046e4d7c421883d07820f0c3be87f9104e15a42cb8019243232440f381e9084e02e40438e5f245e0b347588249048e20dc96b8e85064a090c728870302d20e241ae43fd8902120c2af93f4846f3d6c9a942359d5e165403e8e7926b20fd474d85cf080a3aa40db8401088e129c11a873f0e8a1d2c3418687230a12f42f48e9f049213b474287271816198c43c883f1d6108d62ca804500fa39e49ac8d8f080a1004217939b1d464c6c09684df1ca2471449d810480fb100424a8eb109024b5c72883fd231e14f46c7821d1cb20b9c2ca8045040e0adc15680391cce095412486310a2639547578e5f0ba2097403e87cd0f864cbc99c8e9680fb08dc11a807d064a1c7c20144958802111c1fe8ea30a7a363c34e82b90072095412482bb1d5e397c728857d092a120c7548e9f0dfa189444643fd8a7a363c96c83fd1d611fa612a82bd1d0914f602284010a7a3a8c24785c91ca20aec758453d80c6463c173822f1f1e14f21fec2bb055e39441fe8e6686df0dbc0088b6e8faf36a40638e508bb3176454641879866061a3eaca2f00d11f4e183813e8fa31f445858b21050627223e8c2891612271c1418b1c8f731744978824110f10ef6a9e8078864322641de40998132297217bc2f7064200aa2f9c5f314ed1ec61c686508de70924acb46d787522492364c6c91f6e0af410746c98562338a353d173013d1a8e3e4909685970d3c16546338de6368a306c35b0d4d178e00891b6831700440c540a58d0202922ecc3af176913ce3ae84f2891b123436b444d88fe1132294c1c50a51038e23b80e2821b1214086428989c20a2225fc633097d12b62f185748893474ca5443b3895a1292073c6cb01cd0bf60af82fc81170104045414d829a57621d0c58512c50b56173925685231d7cb0941b78a7a27d20b8ce231f7d038e0da80e280a701e49d8814326a2283c029896523664bd4248805520de00d40b891e5049a57740db85d91c1a1dbc87e9427238a06041a893810df506de1e58449276d05c624783b282df06a40da87f2827f4f9408bd17b01972bf4033c2e70196019ca03816f1646272c3db81c3022e04fc9a8907301f61d4c324918109ae2a120b7c16f027e032c0338947280e132c1738171139a4a7c951879f105e0db434a84e1163e50dc58a4171819616dc033416f871e487209fc0cb027e019a065c38d071e05bc1b581710196141c2a64171949e03d454f40cb82de0dac09f95c706da0d7c1a3807905ce0a440db898d14a228b452180c701961a8c0b841b781ea4a8209fd5c7128e03d409f416f86da0dac9fb8694827f16dc527411789be0b9c03385b7139619c43d3889f06da41cc3a9811709c206dc58e406780f2172c033811702de111c1d0807906d60db426582e705aa38f41298255231e1ec46c78e431c22096c5fc802f26e24cac51f8af302ce187c09f42d5863e01e48c491551c8a36a415a87b11bba097416a8dbe80cf01e42e586c9013e37348c78f8f1b92172c03c86c9013e18341248f8f231e094c036861b15be4f6443880670f0e4baa364c7b90d921eda3dcd29f00d61edc17389c3110e271c27081168d931b243058a468d93293c173811709c2292c463889f109a20d40d08a468c1b096c36487b7147e1b243db860d00d627341af836d022e26fc4e78ab109c2271a3dbd1f114991b2613a827300de267a0b7c5cb00f2045c223825304aa09248c787b11b1e390c6e78e1104ea544a08bc36b00f60db4332854502de46044a380fd052e1a5408b864d2a0905be2a285cb06da19941b586c90d2a30cc0b795c28d930dac03d86c904a60954124918f1e16394408b8f331e724dc47654291863e0e341c785cb1c6e4fdc53f829127351ec612982550492463c6c78e431b9e4fe4708479b8076084a0f1c7451192498429b81e286030bfc1808a928f3344ec42747978056119403b447d88fa5382367d4790d9d1e360e381c314e91e2651d82ff159d1e0e9158e408f0326fc57f828316051dee17b86208ef306d47474775929a22a23b6c7e91bb9)) (q (ReplayFast.packedGroup 6 0x94690085bf05f20434afb86ad0d7200ec02092d7015e0bec0158259072a1cc4128897d2a5a234c155834c883f4d44958807a882302bc17c80248807100c9c993512675100e2b688bb07364d448d2405d82f20174a28439ba7264be40f3431b85f602bc18d43958b7e1ab435c82fb015e1f6c1ff437186d60e5218dc00700560566096807681d7194c47286a081ab010432840af8636161435f85490e4655e40ac84110b4e530466180d5091a14ec47688a9036206d411d91ff1226100c38780eb015e228a19ac41f00ed0c6e2c286bf2af2056420885a3298208a494941e7a9b643f20acc31b0d7e55e4661815901620b6c489906d0452079c98d4159aaf2056419a86bf19a2123417c841307e617f484b4159aaf20cd406a848d05f20564054841326921a7c12c431b8d7e4bfc84b41e781ea01da0e8cbf91b89001e0e8831b000e079c6c1840b1be64fec2c285a50b8637941428db106e24ef45bc801b0a3a11f21b8c02f10da1f742238dc510a61f2c1544007863607440038df305f200942e5400783a2079c2f58006863707440f386bf082233442e5856b0b420be44a080071be5074620283f51bde37a44c181d0800f001c20941e7a9ea37940f382f91be6094c01d8de329b2214c406887d081a37bc38193dd07f637a20f3cde503ce00ac22e840d1bdd079e223960283a300ac96b840900ee360c23092d700ee1004078c481059637aa003cd8307ea37942bf858507ee37bc0e885e701260dc49ef88091072001c2d391d70c5e18c46f58dd3250613ac9df839a800f0fd46f2857f1b060fdc6f7837127be204c3c881d106363ddc00380011b620fd46f2857f07ee37bc1b893df101a21f440487c103a216140f380f127f5079e35f84110b96165c10381e704f617d437c909686e311442358deb021a01da18dcd8302d609246f141d187f6360c017857f1b8a174414281d11b610b2e069831a84f3448413891210a1600ac3af83710e9e0b2c8f293ff0e6a4ef445e807709f217dc13c87d485971b4449a867f23ca00ac9ff92df09e20b2c03482790bed142e3a7912104e216fc1b882db28da03f47dc807b0e861a149db93bd2b1611b227ed52506f6037c01944f18036111c45e8d1e89df43f49fd42df86ce4972001c67915fa45ec18b800309de2712001c313062e0b9c1c28a7309de0d7c0014277a4d61b4449785fb23a5066e0cd92ff05bd066e16f82770142064c0cd42df84ee4dca168c7530b764d5a13bc277174e0b4497f8be085a30b2c37c819a859709dca598ba684ef13c413b419b83360b7c332807b1472035a13bc2cb17be09dc40087a3150228540cd8a390ce10b2e0cd82d117c213e4540819b15ae0c5403d8a3916e20d54165821306ce2e2a168c19b15ae50cc40087a31502285403582d1062a2dc4089870c85a3066c27c42778eb6066ca748ad683372a0433c8ba705a2028450a806b26a22f843ab81c706ae3ea417f88010ffa1e8c3f88ae304ee2f64034851b17be51a4433870516e2066c98788f7051a140c9538b8a89f301ec51c807689e30bfc54042d184fa2852165c14505fe07041aa8113051e0b441c5872d0e5e1fd416544ef8326058225ec0130acd12d63048038894f12d40b444958df213e221dc35b09dd10be2c394be885b1b9c37289051f21108603d8e8d00ed0ff60e6915c873f0e7c037806d13310e7e4e2806b14910e6e00286b90e21009620591c1004a17fc30288f50eca244436a81ab129a0b921c4c76d079a0f647e442f984aa0be2197c27b0fa90c267dc93fa85f3181c84b86b90b7e1ab42eb89050d7e0be42c28b89049a466449d864500f61824134c5bd042503c62d280f0844309ac13487412be508360c888bf27e250620b9d359191615841104141874e243207bc113084102864e58173162e29340e180f701f6083457d90df027e1d94050834706b60d5c54e91f7161902860508b0d065e2a7429980a1161a050407b8173162e0cbc54e864f0df24e6c67880790f6e0dac703414181ee29340b98b17041a2bec176832f153a272c0e180fb21be04fc3b280770282472c58187bd051e1edc6e940a181ee29340b980a1162d08360b98b17149a03dc1068309161a028617f864f01f602847d44309839a457c1978a9d06d605cc5268b1701f603dc32786f90cca035c8e5820d0f6e381a106c0f706b60d4454e88ff160503de0b98a4d162e136c592817326a201ec5268b17153a03dc1068b0d05fe01dc303830906ce01e43b083890a162c8449b87b7263e36921c4cb2526a22a745818145041a293458682ff06120d1c56c87af0f461edc9514309841a2c345929351153a29340b9835509f908365929351065e2a720b9c39b25fe29340b98b1d09c2083409f830909be0e22106c39b02e62c742708ceb035204849a886830cb6547cae5839f013646f20b9c39b02e61edc5269351153a048497f8507094e0ff409f84e70c0e08321fecb0d06aa24c21cdc39b161a073491d8116873705cc592838507362a7428687d10eae0e6c54e8a4d022a1354a5b439b870a2c4c4e592ad149a04fc18484df29062c74270838882e710b454e832f13962c4c05b83fd0a56111c1cd86f90242181c94d80790f6e38fc0aa95c71c1e3e940b9442d8a564ab403c87b7022e0c241918dee87fb0ff454e832f04e10ff6956811704e1) (q (ReplayFast.packedGroup 6 0x40f423580970a0e104c7988bf91f12179c04986fd0a2e13ac1f9402780a6025c01a8fed1b9a419c01c8e03080a4184013818f2bc6034c83487290dfa031c4dc40d3806a3fb46e68053080a41841fa904f004e084c03290550902080474986c30d7a1c9c8d88015247d019622a82ca804f0fd4827840520c2014c01c8e03004e00d47f68dcd20ce031c11940539d0a0fec02984092079014e125840d0f3641847c480351fda3734833803108d6214c406887d101221c42bf904f0bca201c834825d27163d5201ac05301a62f6c01a8213057641a4029903d0b260ab47db80d320b604bc03285eb05ce00dc9c181771d0a09640be83f70126179c798941b230e17a20bec1771d0a014c81e803504260aec8349383013e3d54032803101a6416c2328853101a21f44098791101220543e085eb209e104c04283e926664f7499285072432187c13d86dd0e124cbca5688b082ef014c81e803504260aec83493831eaa019401880d320b61194429880910e20fec125904f26fe3e22069c54520c20194029903d006a084c23580d31e62063c74282bb20d205dc8c3905508ee28d20bbc03504260aec834859300ca17ac06980530a8a104c81e8e8520c211ac7988bf91f12179c1568fb705ce04ac7018037240641bc2cc90f881a71034830806500a640f401a8213006211ac4298809102a0fec82780970b0241a41258f891242324482a84eb08ee2e3c1568fb680cb014c032905b2a6a52645c0406585ce419c20580350426103c798818f00a640f4830846b1d0a0fe4827917f064a432c82a84770bfa41a2029c035042600e4701812b0052101c833840908023a1420283f529924184798904f11ce23a44c585cf00ca014c82a848120d21ca437e8a3c80a702140699289047100d6173803502ee014c8338e0300763a14013822f018e05f48308233209e0fd4801423380763a142e79325093a1e4482a8883021a224c834417d82fa101481e417d875a400a029c177006a380c173822f00a600ec7428407207a0fe4827808513761e4440983cd0372412483491ef049a0d8c3cc4177806a0b9c3ec9201006a0b9c11b8fd700420b9c900823700763a1499e80351c06031c01d825900820b9c57e8271047612e411e88c3281a0a4c1194035806a050a029c40b20c100d601a817d02ee1a94507403585ce01e401a803924060a7412388d500a643d4166841303ae179ca1c859909223ee48f590fc848f0b9c03c829d24064d4401c903d006a416c1238593021a41541cd844b296218047dc946d092e2462300c03516f5091e17386d30d3647140eb824721f917f615d82128bf7581c20042378d3608da2f4c19120a91606742803b04261604898880d10fa179620683fb081e4184827931320cd177615e90308bb7445c98b83348baf00f484d45b98b22144a29ad27b0a690dbe10d836e8acf43742b345a78bb61774a6d45238a46543c1ec95ee8b3344cca0d45979b9a08ba1e3c01b023e0f1a2b6c23b257628722b4c1d503ae07b4123455d828a06922a7c0f5069e0f9229ec56b0b4e4d0a28ac3730c12084a285ca5701ea2a92271c5a52b76138c2e144f18066058225fc3672bb512d69918c96895f3e3c31041d19be637940e88d82893b173c4f19324891b16dc2dc813e88fb29fc01544718c3a4b82233c5870b85118630e80a088bb0104782444fa2f61822220d52713810b3601d82cd04b110fe30481ff13d110a62bb8698883f43f401544038ff63ab21a0c373096907ee223804100f643740e5856682d3010408580d91da2139467e40e381f6111c13881690302038c8e2800f20da116c03b8dcd063a07ec16f835c83f74d4407282db01f60d3c10981e50d1e558408a94af07ca53c2071c4470682038c0fd938512f50d060b481810c0e03ec138812105be2444321835d0352136c45f8ed7051e3b2418a8c3c83f705a40c0860701f609c405786c30d5e01dc7dc93b7024213941a081f50d9e47bc8b090e92722104a0b4c4470802111c07d86f90c9e035c26d81fb0a8205a20fdce5d19e20bec2cc930128c505a607d864f01ae111c24a80771f7230f4720878303522444057920321d1038e20184412ac21074a36931b02d24d4407182db0cda12fc25782e71a1105a6768896728da0604327854f01ad038e768896704e210f43b08641001e038c283860702424e64057931702d241bc87440e3a6a20394768841d0996259ca36931b09ca5584220811503f604e41738fb9187a06a40da80e3087e36b412a85d883f74d4416d82710f3e1e8442387ad108a18040fd84711d920d7431f831506ce1762201ced112ce1394836845b06fe01da1aec35d0df50e9e0158077089e119c81043a181f618a2184d46514920bfc58342778ebe09da174c3a70942000a128d0410aba083c15e8ed48147028c51982e91461028e17f82ed1565001600280af05f600ac2c28cd12982425c9a887c922420e840518ea103cf10a4183878881471614a608cd1212e0e8417d91210f92531c2e185a704120014057802b0812127412580a303cd001600285850b86169c05782fb0056425c890840321f9001617d80af0d5a107c90082f90d5a1ae401d80050bbe255c53d400584a2092490085bf021a4964afb86ad0d72010405782fb0b0a24149b4800512062bd4a9692d710c601ec11083710611) (ReplayFast.packedGroup 6 0x58e3d487ef13e2054c51589a30226500c0b189b912f228643d485cd09964fda0b1c361051e27ea0a9c2ef1455053eaf085d70aca54d20a5c0fd0425048e13088ec82174aa426940ffa74624fc10940f786ba06048e28d311d9103ce98d82db03021bc48e240eb956a2b9c0c18abe81a72f7454980f317c503261bb855c80eb0a0c559828115323f1c03a8ac501922b2441884d51465032634191351302139403185850b7e03ac334862f024501d61418ac505022a647e382e71b9a28cc035819715921394031807b158e16f426d94b5045a3692031c7650e1648ec0d588ed003a1704aa0405595fa0dca028d46311e20f241ea8f16809f177c1f94037a76241bc899803700ea01e4901804f0bc623ecaee874b0e821d1c125824d04922bf40a980510a8a152c39380550c1e139c55b866b0b7a145202ac03700ea013c47d906f24065774126874704921d049d891330bc6092c03c815300a2151439381d715fa015411580630a0a509c9df9281087d018e7eb820a80a34ec457e87410e9600dc03a805500a201e411594b1098e43f40158ff314fe04848a78340809f4ec401b807500aa01448999203009e018c38f951f15fa02d698d8fb92ac213540154063809e4ec457e956920da00aa027d3b115fa4ec401b807500a241bc901931b009e4d444a782db01ea01dc7dc836920d9013e9d880792636132c01b807500aa01448379133240606042a2854b0d4a013c7dc8ec900c647142738ab7125a10042ed946c80c734c4399835d029e0b6a027d31b009e014401b806327e20b741b483bd0f4a558483691c50cda25d408a87530c920394a22404b85b651b41ae80fd0b1901261ef925a806b43f46ba802a8017002c6fb8035080e381201ac081004e18742bb800b1bee02d46c2840507ea38046fd85cf229621e444088150f1e08e46fe890b0426477c17a8c8c80170eb404080211f1e02040138db30b3602d46c2800b1b9a381401a919b10161dc4024857b013e34b201ac00b009637fc01a82130e4a479ca848e06806b002c23780351c0d012607b80b50192034c024804100f6152c335404981a6380406480b51b0a002c6e68e052336203c42e86930426063c8ef80491c0e199437c95b081a702d46c2800b1b9a38148cd880d10fa020401383f71bf6173c97840c9816a36140058dcd1c0a466c40880c90916122423982131c0e37f4312800b1b9a381404080270af60e7415a8dd506de36cc0e7859b0f76173c06940c9816a36140058dcd1c0a466c407885d1c0203248f3837f0426381c37e95b08193380405a8d8500163734702919b101a21f404080271bfa0324703861d119d032670080b51b0a002c6e68e0523360b9c04080270c7e124410991df230e203443e88130f22202441c861d25e2226c2fa855b01921d4c26b8424801703fc04087d901ee002c1d680a109c245aa07fc00b088e02d46c2802f0102009c2bd861d1c0a09341fc8dc71bf6020c2e993df1012204c43891c68017002c07bc081075a2f6a025c44b08ca118c6fe8213021a381a005c5451bc6380407b8e07001611ac2288213021a37f2005cde3009603dc703911f016a361404080270af64f7c406887d10161dc440987910f3a378c07b8e07005e084c8ef82ad1eee32346ea800b1bf6150407f83f90df20c0c18384711c0903de1578dd52b2617f2069c3f71bf5012e06982132b263754025804126a2378c08580d9055e381c2c98f110ab244941b880708097034c10980410096381c22b84691bfa4dd4700404b81a6084c02080b5021a042c6fe80d908a23804205804b02f5034e05a80ed0a8a063a05ac40f1c0a00ec04080270496371c30e8213081a10247008df708d65544995408181a608a46f180f7015e381c2fe808101ee18ec6fc80d3198602bc70382291bc6087c6d982071fae00ec6fb8d85029602d43e3881103721514700414b858e0b2487f8dd481ef02046ff80f70296381c10492d70679052e07b8dff0102034c1148de30d3a0abc6ea80dd00821624a608cc3074643fc04591c481ef034c1148de3042603dc15d8e0681ef37fc0408209212e048419e408181a608a410f917b0b7e03dc0a58213046a4c6c040856f1c0e240c49d85bc829703dc06985bf045200ec0408e0705f2043496b86b90d5a09641a68b790e61020607b80d30b7e45ec1148de3043e36cc2c4863f24d624bc3b292af0e72515c33f856f1d920a7c04040f781a645ec1148de3043e02bc3598e070bfa01047eb8df709ce151497a9085266a052c03840d3a2e6084c2e580d3015e1b2c70382bb1bc5034e8c785890b8e16941a640818592375203fc3891f823ef41e98dd680e713448b24071898629cc1768b6680a70f6c01340498bd618fc37e872915b500d622c84651bfa0dfc6ff4027806a3fb49d8804920c2009c2a28bda809300d47f6802701a6084c02480732005012601a8fed1b9a419c029817720d21bf428387291eaa012404f8079139e031c7014049804e40f4029817720d206e4406887d10261e443c288090f82034c01a8fed1b9a419c0178d05040e089c70189bb018e0124449808100fe0004038855702c60f5c07b81e882ef034c10980351fda009c392919517b5034e0699069006a3fb46e6906700a6009c81e846b2336204c3c89195093e380a069c0351fda37348338053004e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40d580bd017e1efc2d780c511d6058476883a0829f04bc02d93510e36058c02b815501ce043c8c78dcd02ee0eac0be825902b609ac01d92b702e6053a0bec057231e043c097805b01ce4d4438d816302aa05dc0dc829f02e6027a0bbd27329ea4a14a64816082c7039c02d810f143a15b4142917481cf015c17d812f00b64d4438d810f231e373437691950b261efc073815502c60924a124163853e09620aac66f06a20d5c3c0828113e5039e11d836502b5016e097810f231e015c0b1805b05f602048ca87bf284a08ec17d919502f9020635882fb1b9a22ac10a865911ca09643a885f1047a08fc374925080b7043c02d808122ea0eac073875f23c60552073c10f01020eac8ba805b025e015c1b98249244609ac0d8836f2799020602d82490b1208da02dc16300b604bc087918f00ae373412c823f02ee1b1c84d8589002a0204aff8f970dca0b5c465841501ce0582040c05702c6463c0bb8dcd045a016c09782590476043c12f92850102058425088bf2bc20f5c128417780ae37340b18259047604bc08791751f2e00dc0be41638dda04bc02d810f231e1034048c4a509e1016eadc807902c64804087918f0f7e04bc1d5809119761d7c02d826a82c749cc02b412f821e463c02b9473025e0bec35a917b071a058c2d0818705d20104aec8e6923d21f140bb418782c604bc2d0805722f60e3417d86db28e6043c8c795b9030e05dc0f4800300661fac8de41e988562424252418782c6015c097917b071a043c4b5923b172605da0b1c057062604bc0b18177821e463c03c805722f60e340c9876728e6151c91d818708d9058e88085a5215904be02b83130ece01e4087918f0f7e4404330810f0ece01e48c787bf012242dc5bc862f0f7e4e6c0e6889c81231b348ba83ab0d060242087d18f00ae1b2c087807928e6064c273818700f604ba087c4e700ae01e436186cb231e058408793510e36193c7b99079284a08ec124829f06a21e02087c16100ae01e436186cb231e01ec08780a1046603f4097c29321d1043e04f8ce11ee60dbc292820880b708ec0be4057a31e05dc02d810f03d2195432e88e5099a04bc3b38d2900ad04be0bb805b03d2195432e88e5099a01e408780c504ca0c0c17582ff01421a140fc89c102c6559c6bf80c7025e1f5c6ce83d51b4904be09782b71bfe0954a2a4265818a05dc02d81e90caa197447284cd00f2043c015826500ee04b46f283d51be10996900805a83d307a402d8265018a058407d828b00ee01ec97a93511cba0f12145c26503d205dc08782eb0d0a07e43b28d2509ca24e2132c1e9021e1d9c8ae81ab052652c469493ae83d305dc03c805b021e07a435786bb099a56f43098903231e4804132947b0326061c874426582ee016c0f486af0d7656f42668613018a240c0b080fb021e463c1324057a9621b5402b823f11e907a60878079231e1efa0bbc07900b6043c39e87470c5a05dc2b7826f035606d48ae81e9075215d42f985910c4107a60bb810f0e8e09bc0d891a3035625220bbc10f2346139c0bb81e900b5099603c90e8848f08cc05041e98c5a55220bec25f06e60a7a0bbc10f23461d1c3a2805b26a24484a3c86590cb64ea488f80c50b7a1854a4f807680b705dc08786d3122a3e4402d809f04d609bc11d81b506d20bac0f481b9049209347cb8b1080b705dc087805b05161c6c48a868503f2058c36980c50742139c0b0405b821e24547c8824702ee05f413282eb26a21c6c08786d304c245c4124824d0ac23f14101805b09162402132c10f1f2224540be804104ca05dc14e8249049a3e5c0a18609053f060c0dc429d84da47e42b0917084cb287411d809b288e055c06e834482fb043c48a8f9102fa08ec91181b123f20d142b0856b25860a920bec10f122a3e440be85d90492091e3b2805682fb0a84151801b264d05de08789151f221d9c1c9897702ab092402b410f850a043c3b3834a821f0a142b7810f02aa1d2c2d081770b0a4da448182eb02f701ec2de807682ef05540bd926a82ab0314087828504d609bc118823b036a0da42f9817d014205543c0823302ee153c141948e82f7043c0bd84e700f505ee4b5916f0b12005411b823b04920a9c2ec410f850a15b4062817b060629042f982d5021e091a0bdc28502f606ac91c826e82f70a142b6817b1c820da4123c1b512d61fca0bdc28502f648e4135417b80f2091c36282850ada09940bd878103d22bdc14784411ba5099649182650e99091e123828524d609ac13781b1035606d45c182eb00f200ac293918f27fd091e9a882850b0a25ac1728669036a23e42f980790636031211bc96b0ee908ce4d282831531082e83c820980fe080615a90e883d30284062828303d24d4438d835701421d7414184cb09ca139c4e394a102c107a627384208383031426580a104e204fc1918a770eb2070414187190e364d444d280f5296e207c03b8113138e4cec98789bc838329dc19180791772172c2208df083730284126918f0492009c30e903f006e065e1ec800a8307002c10c802682fb09c411d809f02f645bc00a896b054d05ee04f8079018a1a9c124831b0bb105de4d289c1137a05143ae81c107160a3c1944163808223bc00f819e82a728ac4d184df13e2058c0a98a2b1452228433a85b70d51058e5158347100a058c50385291345) (ReplayFast.packedGroup 6 0x7c471240758006020402b401780ae000c04380170996135403a80818b7e17042988e2480eb4d44001875f28be582403a8adc802f4d4416d801506ce01ac1a380031b5a020455d8acb01fe2acc051801717a103fe0aa80568103015c1418ae1157e0bfc0408ab50d0a0c5425484f8810315e400bca231171005600180151b9a14c4394401580ae000c3af842d2971000e32d8531002a02bc00b800325521cd402b4003802a020432986590d5a079447285310006196c9a8807b01c5020600a82fb15f9005632d84010cb2077c0ed86d90a62000c3af81e301fe005400b92a90e4e468c9c480e30102092c135401583c619640ef81db006e14c4329875f0d5e25cc00a87270b56165a00ac65b002a139421e40158e8e1d7c37586c30cb2078c29886530d5e25cc9a8865b000600dc0ef81db0db203fc0f480150e9a0cd411793a902ed07a61d1804a83c7196c9a8807b0cb2077c0ed86d9006e14c4001865303c6079447280e283c71a0c35786b1045e47bc3df41df83aa015a071c0e3263503fe9a8865b00f5000e32d80ff03be13343af86410d061a5c3a894570006130c09086ab1fe5000e07f875f03be1d44a2b865b00064d4403885f683bf196c00186530cb22394a3640ff8dd61c4c32d800326a203fc0ef807b04d103fe03d80fe83bf0d241aa8abc83b30ed4a798ec906ba55844a1922683271d2c0c941bd888e12520dac109250d016639e8058801306d4004400785f6001a0c5c01b0315023e6e6808e808f373402341b980ae4f92007c00f00b506c62b084d8834f0d640ef41979f1e0c620c9c73f03c506360f682d8830f0d1c0f540598e8e1cea004c059001105f62b28251032e009a0aac3150ad103760d384fe81ab060432491c4810f021c0128dcd0b1e095c12a80370816152c06a81552b260374020917109ce4694097863b031905561268dcd04aa035410686070816101c8bf82570b1e49040aa948d190e09a20aac02509ce57f206ac2851f1e0fe4012840b080e373412a917f006e093412b858f0c424c74ac980dd22e2139c8d290fd03e65162043cdcd15fa021c01285490a96101c01b858f1b9a035491d84e504aa093430385ff02aa3d8c72e83c102ef01fc155802082c716f48744155806e37340aa40d5810e0fe4203803704ae163c6e6824d0bfe03540aac621284a055206aca7721fa07548604087804a152c205803704ae163c6e680af050a2bf404384e709c6330c12a919d0b1e093430388a901e6026caec80c101a9021e6e68afd02c60a1404382551986172c31d8025015e00dc27482570b1e093430381d51152063471980f282c70a14012803709ca56ec02b8255004a02bc12b8dcd03aa063403d85d881730e94a1c9252816b4bd4956809a804b058c8f282570b06005c0128dcd080e0954142917b0bb201042d380b5017213ba05ac1630b0637340128257050a005c12a85d90082169c12689ff22f6260405a416382ee00940b181559b9a016c126815482c700dc0b14177806e0934a128163880e1efa00bc6070b16005c3318cc3080e199438591fb0782029601b87be802f005c2038410802f37348d194b10eca0294370801682b709b40d5923a804b056c0128dcd1a4a05dc4fc816282ef056c0bb863102c505de3b08dcd006e056c0128d2515fa163c6e6860304aa09343468015054e1bac8dc83810b5606bc8e840158d1a005400f81db03ea23ca0adc1911b9a2bf42c7824d04aa05dc2b586310c6a4abc65f817d05420f2c84f81a7035e06c426280d502b505f6957819115fa005400f80dd23d2056e87e815a82ef095412681911b9a2bf42c782a50546431400a801f0e8a076c8f4837d0b5a00d20adc6d3074e581c0ad41739b9a2bf20b1d1c11b9a0094692840707f2102c31e855f09360dec0ad40259b9a058c34292af05f200920b1d1c102c5050653f807b028200aa0b1c0b9123a172c17c8cc31b9a101c1fc840b09fa157c24d815b921a11f20aac1a3025d053e0c0931b08760b6a012c4070049033e06782f6827b258417f9064825f00dc117411f8c3a009a087c0c71cf1039e471829b03b2491205fc4df005502ce02b85ca80b7016c05940bd93421be403d86650742285a048c07b1d1a125202dc05b068e09c41b5836d06be04f404880bd134e09d44da40bd80ae50ac3a98649060a02f413a89f70dbe05144cf923101ea06f494c8a21239a066c1448a1a817b274c36f8145131e1d4c324923101ea06f494c89db239a01a414489d88123015ca158753050209cc5b581bf168218440cd8a5b24620b44033cb5f05122d7202dc05704e2019c57e827080af015c1388afd00ae09c40c99491012203d4173831315d2016c31f80bd068e0db41af813d21722baa05ec057016745ec138405b80ae09c402d917b00ae09c4a39807b0082041408f819329220c4c574811305ce02440de838d06be035457580b3051e153c0a28379138d016e02b8271032652441898ae91b9a024405e836d06be016c09e8aeb2b2a141c9cd40bd80ae09c40c99491012203d421d8213027a0d3c25f8aea8123015c1388193014251cc54a405b80ae09c40c9949106da04f41d084e70005015e073812f00b6043c8c78057017a49cc04893510e3603141d0853902c102f60a7824904a604bc02b80e700b64d4438d810f231e0eac135826d02e6)) (q (ReplayFast.packedGroup 6 0x2c410a80890076084c115800b0052087c103844707f610347c3814f1ea6052c10e8f831ea240dca259034843b3e1c2bf88532376252c40483cd04f621c482188071f09052e109800b005208d49b2812b015e3f140a5414f8b4a5094784814e8113009c097821d00164ad430e857707b23e0c1fd9149206e21e4044887127ae0f4c12d84b5206908562048031049600f4129909b0436089c10a800b004e011c1ec8f830f723d4210ac253007a00c40eb80b1043605820fccf1f1d7e3c64a258ecc82c345ec21f404787b2011a07fcb8713f60a0c5cc40e7876a12c2018d18f00b61bb4025824b007a094c01d80312ace1584073840d0945039e07488bf03225774470824501cd00c60b0824b0dda012c223825304ae00eca7a820f01ae094436482b1006241ac07f8f8c82c3094c8bd81b90c921c6a0a5c57f2282214a025c0b10296164c125803d04a600ec0fc8213042a00540b086670c5e18c411693891796012a116d56f0b7908560a5803d258e052c129803b03f2084c33286450b7907e60a5803d04a607e4963866523b6191430441f9829600f496382530496052c0b08015007607e4025c00f00961d8c29a41f984ae094c00a824b0076085420692a8833b1d84b0a4161802a164c0fc414b849600f41298257007602c40b081d7033a08cc11686450b7a052c1098515031610fc2818157043e3e441a1422d846600ec129824b0162058401e822d031605d410a85bd0e8e14540ab8b8c845b00ec11642338076095c129824b01620584aff8015042a08b68bd845a842b05d413585bd043607b487e8076833b067400a819d2bfe08540ba826b0b7a243410d8076842b45eca36419dab86066c0ce817500d209ec4d7843b143106762de819d042505d62f7821b29d90586058803b02ea06e40b0864d01ae03f41238215159a09f44da4215850209fc4d6420d85b651b42f091c4829727a40a582da84130a0c50c41f9a332199a0f5c01913d507a62a1907883c7000c77740f181e238d20b6c4912a5103c60b680f12161077e4e0806f1329076ea95912c83a7509402d41d1a2021dea032d06320a23a1c0329056839f0c7420f417f84924e1a0bbc09707b600aa0b6c3db079e38720b2ce2700ca38ba078ce3d07a24342064c17f0acd030e03c802e811b0234af34097806e00be0178de5298a001e0178de502ee030c03b802f1bca05b46f480071bd601940b24007805e379404b81cf1bea001c6f880c91b62101407841cf82da37a40618077005a17ac0178de50afa3cec00584051bde438c0b3960f04923712061c02f1bca030c0178de5080a37bc01d8d830b9e073c6fa81d11ba6564c2418deb1362224a0e8c02f1bca16542028def1fae00ac0e78df508be173c01d8d832b4e37ac7ad8238839f00bc96b8de482ef10246c1416d805e0fd46f24165880a37ba017c02f010e37ca017c02f02da37d2017c1651bde11a4017416d875a001c25781de805f078c6c1802f02ca37bc429880f10ba0eb40e885eb21c60924005816b0a3105960b2803b07ee37a42e7817703a605941d68d8303a205b48cd8df5101a21f441f81ce82db125c0b681de82ef05dc0e9c1650afe0e7423f80df03c6360c0ed8df503d2118c1fb802b1bd2173cac993051ba6002c0e986270dfe444c89c83b9094e379a0f4c1e303b637d46c18165233620341fb887d1bd2173c41f844d0015078e01d816483b704340b241779bd6112c2a2802a82cb0eb40bb81d102ca073e124800a82ef0eb40f1416583d201dc6f2857f1b06076c8cd8165101a3ddc43e8085039e37a4554817683d307a46fa81df800e077a0f4c1e50016078c12481d083cb0af403b41e380ee078c0ef80071bea0af4129800a83c73794a6c8077081a094c6f7800b08d6073c381913e83bf37c404f822f08c1076e0768de508d61e5c2a28dee83a3360c6e285d103a237d40038df103b64f644388c9a83b737946c18dc5005e15fc0ed878710f24bac13d914883b737146c1887103a237d400384af055236c20e8cd831b8a37949b88def03be01dc0e88dc51bca360c04185d103b6466a0efcd831b8a020c2e88de508de44c40edd51523222024438827b27b1074631f84471da6564c2268dd30566002a0b6c16d039f18741428df082db05b40cd417787ee37ba0b6ced3000e12ba07fc61d265503c62c98d831bde17ac2da810d0c5e01dc0b380f11bca11ac0e8841323ae16c431040f19b06043403b8167005a15dc30e8f45018503262008405088e360c06480770b36073c2bb8def07ea37a407f80f11be903fe6f78167005a17ac8718f3b084e0ad4b07800b1bd6374c1998dc48193166c0e784051bde100424c84831bea37ac21380c387ea37a201cc039001639ac21483f51fc9020627a80c880eb16fc34086d48067136cae2401781fe02046e6801700061d7c6d68033115e4fb429681a923a61c8436686e700ea0484222403382424d4403d8003018614c401940ff8102373400b935100061d7c27284e71b5a01ec0908531194a22d44bd80c394e60a0c0cd40818a62000c02b8087033101d63af85891195005e00b806b26a24b2c00a834700060d9c03a835d01ea0ddc0a280811302558426a8115026e1e7c3d083530f5a030c0b6408180ae0b9c18a83e502263b2203ac08700ae000c03a896d29e6000c0eb85310892) (q (ReplayFast.packedGroup 6 0x46002935100f6042c09080050ec20044001827709ca0462008d2ff00b243f40858121002200143b093f109d204640848e9482174bfc02c8005121a000c0cc830880b300149a892ff02f50046008805903324bfc08581f1000a4d4403d845a80b3044402c80770ec200149a883fd0b79016602c876107fa000c87e401180b200143b091010262000c38987c90eee07f4008923f25fe1dea098c76107fa01643b087210dd636b409081310b9601e40e841318ec24d4413b91f30a96057202cc0050ec201640d481250a9a13a4001829123e64e642c4813082171d840eb8e1a80b3042c17081090ec21c8402c80051b5a2e3c09b92ff00f20484170810912f60e7c184802e826f042c1708109000a36b45c793510332048497f930b09d20502094c5bb0079042e8e985930215044600289888217474c3428689000a199a067c3d71ff5001609092ff0222000c01b810b000a033c270812923de188487e8a7703da41b2094c12f013e0702067c7bf1f1e4c8c09780ce800b044400192ff2536181c32b8761015e1f24002871103260a140d895688217044429680372536181c09092ff00061d849a88323063a04a401882fb0cbe195c00187bf08ee042c0f6800f0319042e29190e90216008c0ea810904922b7c5e5816705b504a67c7812909c2076a094d3c5032d04463b081210222007c303802315a104460908129010e0442094c1210ec24d4430394cb2bb22b4208cc721087a25ea088c52d0ec236b49f6810389461bd41d940ff82ae0d1207cd3cd02ae0dca077d1c50ad243f206cc5f927aa00aa066c36706be035205cc223040502ae3df817101e2242c22f845311b1012683985bb2a0900fe33c93510e36060402480cd099603bc0e2803f0a5e4ab42708bbd09e60c34054834706ca54ec07f88010ffa21243f880ab01620bc405c817901da044205cd2ad177a14bc0c0871b0396154448f818b0462158c90d945d17cd02ae9a881d50e3502a6043852f0396498c05483a30022010405540a98a5e072c3a58741016251fc0a69281009e42ea01fc0cd26a20604024871b015200fc06c80b1017103be5488283134502e60e581d50492062c2a2891e807f033401f9351009203bc0c0871b004603e476890dd010e1394a7981d708024df41248413086209ac0f882851c32133405c40f98082072c299866a807f4d4402480ef019a132c0c08bbd01f2010401f830124fe19340d6820f01fe0a3c1a481030ce604641418b7d261e2faa08cc9f1261e287a081c55325f607144d140f9a6a219949a88bbd009203bc05485d481df08240cd40d381624902066c04926a2033406980ef06ca03fc49d834706022ef418e84f302a600ac03b82830f1a2a445be838b02520a3c95e40ef83021c6c0e580d9015214bc8a780ab24c61d0400883a281b3060438d8213070e0d2403b850301fd034e066804926a2060438d80410a664aac9328301063a1cfc3a0802b0746040406f897d01a503369a881810e3607b4299804c815302a414189a301f62862054ca9101f6066a026c3eb24ca1cfc3a08b8504d609bc3bc845d1f26093c3d54049a6a2060438d8bbb14f2281c47f8ba500922db40f6804d12762ef42b881db176101369a881810e3601245b681ed07d602c429981cb009a05442a8804111b611e40dd910305e21d1499a404da6a206040248b6d0996281c5dd8ba50c1623fc07f837712b6257453c815f176e052402681151762138428d8419261e2eac01f80a8809b01ac05b81c302320e441a9824307c61e8c3c9883708360eec09b80cd01de03e43b94049a6a2281c5dd8ba5016e182c47f80ff06ee02c42998a7903861c6c103811301b2040c0248bb70dc6052408c81a507da0f841f187f7106e106c026828f06610126265935114f2044c5038bbb016e182c0e1855101da0104176847902725344024879e820724ec3ca8bbc81b329e40898a07177602dc30588ff01fe02c40e180d9176e154407682ed051e0b3c3f687a7106a04e409a83d10835036653c811311fe03fc1bb8533140e070c0e58149034a0e443f6884905a62ef495689110a362eac2658521176102a60549593130902a6173935103021c6c5de831d0c9a07b45d58ba50a5e4d4453c8a070386060405882f104de01ac4288741032a2ec2044ca3901ae06f49b78bee80970cbc746403d891a0282018c03d276200c439282fb00f612643df403d806200f4392810d00f6010408280d90096026c1e1404ba81654dc8c6403d8062026c01e8497000604342c9804100621c941e1912d00962374ac4831c809757641df403d80f600c60188103090a125c24c93510e4a0bec9d893890b264ab40e5939b23f60c74644912d035e1f143df4031a6a21c9449d86648047008c1298257009614dc954803d290e4b1c32b8593015200549a8824b07f600c404481f703ea086c0f88c4b036a55bc1ae82db21fa3b241a78a868113521c2c986570a6e4aa40189261002a09ac8bd80890b4a426c05788f3061600d2044c5b301124a6c8368d751b96065c0ec408989c20efa018c8dd14d9008e125803d04a600c405480b10112052c0eb8175031610fc304802303e207820a5c0890162094c8bd89e88113085405884090062075c125825304ae00ec044822b0016052c81f814f2095052e129803104ae092c02581d70812) (ReplayFast.packedGroup 6 0x1fc18282ef060e00740418b2714d22a442b4827b14bd020e8908475024241b203fc07f224203bc23a407f97de28ac549827b05da02445b2856916fd00ee080803b05e215a40f78dd9024e004201fc02128f6041c08093510916123c09280370082139c01f808700fe04a42c491730c7653041d180d520da2bb203fc03712a23e3c6e490790dfa148a010c1070916123c01d8dcd0082426c092803709c2152c054933b234a1944a3e825b29e6372483c807f15be148c15980210492186c2e88c0f010620aa054c10709c2139c002804121360b9c2478125006e00fc33c80a92636471406a95610ea6039c83c40a989ce19e419181d7024a1bcc0544107ab2604dc03d81070cf251d42b9413795fa4bd4ac98125006e010496d90dd023e3f5c06481290ade16248b991bd0992013c27440c9806e25447c780c8826300dc8b9805b29e60322094c09f025e015c0e04125815e00dc3929201045e3f5c2c9849112d2010400292f51e22397486e819f009e0812083c4e725ea283c083805709ce1004027411f83f651b2083c07b0076072c2a2804109790036005802707b60f4c826905f20ba3a0c82990450b9e15f4312934b0019014e029800a80df0d9ca43406d80da01bc00e404f800a01443b284e509ce151408380870d6616fc2e086cb015e53cc0aa8023050a075420983eb1c32013c54585011da213ec2a893cd0bb1041e043805109ce1394a79811f0a8a152c209810700a2047c20981550eca00143a381d703aa04941f5822f277e07a4545850100fe3b4410041258c26099c10d872b1ec6523405c411f816216f403d90e8820f1394a798dc90a8a148c2738765000a096c1fd8adf020e186c31180830ba24f5c2ce9078820f0fec2a584e529e6139c9a48107045e075c08f86b6820f055402881ef04c204940b18041020e036c3a4412582a21d242a8412185ce43f40f6822e823f1d14a4e40858afe38f40b3846b17f23ddc8cd8dcf010a203c713885d0c964d2208cc11f023201b40ef411f80ae01e41918a77005d046e07a801c823306e408c89c1014206e408d8b09148a15c4582411b814206e43498bb90b961d64522844100f238dc2708855160d046626f8a44822303f40de40cf805e033c015410980ee0ad47d640dd8d2604a2064c62120f20abc03f406380c61882060c53f23d902e68748621055a01fa056c1cb123d024618187d280c74774874404d96c22d8c5a08d3116650076026898b015a26740a3899f01222654072875d003a266400289a30dba2fa200ec005012226544cf804d01ba03044cb852b0cee06ac04384e713160d5498d80c500c600744cd94f3076e42cc823861d06e642c411d92230b7e062c1108987017249aa060c99f012226543ae804d131602b44ce89a12afa53a40d380c08123037402680c9133200144d1805101210376056899d009a262c28680c081933c944c980dd1346267c3aa80510a5626849cd899709c2182c064899a81bb05cc026898b133e0db429b9487069e418c89082fb023d02b600289a301ba02b40e680510ed226841cb915d06be0c444c98d31132102b6056931a81bb016c056c0ad018300144d140ad933e265c305851d0eaa01344c580ad134216dc060899b25da19cc06489930db61ed44ca40c98ce60ddc36f8225042220cc42681a0818301344c5828913321be403d8665052d02b628e876500ae02b4272854d086e06ac25d40ad80a226543b2899f132e182c28e804d1316266c0aa8991015a200c09e9432815b046c33d83b7109a20d491484b3082e132c20e83df01ba1532026c679000a268c4ca835726360314056899d009a266447f80c90a12193c4c98ead114e1fc445c915b13220a34a04930e809b00144d1852f255a2684060914f0e7a28744c98d31132207b402640c1800a268c95689a10c92267c3aa80a909c20d944cd899311ae19cc44a8897111e02ca056c0c5263600144d181cb02a24f2c4c980c113324ab405689a10e8e34c429d8991170a02c447540c18a3e00144d180c90ed60302056c51f22064f2c4c98151000a268c0e592ad134234c44c881ed009a02b40588479031103064d080c911fe264c6988991088e004e9e080b102a2072c09281bb0a3e154400992f526b64c3c06040c991fe264c36f899506ea267c3aa899b0192268433989972afa182c19081088193267c058899b11fe264c36f8111088e26543aa89970c16193c578899102322674940855104fe26340aa8041019104662848403112104461ab899482174e6c27084cb000a01ac0368a9114a22a241888a69106229f2084c673099e52ea071c23b002102ce36f83e70c321c1a044c447011101460e6876922ba0c5c02b40058a620012008c02304b100160438011002a00140ce40118c0e00440718051239204247c7812101661efa084c0e300a2004411191c91f1e04843df40e382424bfc9a88011000a01ec02891c9289e3e3c0b1405180a2000ca9986e70dca038c0f189050165038e02880030ec24d440088005131236b497f95330dd6152c27286cb087a04844bd809f1366038c1e181eb0bd9038e0eb907c80a30044002876125fe01442a5857302121c849cc86eb0b8a0924135405180224bfc18e805105be076a028d351000a262497f81210ec215340d585bd00b253cc13780512a5e4e6202cc0e328d9)))) (q (q (ReplayFast.packedGroup 6 0x96c4b3412d920e004a095c821002504a62b78012824f53cc009412584b64832090c25b1d91003e12d800e8233096ca36411784b6558208ac25b2635041e12d91c4820b22a4009410184de004a077c26b0025039e133801281b7184c00940cf83de004a065c1f10025032611f8012818b08f400940c184c6004a05fc1ed002500e601380391fdd02de54780f515c9018629993c30f56018405640b382ce469a036c06d00a100d601a812b005502c61fa8f1c81533dec9ec8ffc814f06dc86b83e913f902861e89006812f2f6c70a86ff0181024601783db019d00f602b803c810703740dc408197963ae4763825d002501ce04f805080d31b6c009405180d2014408b406980ae01a408c8005027e01cc4e784df01ba2302039c0a1023101a6039806900a2550a039d17b2a8501a606580c480cf4c74310404d944e27b45148d3113ed00ce0a989b7135234c44d5401380263c940404013802600145a989d500b600cc0348a5700ce2d2c1448b4d009a4ab45528b470706051c28680b716560d6c211404d80262d444ea8a57009a2d3c0028b530eaa2a0c324806b0b6e50b2033c01313aa013452b84d5022a019c0e1806b290900ce0098b4f00662d442db800516a61d544ea8a5700d62152019c033088e004c0398169169501ce00989d50106295c0e1804d00e5020e00980828067004c019808389b6295a019c013000a2d4c327804d037a2d3c3aa89d5006624ec55281bf0a1e0d6c4448f2b0a3a2d32019c005009a004c5a981bd13aa13945a58a57022a070c0194073822a00ce01980678f3e2d1c05b84aa809b019c02680fb00d1019e0098a56809b004c52b804d16a2019c173807305ce004c4ea81c3169e00145a987550b6e137c0358795114a2cac5a5867d076a0f741cc4073802627540e18b4f000a2d4c3aa84e1169616dc03588a480cf004c0268b5113aa295c0e18b4f000a2d4c3aa806709c22d2c2db806b15062292033c013009a2d4452b8a83017d013600992ad0a15004e02680130eba0e14039828321ca001406a818101063ea43fe87ff111e019c16d88ff01521b7c05991b50e6e2182033c385009a01cc0028181002643947d48801113224a406a82830eba0bf4a80806700d101ce1c2931a809b004c141804d070a0014041801d038a0bfc7d488010f4602444d392ad0a3601a44ec80fb00e502467d488030f660bfc009875d01ea18344ed8fbb00d20a242cf89d880cf276414489da809b0014009828313c1004e009800516c5004e4ee81c7070a016c52d8067155a02441a3836501521b7c17f8fa910021e8c3f18899009a01a407d864f00e60b0c9cf934116ba0a34599850922762d7c18a8012809b1be41b28a5b00b64ab45b0804d12522d742708d4b0436076a048c067155a072c52d86f901224ab42978b611f52200444c892916ba138447f80b124fa013487b90e10e1625d2048ca5b0df20e14034809716c2191c0348b6109ba199404880fb01ae008482f409780d2019c5568a5b012e03ec32780a71275025e0348a5b070a03ec17f811f00ed019e52d806716660bcca1988010f46044c4ee806b0e19019e52d89dd00ce01ac17f809680cf296c02d831516c25404918881f00ce01a2040c0a90102001402d8a5f00a2297457e83111a62294a040c08100a200145b289e116c6016c57e83110f2a2cda040c0a9010201445b087530191020602d80a900a2036c4ef81c30cf22abc57e814506222cd4089832d01021fda06dc7550152032602d867915fa0b9c18886491a62274455081c301ea48c430891cd166201a41448b2e815302a455186791f9502a64e98b4101520a0c59c40a993a606fc0548b43000a2d145a0875900b6295457e8307062203d432492311652473459f8971167a0a2403440a980a20d72053c6c30042035a050c283014101be015802100ed01164da89f714522f0c501403582660562012c04521362bf4022840100de008c053918f072a1ae43568655120a177c2c3828521360094171856f006a30647dc831b2635029e0378711000a47ea037c401004600d4053824929920934a438045213601bc60c82850b0e45ec21f800b042608d400e80c71d125332053c06f008a426c20082850b0e029c23d80a9004610d40128011227a032423385a301a341b49ea835f1159032621a85bf0192390457e8fb881930644a5292b907e21c7a012c06f004902a601a806f1832011484d802b005e01dc096801d014e0a142c3802307ea101c06882e3018e064415a8e62814f00d42fd806f94c202bc14280350b0e40e42338cc319a201bc002809b0bb2536c12488a915fa03da04dc5a302de14f2037c087080202bc0378285008a161c0ff8a61207202bc01a804395fa23fc07940358b0e1e2c939809b29de161c37b8c2f183202a42e5846719863344a6085a3006a43fc9ad956506ca029a01ad5a70c6e536c37b8043000a4e6c01a83a303fe04041b9860921fa3f6a054c09b29de161c37b8c2f25ae30649358277004a4e6c95792ad0cee19fc34288f503560fd4a14863306e618247dc8fda813710bc2d294ef078e010c956810481232d8c1ab8b4e810727841ab89d4807f57ac04d4021824a00dc0208107091e008401f800509ce138457e933b234a04c406d854b03ae1944a3e85ed019227fc0c38569049243f4853407f806e) (q (ReplayFast.packedGroup 6 0x3400c83110492086c530808703aa075c01180370a8a104c00d815f025203bc0a28169020a23f41f987472a0d006e2a2836b071e044409f84a32492082c04683b08033003410d81d5004600dc00c8401090e4a5c1fa80348033092404381d50046000400285490a9615141b9891f0826154400c801b02d205cc9df81028073042c0a94035800a15242a584e106e653444aa8060801b003400081d70b8653046618087002e00442ec809b0676152427b40178002075c10f8cc30492041400b835f003f0d9c1b280f2802f087c0008cc303ae092408285c30c76334401b809b29b62bf401280870002041c87e8121031601dc8048aed1a620a3c38e95cd1ee900360068401010e000400b9487003e010c009401f802e45fc0068401090e0fd400b8087290e008c0c792970002182428a8039004e019430e93e2802f00341fa8401006e08bc04381d503ae008c0008249002e0d7c1b38365003e1c54021854b09c2033c06580e0803f00041af83670a920d9412483f50802021c0ea81d7066e16ac00f80bf019e0774385854b01c1007e00080f2802f092400683f5090e00dc117808703aa075c0118001002e1c540028afd0a960dcc07b80cf123d005e01b822f15fa55b40ea8023015a00141b9400d806e08bc7c7806280072de4080400180ae00041148001000600c40208017062e0c546e69175003e029448595c1006a101401181d70802086c0f180f101560fd402792ad087e0032027c4010082233495680f8806b283c0a192ad25e9007e00b8001000600c400f4003800208a400b8001062e0c546e68003006e00d401181d703aa100410d8d8707ea101402786b10d16130403882490dae53240998159022a10ec0a3407181e206dc0c081150242045c26a80bb1cae3aec053912b1135013e200817122ea581c0c88061087e03e402995d4806b00dc001801700020c5c18a8dcd0046075c0ea84010436361c01a808f009e532421f80530016009caa983f51d06413472685770c3a4f1a035c0530016009c1fa8059a0ba3a0c214904c806b005c00fd1750eca25b43554003802e029400b8001062e0c5401b81d703aa086c01a8003009e007c5ed404f800618fc17383470492052408a8121028e044c027805906ca062c36f828f065653ea02cc147022a0d1c072815902fe03d416287e50fc61ecc3d388010c1a04d4960806b1401013e35e90f90e020fbc2d483c6806b431c08c4017a07200043658021062a0c5c9738dcd006e008c10d801721d237247878adf0492186c027811504ba03ec07a802997f210e200bc1630042000418a831725ce139c0ab4015806e0242000c015006e075c0ea802f002e00942df821f000203b4010806f27f60f5ca858029016a04aa014c0251e8e00dc0bd825d1ef6092448d9083003f24ec21f4001802e009400a8037005e008c03b8001005600d41eb801d018e39b2000c015006e00bc03b8029002e00940118087015e007c0b1900915da429415e80c7214e007412480fb01ea00043c3879110e2204c42980a8803f005c35980af15fa12a40984017806e005400b80ed004201bc36992d70121005e00a8037005e008c03b8017005600d41ed810f0039005e0ea801701ce005401b84ae802f10042e4876e802b52cc02c85bf0b82005c00a80870022007c00980c911ea00dc0c68765011224ec1ff80a300f6145407e807081130094027407580f6066200fc01700b2087c0ea830f0eca021c00885c10d0a23cc72081b3003e04e200bc0590b82009403a80370492087c0ea818d029604f400b8373009e24ea03ac0590b820924129821f03aa0c3c3b286851952390495c811d0bbe055419f405981ce01640438011006e075c89a91ef00ce10043b784e70caa3494187812280cf019c01087be80b3039c01b824900b20524065807508021dbc0ad80db120501d602787be80b300dc073913523de01d495684010f7e047c2a2805880eb039c89a91ef0eca00140eb808706e60224200876f09ce0fd4a5880750c6605d2044c037061e3c0408a93b302b1012e02d83170112012c13d80bc8223016c18b831106be0db4088866504f6022205ec0d72aea02f451541118066279c0888152811302240cd4047806e002c013861d008d067607580f504f600ca0cbcdc11ba238a4a258e2081d7299407a80ea8233015c0ea81d700460eac0cb8249002a04640ccc5bd087e084a08cc9590202046408a83a1028d065e1d580ef02af046408a83a1000a051a07cc037279a53fc07c40e7825e01ca070c54906e6055c37780e107de06ec073869081c70a7c008401381c6004a068c25b01a100ee01d8012809f013c009411f84b6047a021c25b0085036612d80d8819b096c066405984b60162025c25b0095023612d808c832b096c106419384b60a520adc15b0025016e12d805a8247048c00940d584b6035207bc25b01ed03ce12d80f2831b15a4009418b84b60d720c4c25b0bf1061e12d956883030884009417b84b609e20bcd123002505d612d84ac82e7096c22d416f8a06004a0b4c18b0025058e149801282bf0fac009415d84b615520acc25b05b5055612d861682a3539c009414f9796004a0a6d5e90025052eb00801282935094009414784b606020a2d5dd002505064ff8012827f096c46f413984b61f3a09bd41f002504ce85b80128263) (ReplayFast.packedGroup 6 0x18c0a48249010e29dc04180e30bba01da001c00500160084000800f006e000c012863b2be2425c00493fb1ada0d32004c00103ae000c2e195f11986003c04380110016010404d829921fd000e00780870022075c00580210082000400192d70062043497c812f00360292001c00f010e075c01180370016008400b821b0052100437b801d000605c401f801f02be004ca28844e8007005c10d80290032002c010800f12160004004800322f6061a00cc0370046021c00580210052003c00e83f5003200cc1598e651faa3f4c6ed84291f99006600580210046005c0148087006e0fd400c80328053005c01b800f001600840528e150032000400f812722f605e200fc00122f6035200cc00f001600840208001003e035404581c8802f003c043801103ae008c01b800b004203b409780151216007400b8171057200bc03781770141005e01080411aae032400d401597b6385415c801500dd003e00580210082003c00b80370046075c656825504920a143df840112161bdc1fa90cf003200a4065803b15fa46949b384428033002c010800f002e0a1401b81d70f7e1bdc07892d702e2095465680010056435c37e807e802f003c00580210082000401b81d70492005c0a08019004a330c66895f10b864fec2d18035005253e406682af26b6144201ac00101a218da014c0010311006600b800b0082075c1248141006e003c01080010f7e05c4a7580d4802f002c00080310d4604ba007c00b00420004007801703ae32b4124863b003205244858d56802f002c0008021001e00dc01182550c7609240a480170052242c200812f00820fd400480390f6200d406a80328073025402e40358002002c02087b1030d00ce75390db1c76436421490bc805338549cd80d4802f000431d812f049205240eb8037001e002c0108041030a113437b8e1500121ec406a400f8016008400080310d46199409784851aae0036124814880170014007800b004a00dc0148023010e005c00e81b70802003424980f102d653240008033043618e40bb939b03cd00ce0eb800f001600dc2008023010e005c00e94c903aa0582014c005006e008c043800b001e005c00e8401299200440068481092607540eb800125f2006c9cd843e803b0094035401b9aae47bc062809c802f001400b800f000200342dc84010926002c0ea81d70046198c316801d0436006a00ec00d03ae0004331862d001e100424082490016008c00b81d5004a00dc1fa90cf0b72124c043822f0e2a036406780ff015a015200bc00f000200342dc824908021204012800b010e07540eb8023006e05241438d57000a005a00dc0372736018407c4017a5f216e41fa81252c161dfc1c7831c801f0014005800d03ae0004332852b064d002e00b917b000a021c00b80110036086c0068983015e07540eb8023006e00046788b0f2726198c2a4816d082618ac3bf843f0126003c0058e7f008e43240b780c70099005e006801b06fe086c4c180af010e07540eb8023006e000412485132316053c00e8dc9002e186c8748adf0a46111c12e81670051007600080050a924be4092877e803700344c180af006e08bc00d8f8f00cd006e00680af006e08bc4c181d70002092428981a30171005e00080050cc90036043801b002e1004a4380232992007410d8229001a07540eb803707ea0584005805300b2009a00dc01d0452005c006803702fa3c3c00f917b0035007e10d81d503ae05bc0af8129024e22fc04e401d810e005c008800d0bb20074200960703aa075c45f82990321007601b8001003a18ec9fd83af0699007601b80870002025c70a8bdb00fe079200bc01d0802005c10d8249001a07540eb802307ea1014b03818129d609240438001003e22fcb05800501ed007600b82290492003401b87bf0292006c1b6836b218e012a00dce15000203549a8884b0329005e00b8401006e0094117800d049207540eb802307ea581c00e8afd0035007604381d503ae00040c88151117e03a40f9800f0c66057200dc037010e00040d1871502e2073c87e810907b600ba00bc00d002e00661248037000208bc3df8e1523de213c0a480cd1a95003600c917b0046003410d8019010e00441188a6105ce07540eb80370002006c2008487252e0fd4a649487087e009c109800b01e60f4c032816f0c3a011427080c7024e3a0200dc00d04360064043801114c207540eb8037000205f478780050a92006c0b783390676003c2d4925480373c3c000801b024e034c27080748037064c06a954480330034000801906be007c0b7401984920d1c006821b14c20b9c265808703aa075c0118037040e000400c836d06220dac00d8401090e4a5c1fa84e1003a05240a2814d08660a3401a803303f20afc78a86fd0fca1f7c01c87a70fe204ec538403388020dac1b68249010e00dc00080eb0066010c0278e99018e065a027c0370dfa187401c816500f9010e6c680c7096d00ce08d8032806b035c16080eb0fbe1f843f38897297a2aac07a8098803b0dac1c7836d010e000409f801d01ae020402780351e2a010c37e84ed0072368201ac087071a0e3c09f800106da0dac00e80d7009e22cc01a84eb0085013e7a1825d1d99010e22386fd2b32054c01c88570fae364c1208d94806b3ccc0588fd91b4e10a4727401d81d6067413d801c8037))) (q (ReplayFast.packedGroup 3 0x4dc1a8834f0dc201244a3871728fd0026001918f000a164c01e8219042e030c01880790002172c04f80dd091a020c124836b2bae02dc87440058002000c2e580051b9a00240088037231e002c02080210f7e016c062800d013e32ec06f805e801b000c028400b800600148c78037001200042e5817d06de01ca004c0010006172c01b918f0492002401081d30f7d00261248003000a463c01180371b9a00042e5805b0292029430d8adf21d237242a285d1005a02cc29140058002000c2e58037000a03b4010805b231e005400680a4800b00dc00080030b96463c031805b029209248bf8003231e016c01b80010b96) (q (ReplayFast.packedGroup 2 0xc02d8087000a00042e5805100f201b404f8e43004648048c78d8f1b5238440038069025a3774158802706da19942958084800f021c00480010006172c03c806d1c860c8c53b80068013000c06e8001091a016c0418069172e172c01e809f042e0864043800500f2030c018831f0b26002400881830182) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35473 : (runProg 6 (evenMask 217) (s35473,get4 s35473 0) p35473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35473 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7652,(R u1 Z4 1)⟩,⟨(R Z966 u81 81),(R Z4854 u72 72),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1958 102),Z5978,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),Z6835,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3816,Z7754,(R u1 Z199 1)⟩,⟨(R u24 Z1201 24),(R (R Z5039 u76 76) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2170,Z6162,Z2170,Z2170⟩,⟨(R u127 Z3049 127),Z6983,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z492,(R Z4115 u76 76),Z492,Z492⟩,⟨(R u26 Z1407 26),Z5251,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2344 u111 111),Z6518,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,Z7127,Z3196,Z3196⟩⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5656,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6715,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7430,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7677,(R u65 Z32 65)⟩,⟨Z1004,(R (R Z4895 u72 72) u120 120),Z1004,Z1004⟩,⟨Z2104,Z6019,Z2104,Z2104⟩,⟨(R Z2880 u40 40),Z6854,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,Z7773,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5089,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2186,Z6274,Z2186,Z2186⟩,⟨Z3092,Z7027,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4328,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u76 76),(R Z5304 u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2380,Z6559,Z2380,Z2380⟩,⟨Z3224,Z7151,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4749 u72 72) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5729 u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6740,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,Z7484,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3704,Z7696,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1057 86),(R Z4924 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,Z6066,Z2133,Z2133⟩,⟨Z2968,Z6880,Z2968,Z2968⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,Z7816,(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5136,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z2236 u111 111),Z6319,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3112,Z7067,Z3112,Z3112⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨Z1496,(R Z5451 u120 120),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4773 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5820 u103 103) u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2688,Z6777,Z2688,Z2688⟩,⟨Z3498,Z7594,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z7727,Z139⟩,⟨Z1167,(R Z4980 u76 76),Z1167,Z1167⟩,⟨Z2149,Z6107,Z2149,Z2149⟩,⟨Z3012,Z6944,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4040 u72 72) u120 120),Z7852,(R u65 Z446 65)⟩,⟨Z1390,(R Z5184 u120 120),Z1390,Z1390⟩,⟨(R u112 Z2269 112),Z6451,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u63 Z3139 63),Z7109,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z680,(R Z4624 u103 103),Z680,Z680⟩,⟨Z1529,(R Z5506 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2525 113),Z6683,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7365,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z934,(R Z4812 u72 72),Z934,Z934⟩,⟨Z1885,(R Z5851 u120 120),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,Z7633,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7658,(R u1 Z9 1)⟩,⟨(R u24 Z975 24),(R (R Z4876 u72 72) u103 103),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5987,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,Z6839,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3829,Z7758,(R u1 Z213 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5046 u76 76),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2174,Z6167,Z2174,Z2174⟩,⟨(R u127 Z3057 127),Z6991,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4144,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨Z2354,Z6526,Z2354,Z2354⟩,⟨Z3200,Z7133,Z3200,Z3200⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨(R u24 Z1620 24),(R Z5685 u103 103),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6722,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3373,Z7441,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7681,(R u1 Z37 1)⟩,⟨(R u82 Z1011 82),(R (R Z4902 u72 72) u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2109,Z6027,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6861,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3874,Z7787,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1287 u81 81),Z5096,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2191,Z6282,Z2191,Z2191⟩,⟨Z3096,Z7031,Z3096,Z3096⟩⟩,⟨⟨Z569,(R Z4360 u120 120),Z569,Z569⟩,⟨Z1468,Z5431,Z1468,Z1468⟩,⟨Z2384,Z6566,Z2384,Z2384⟩,⟨Z3228,Z7162,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),(R Z4755 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6745,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,Z7569,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7702,(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4930 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2137,Z6079,Z2137,Z2137⟩,⟨(R u26 Z2978 26),Z6889,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u24 Z367 24),(R Z3984 u72 72),Z7837,(R u24 Z367 24)⟩,⟨Z1343,Z5142,Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z6343,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3116,Z7077,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),(R Z4504 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),Z5457,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6627,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 Z3256 127),Z7335,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4779 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1820 36),(R (R Z5825 u103 103) u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2697 u100 100),Z6783,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3506,Z7602,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3771,Z7731,Z158⟩,⟨(R Z1176 u88 88),(R Z4990 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z6126,Z2153,Z2153⟩,⟨(R Z3016 u90 90),Z6970,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4051 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),Z5209,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6462,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),Z7114,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R Z4644 u103 103),Z690,Z690⟩,⟨Z1536,(R Z5605 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6691,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7385,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z941,(R Z4832 u72 72),Z941,Z941⟩,⟨(R Z1894 u38 38),(R Z5860 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6821,Z2750,Z2750⟩,⟨Z3574,Z7638,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7663,(R u65 Z19 65)⟩,⟨Z979,(R (R Z4882 u72 72) u103 103),Z979,Z979⟩,⟨(R u102 Z1968 102),Z5995,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6845,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7762,(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R (R Z5055 u76 76) u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2178,Z6246,Z2178,Z2178⟩,⟨Z3068,Z6999,Z3068,Z3068⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R (R Z2369 u38 38) u48 48),Z6535,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3209,Z7139,Z3209,Z3209⟩⟩,⟨⟨Z723,(R (R Z4738 u72 72) u76 76),Z723,Z723⟩,⟨(R Z1653 u88 88),Z5696,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2575 113),Z6729,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7448,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7686,(R u1 Z44 1)⟩,⟨Z1023,(R Z4908 u76 76),Z1023,Z1023⟩,⟨Z2115,Z6039,Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6872,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3878,Z7791,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1294 26),Z5101,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2214,Z6290,Z2214,Z2214⟩,⟨Z3101,Z7035,Z3101,Z3101⟩⟩,⟨⟨Z582,Z4428,Z582,Z582⟩,⟨Z1473,Z5438,Z1473,Z1473⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6590,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u63 Z3235 63),Z7166,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4762 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1756 102),Z5742,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2636 113),Z6767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7577,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7710,(R u65 Z116 65)⟩,⟨(R u86 Z1111 86),(R Z4936 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2141,Z6089,Z2141,Z2141⟩,⟨Z2986,Z6898,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4004 u72 72),Z7843,(R u1 Z414 1)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2246,Z6410,Z2246,Z2246⟩,⟨Z3120,Z7095,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z648 79),Z4528,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),Z5462,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),Z6663,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7343,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1827 36),(R Z5830 u103 103),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2707 49),Z6791,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,Z7622,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3794,Z7736,Z162⟩,⟨(R u24 Z1187 24),(R Z5001 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2159,Z6135,Z2159,Z2159⟩,⟨(R u63 Z3023 63),Z6974,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z463,(R Z4076 u76 76),Z463,Z463⟩,⟨Z1399,(R Z5219 u120 120),Z1399,Z1399⟩,⟨Z2303,Z6490,Z2303,Z2303⟩,⟨(R u127 Z3164 127),Z7118,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4664 u120 120),Z695,Z695⟩,⟨(R u86 Z1546 86),(R Z5635 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2535 113),Z6702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7395,Z3320,Z3320⟩⟩,⟨⟨Z950,(R Z4837 u72 72),Z950,Z950⟩,⟨(R u102 Z1907 102),Z5954,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2775 u22 22),Z6826,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,Z7642,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7673,(R u65 Z24 65)⟩,⟨(R u24 Z989 24),(R Z4888 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2001 u40 40),Z6010,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u24 Z2863 24),Z6850,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z249,Z3860,Z7766,Z249⟩,⟨Z1273,Z5062,Z1273,Z1273⟩,⟨Z2182,Z6255,Z2182,Z2182⟩,⟨Z3085,Z7007,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z529 15),Z4188,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5296,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6547,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3216,Z7143,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4744 u72 72) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R Z5706 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z7458,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7692,(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R (R Z4918 u76 76) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z6876,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3882,Z7795,(R u15 Z314 15)⟩,⟨(R u26 Z1301 26),Z5126,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2223,Z6306,Z2223,Z2223⟩,⟨Z3108,Z7062,Z3108,Z3108⟩⟩,⟨⟨Z588,Z4452,Z588,Z588⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨(R u102 Z2392 102),Z6599,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3242 63),Z7170,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4767 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1771 36),(R Z5750 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2666 36),Z6773,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3743,Z7723,(R u65 Z127 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4959 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2145,Z6095,Z2145,Z2145⟩,⟨Z3002,Z6929,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4020 u72 72) u103 103),Z7847,(R u65 Z434 65)⟩,⟨Z1376,Z5176,Z1376,Z1376⟩,⟨(R u36 Z2256 36),Z6434,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3124,Z7104,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4548,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6675,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7353,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R Z4807 u72 72),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u36 Z1834 36),(R Z5840 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),Z6809,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3546,Z7628,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3810,Z7740,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1191 24),(R Z5011 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2166,Z6151,Z2166,Z2166⟩,⟨(R u63 Z3036 63),Z6979,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4100 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1403,Z5240,Z1403,Z1403⟩,⟨Z2328,Z6499,Z2328,Z2328⟩,⟨Z3177,Z7123,Z3177,Z3177⟩⟩,⟨⟨Z703,(R Z4684 u120 120),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5644 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7423,Z3326,Z3326⟩⟩,⟨⟨Z960,(R Z4847 u72 72),Z960,Z960⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5966,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6830,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3604,Z7648,Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7654,(R u1 Z5 1)⟩,⟨(R Z967 u81 81),(R (R Z4856 u72 72) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1959 102),Z5982,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2797 86),Z6836,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,Z7755,(R u1 Z200 1)⟩,⟨(R u24 Z1202 24),(R Z5040 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2171,Z6163,Z2171,Z2171⟩,⟨(R u127 Z3050 127),Z6987,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,(R Z4116 u76 76),Z503,Z503⟩,⟨(R u26 Z1408 26),(R Z5255 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2345 u111 111),Z6519,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,Z7128,Z3197,Z3197⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5660 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6719,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,Z7434,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3661,Z7678,(R (R u65 Z34 65) u81 81)⟩,⟨Z1005,(R Z4896 u72 72),Z1005,Z1005⟩,⟨Z2105,Z6022,Z2105,Z2105⟩,⟨Z2912,Z6855,Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,Z7782,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5090,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2187,Z6275,Z2187,Z2187⟩,⟨Z3093,Z7028,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4340 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5310 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2381,Z6561,Z2381,Z2381⟩,⟨Z3225,Z7158,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4750 u72 72) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5730 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6742,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7486,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7697,(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),(R Z4925 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,Z6067,Z2134,Z2134⟩,⟨Z2971,Z6881,Z2971,Z2971⟩⟩,⟨⟨(R u24 Z356 24),(R Z3898 u76 76),Z7833,(R u24 Z356 24)⟩,⟨(R u26 Z1311 26),Z5137,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2237 u111 111),Z6330,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3113,Z7070,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z619 15),(R Z4484 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1497,Z5452,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6618,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7330,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4776 u72 72) u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5821 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6778,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3500,Z7595,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7728,Z141⟩,⟨Z1168,(R Z4984 u76 76),Z1168,Z1168⟩,⟨Z2150,Z6110,Z2150,Z2150⟩,⟨(R Z3013 u90 90),Z6959,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5185,Z1392,Z1392⟩,⟨Z2271,Z6454,Z2271,Z2271⟩,⟨(R u63 Z3140 63),Z7110,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z686,(R Z4628 u103 103),Z686,Z686⟩,⟨Z1530,(R Z5507 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z6686,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7367,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z936,(R Z4826 u72 72),Z936,Z936⟩,⟨Z1886,Z5852,Z1886,Z1886⟩,⟨(R u113 Z2743 113),Z6818,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,Z7634,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z7659,(R u1 Z12 1)⟩,⟨(R u24 Z976 24),(R (R Z4877 u72 72) u103 103),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5990,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2814 63),Z6842,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7759,(R u65 Z226 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5049 u76 76),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2175,Z6234,Z2175,Z2175⟩,⟨(R u127 Z3061 127),Z6992,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4148,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨Z2355,Z6530,Z2355,Z2355⟩,⟨Z3201,Z7134,Z3201,Z3201⟩⟩,⟨⟨Z720,(R (R Z4733 u72 72) u76 76),Z720,Z720⟩,⟨Z1629,(R Z5690 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2572 113),Z6726,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7682,(R u1 Z39 1)⟩,⟨(R u82 Z1012 82),(R Z4903 u72 72),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2110,Z6030,Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z6869,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3875,Z7788,(R u86 Z290 86)⟩,⟨(R u26 Z1289 26),Z5097,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2209,Z6283,Z2209,Z2209⟩,⟨Z3097,Z7032,Z3097,Z3097⟩⟩,⟨⟨Z579,Z4364,Z579,Z579⟩,⟨Z1469,Z5432,Z1469,Z1469⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6567,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3229,Z7163,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),(R Z4756 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5737,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7573,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,Z7703,(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4931 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2138,Z6082,Z2138,Z2138⟩,⟨Z2979,Z6890,Z2979,Z2979⟩⟩,⟨⟨(R u24 Z370 24),(R Z3991 u72 72),Z7839,(R u24 Z370 24)⟩,⟨Z1349,Z5143,Z1349,Z1349⟩,⟨Z2242,Z6347,Z2242,Z2242⟩,⟨Z3117,Z7079,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z645 79),Z4508,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6654,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u127 Z3257 127),Z7338,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4781 u72 72) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1821 36),(R Z5826 u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6784,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,Z7732,(R u36 Z159 36)⟩,⟨(R Z1177 u88 88),(R Z4995 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,Z6127,Z2154,Z2154⟩,⟨(R Z3017 u90 90),Z6971,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z455,(R Z4052 u76 76),Z455,Z455⟩,⟨(R u26 Z1396 26),Z5210,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2295,Z6474,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z7115,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4648 u103 103),Z691,Z691⟩,⟨(R u86 Z1540 86),Z5606,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2531 113),Z6695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩,⟨⟨Z943,(R Z4833 u72 72),Z943,Z943⟩,⟨(R Z1896 u38 38),(R Z5861 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6823,Z2753,Z2753⟩,⟨Z3575,Z7639,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7664,(R u65 Z20 65)⟩,⟨Z980,(R Z4884 u72 72),Z980,Z980⟩,⟨(R u102 Z1975 102),Z5998,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),Z6846,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3856,Z7763,(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),(R Z5056 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2179,Z6250,Z2179,Z2179⟩,⟨Z3071,Z7004,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4172,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R (R Z5289 u103 103) u120 120),Z1427,Z1427⟩,⟨(R (R Z2370 u38 38) u48 48),Z6538,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3210,Z7140,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4739 u72 72) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1654 u88 88),(R Z5699 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6732,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3392,Z7450,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7687,(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),(R Z4910 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2116,Z6042,Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z3879,Z7792,Z300⟩,⟨(R u26 Z1295 26),Z5116,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2215,Z6291,Z2215,Z2215⟩,⟨Z3105,Z7036,Z3105,Z3105⟩⟩,⟨⟨Z585,(R Z4440 u103 103),Z585,Z585⟩,⟨Z1478,(R Z5440 u120 120),Z1478,Z1478⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6591,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u63 Z3237 63),Z7167,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4763 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u100 100),(R Z5744 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z6768,Z2645,Z2645⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7718,(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4953 u76 76),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2142,Z6090,Z2142,Z2142⟩,⟨Z2992,Z6899,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),(R Z4005 u72 72),Z7844,(R u1 Z415 1)⟩,⟨Z1366,(R Z5167 u103 103),Z1366,Z1366⟩,⟨(R u36 Z2250 36),Z6411,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3121,Z7096,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z656 79),Z4532,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6667,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z7344,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4801 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1828 36),(R Z5831 u103 103),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),Z6806,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7624,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3795,Z7737,(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1188 24),(R Z5005 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2163,Z6139,Z2163,Z2163⟩,⟨(R u63 Z3024 63),Z6976,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4080 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨Z2304,Z6491,Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z7119,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨(R Z1549 u90 90),Z5636,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z6703,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,Z7396,Z3321,Z3321⟩⟩,⟨⟨Z951,(R Z4838 u72 72),Z951,Z951⟩,⟨(R Z1923 u103 103),Z5955,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6827,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,Z7643,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z7674,(R u65 Z25 65)⟩,⟨(R u82 Z998 82),(R (R Z4891 u72 72) u120 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2002 u40 40),Z6011,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u24 Z2866 24),Z6851,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z258,Z3861,Z7767,Z258⟩,⟨Z1274,Z5066,Z1274,Z1274⟩,⟨Z2183,Z6262,Z2183,Z2183⟩,⟨Z3086,Z7013,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),Z5297,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u112 Z2375 112),Z6551,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3220,Z7144,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4745 u72 72) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,(R Z5725 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7466,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,Z7693,(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),(R Z4919 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2128,Z6059,Z2128,Z2128⟩,⟨(R u113 Z2958 113),Z6877,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7809,(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),Z5127,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,⟨Z3109,Z7063,Z3109,Z3109⟩⟩,⟨⟨Z589,(R Z4460 u120 120),Z589,Z589⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨Z2393,Z6607,Z2393,Z2393⟩,⟨(R u63 Z3247 63),Z7171,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4769 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1772 36),(R Z5751 u120 120),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2667 36),Z6774,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3463,Z7587,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z7724,(R u65 Z128 65)⟩,⟨Z1129,(R (R Z4963 u76 76) u120 120),Z1129,Z1129⟩,⟨Z2146,Z6098,Z2146,Z2146⟩,⟨Z3003,Z6930,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u72 72),Z7848,(R u65 Z437 65)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨(R u36 Z2257 36),Z6438,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3125 63),Z7106,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4549,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),Z5493,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2518 49),Z6678,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7357,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4808 u72 72),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1838 36),Z5841,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2732 113),Z6813,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3547,Z7629,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3811,Z7743,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1192 24),(R (R Z5034 u76 76) u103 103),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2167,Z6155,Z2167,Z2167⟩,⟨(R u63 Z3037 63),Z6980,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4104 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1404,(R Z5244 u120 120),Z1404,Z1404⟩,⟨Z2339,Z6503,Z2339,Z2339⟩,⟨Z3185,Z7124,Z3185,Z3185⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5650 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6710,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7424,Z3327,Z3327⟩⟩,⟨⟨Z961,(R Z4848 u72 72),Z961,Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5967,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2787 102),Z6831,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,Z7649,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7655,(R u1 Z6 1)⟩,⟨(R Z969 u81 81),(R Z4857 u72 72),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5983,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6837,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,Z7756,(R u1 Z201 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5041 u76 76),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2172,Z6165,Z2172,Z2172⟩,⟨(R u127 Z3051 127),Z6989,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4120 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),(R Z5260 u103 103),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2347 u111 111),Z6521,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,Z7131,Z3198,Z3198⟩⟩,⟨⟨Z716,(R Z4724 u120 120),Z716,Z716⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6720,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z7435,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7679,Z35⟩,⟨Z1006,(R Z4897 u72 72),Z1006,Z1006⟩,⟨Z2107,Z6023,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z6858,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,Z7783,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5091,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2188,Z6278,Z2188,Z2188⟩,⟨Z3094,Z7029,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),Z4344,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5311 u120 120),Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z6562,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,Z7159,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),(R Z4751 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5731 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6743,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,Z7567,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3708,Z7700,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,(R Z4926 u76 76),Z1063,Z1063⟩,⟨Z2135,Z6070,Z2135,Z2135⟩,⟨(R u26 Z2972 26),Z6882,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z3976 u72 72) u76 76),Z7834,(R u24 Z359 24)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5140 u103 103),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R Z2238 u111 111),Z6335,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3114,Z7071,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z621 15),Z4488,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6619,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u127 Z3253 127),Z7331,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4777 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5822 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2695 u120 120),Z6781,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3501,Z7596,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3765,Z7729,(R u36 Z148 36)⟩,⟨Z1171,(R (R Z4988 u76 76) u120 120),Z1171,Z1171⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨(R Z3014 u90 90),Z6966,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4048 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5190 u120 120),Z1393,Z1393⟩,⟨(R u112 Z2274 112),Z6455,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,(R Z4632 u103 103),Z688,Z688⟩,⟨(R u86 Z1534 86),Z5508,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),Z6687,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7374,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z939,(R Z4827 u72 72),Z939,Z939⟩,⟨(R Z1892 u38 38),Z5855,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6819,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3569,Z7635,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7661,(R u1 Z15 1)⟩,⟨(R u24 Z977 24),(R (R Z4878 u72 72) u103 103),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5991,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2815 63),Z6843,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,Z7760,(R u65 Z233 65)⟩,⟨Z1235,(R Z5050 u76 76),Z1235,Z1235⟩,⟨Z2176,Z6242,Z2176,Z2176⟩,⟨(R u127 Z3062 127),Z6996,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4160 u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1413,(R Z5265 u120 120),Z1413,Z1413⟩,⟨Z2358,Z6531,Z2358,Z2358⟩,⟨Z3203,Z7135,Z3203,Z3203⟩⟩,⟨⟨Z721,(R (R Z4734 u72 72) u76 76),Z721,Z721⟩,⟨Z1644,Z5691,Z1644,Z1644⟩,⟨(R u113 Z2573 113),Z6727,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3376,Z7443,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7683,(R u1 Z40 1)⟩,⟨Z1016,(R Z4904 u76 76),Z1016,Z1016⟩,⟨Z2112,Z6031,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6870,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3876,Z7789,(R u102 Z291 102)⟩,⟨(R u26 Z1291 26),(R Z5099 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2211,Z6286,Z2211,Z2211⟩,⟨Z3099,Z7033,Z3099,Z3099⟩⟩,⟨⟨Z580,Z4368,Z580,Z580⟩,⟨Z1470,Z5436,Z1470,Z1470⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u63 Z3232 63),Z7164,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4757 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5740 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7575,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7707,(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z4934 u76 76) u120 120),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2139,Z6083,Z2139,Z2139⟩,⟨(R u26 Z2981 26),Z6896,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3992 u72 72),Z7840,(R Z375 u40 40)⟩,⟨Z1355,(R Z5145 u120 120),Z1355,Z1355⟩,⟨(R u36 Z2244 36),Z6402,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3118,Z7080,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5459,Z1504,Z1504⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6655,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3259 127),Z7339,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4782 u72 72),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1822 36),(R Z5827 u103 103),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6788,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3519,Z7607,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3774,Z7733,(R u36 Z160 36)⟩,⟨(R Z1179 u88 88),(R (R Z4999 u76 76) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨Z3018,Z6972,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4064 u76 76),Z459,Z459⟩,⟨(R u26 Z1397 26),Z5211,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7116,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,Z4652,Z692,Z692⟩,⟨(R u86 Z1541 86),Z5607,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z6698,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩⟩,⟨⟨Z948,(R (R Z4835 u72 72) u120 120),Z948,Z948⟩,⟨Z1897,Z5862,Z1897,Z1897⟩,⟨Z2755,Z6824,Z2755,Z2755⟩,⟨Z3578,Z7640,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7665,(R u65 Z21 65)⟩,⟨(R u24 Z987 24),(R (R Z4886 u72 72) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1990,Z5999,Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z6847,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3858,Z7764,Z244⟩,⟨(R u26 Z1241 26),Z5058,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2180,Z6251,Z2180,Z2180⟩,⟨Z3073,Z7005,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),(R Z4180 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R Z5290 u103 103),Z1429,Z1429⟩,⟨(R (R Z2372 u38 38) u48 48),Z6539,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3214,Z7141,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4740 u72 72) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,Z5700,Z1655,Z1655⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6733,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3395,Z7451,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7688,(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),(R Z4914 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2119,Z6043,Z2119,Z2119⟩,⟨(R u113 Z2953 113),Z6874,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,Z7793,(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R Z5124 u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨Z3106,Z7056,Z3106,Z3106⟩⟩,⟨⟨Z586,Z4444,Z586,Z586⟩,⟨Z1479,Z5441,Z1479,Z1479⟩,⟨(R u112 Z2390 112),Z6594,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3239 63),Z7168,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4765 u72 72) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨Z2647,Z6769,Z2647,Z2647⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7720,(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4954 u76 76),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2143,Z6091,Z2143,Z2143⟩,⟨Z2994,Z6900,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),(R Z4007 u72 72),Z7845,(R u1 Z426 1)⟩,⟨Z1369,(R Z5170 u103 103),Z1369,Z1369⟩,⟨(R u36 Z2251 36),Z6419,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3122,Z7097,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),(R Z5486 u103 103),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2513 49),Z6671,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3266 63),Z7350,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4802 u72 72),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1832 36),(R (R Z5835 u103 103) u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2724,Z6807,Z2724,Z2724⟩,⟨Z3525,Z7625,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3797,Z7738,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1189 24),(R (R Z5009 u76 76) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2164,Z6147,Z2164,Z2164⟩,⟨(R u63 Z3025 63),Z6977,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4092 u76 76) u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1401,Z5221,Z1401,Z1401⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4672,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5640 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6705,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3324,Z7411,Z3324,Z3324⟩⟩,⟨⟨Z952,(R Z4842 u72 72),Z952,Z952⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5958,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6828,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,Z7646,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7675,(R u65 Z27 65)⟩,⟨(R u82 Z999 82),(R Z4892 u72 72),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,Z6015,Z2083,Z2083⟩,⟨(R u24 Z2872 24),Z6852,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z268 u22 22),Z3862,Z7768,(R Z268 u22 22)⟩,⟨Z1277,(R Z5070 u120 120),Z1277,Z1277⟩,⟨Z2184,Z6263,Z2184,Z2184⟩,⟨Z3087,Z7014,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4232,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5300 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6555,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3221,Z7148,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4746 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6738,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3701,Z7694,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 Z1052 86),(R Z4920 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,Z6062,Z2130,Z2130⟩,⟨Z2961,Z6878,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z3884,Z7811,(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),Z5131,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨Z3110,Z7065,Z3110,Z3110⟩⟩,⟨⟨Z590,Z4464,Z590,Z590⟩,⟨Z1494,Z5448,Z1494,Z1494⟩,⟨(R u102 Z2394 102),Z6610,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7172,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4771 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,Z5752,Z1791,Z1791⟩,⟨Z2669,Z6775,Z2669,Z2669⟩,⟨Z3465,Z7588,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,Z7725,(R u65 Z129 65)⟩,⟨(R u24 Z1130 24),(R Z4964 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2147,Z6099,Z2147,Z2147⟩,⟨Z3005,Z6941,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),Z7850,(R u65 Z440 65)⟩,⟨Z1388,(R Z5180 u120 120),Z1388,Z1388⟩,⟨Z2258,Z6442,Z2258,Z2258⟩,⟨(R u63 Z3127 63),Z7107,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4551,Z669,Z669⟩,⟨(R Z1524 u22 22),(R Z5496 u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2519 49),Z6679,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3273 63),Z7359,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,(R (R Z4810 u72 72) u120 120),Z917,Z917⟩,⟨(R (R u36 Z1843 36) u40 40),Z5842,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2733 113),Z6815,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3550,Z7631,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z7745,Z194⟩,⟨(R u24 Z1199 24),(R (R Z5035 u76 76) u103 103),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2168,Z6158,Z2168,Z2168⟩,⟨Z3042,Z6981,Z3042,Z3042⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4112 u76 76) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1405 26),Z5245,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2342 u111 111),Z6514,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3194,Z7125,Z3194,Z3194⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5651 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6711,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7426,Z3328,Z3328⟩⟩,⟨⟨(R Z964 u81 81),(R Z4852 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1955 102),Z5970,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2788 86),Z6833,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3614,Z7650,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7657,(R u1 Z8 1)⟩,⟨Z970,(R Z4858 u72 72),Z970,Z970⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5986,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6838,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3828,Z7757,(R u1 Z212 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5045 u76 76),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2173,Z6166,Z2173,Z2173⟩,⟨(R u127 Z3056 127),Z6990,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4140,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1410 26),Z5261,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2348,Z6522,Z2348,Z2348⟩,⟨Z3199,Z7132,Z3199,Z3199⟩⟩,⟨⟨Z718,(R Z4728 u120 120),Z718,Z718⟩,⟨(R u24 Z1617 24),Z5662,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2570 113),Z6721,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,Z7436,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7680,(R u1 Z36 1)⟩,⟨(R u82 Z1010 82),(R (R Z4901 u72 72) u120 120),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2108,Z6026,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6860,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3873,Z7784,(R u86 Z281 86)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5095,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2189,Z6279,Z2189,Z2189⟩,⟨Z3095,Z7030,Z3095,Z3095⟩⟩,⟨⟨(R Z562 u76 76),Z4348,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z5312,Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z6563,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3227,Z7160,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),(R Z4753 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5735 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6744,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,Z7568,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7701,Z88⟩,⟨(R Z1075 u81 81),(R (R Z4929 u76 76) u103 103),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨Z2977,Z6883,Z2977,Z2977⟩⟩,⟨⟨(R u24 Z365 24),(R Z3980 u72 72),Z7836,(R u24 Z365 24)⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨(R Z2240 u111 111),Z6338,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3115,Z7076,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z5456 u103 103),Z1500,Z1500⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6623,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3254 127),Z7333,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4778 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1817 u103 103),(R Z5823 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6782,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3505,Z7600,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3769,Z7730,(R u36 Z157 36)⟩,⟨Z1174,(R Z4989 u76 76),Z1174,Z1174⟩,⟨Z2152,Z6122,Z2152,Z2152⟩,⟨(R Z3015 u90 90),Z6968,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4049 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z5191 u120 120),Z1394,Z1394⟩,⟨(R u112 Z2280 112),Z6458,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3152 127),Z7113,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R (R Z4640 u103 103) u120 120),Z689,Z689⟩,⟨(R u86 Z1535 86),Z5601,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),Z6690,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7375,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z940,(R Z4831 u72 72),Z940,Z940⟩,⟨(R Z1893 u38 38),Z5856,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6820,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7637,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7662,(R u1 Z18 1)⟩,⟨Z978,(R (R Z4881 u72 72) u103 103),Z978,Z978⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5994,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2821 63),Z6844,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7761,(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2177,Z6243,Z2177,Z2177⟩,⟨(R u127 Z3063 127),Z6998,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4164,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,⟨Z3208,Z7136,Z3208,Z3208⟩⟩,⟨⟨Z722,(R (R Z4736 u72 72) u76 76),Z722,Z722⟩,⟨Z1645,(R Z5695 u120 120),Z1645,Z1645⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6728,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7684,(R u1 Z42 1)⟩,⟨(R Z1021 u88 88),(R Z4906 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,Z6038,Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z6871,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3877,Z7790,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1292 26),Z5100,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2212,Z6287,Z2212,Z2212⟩,⟨Z3100,Z7034,Z3100,Z3100⟩⟩,⟨⟨Z581,Z4424,Z581,Z581⟩,⟨Z1471,Z5437,Z1471,Z1471⟩,⟨(R u112 Z2387 112),Z6587,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u63 Z3233 63),Z7165,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4761 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z5741,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),Z6764,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7576,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7709,(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),(R Z4935 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2140,Z6087,Z2140,Z2140⟩,⟨(R u26 Z2984 26),Z6897,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z406,(R Z4000 u72 72),Z7841,Z406⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨Z2245,Z6406,Z2245,Z2245⟩,⟨Z3119,Z7081,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4524 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R Z5461 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),Z6659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z7340,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1826 36),(R (R Z5829 u103 103) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2706 49),Z6790,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7611,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3793,Z7735,(R u36 Z161 36)⟩,⟨(R Z1180 u88 88),(R Z5000 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨(R u63 Z3019 63),Z6973,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4072 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1398 26),Z5215,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2301,Z6486,Z2301,Z2301⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4656,Z694,Z694⟩,⟨Z1542,(R Z5630 u103 103),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6699,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7392,Z3319,Z3319⟩⟩,⟨⟨Z949,(R Z4836 u72 72),Z949,Z949⟩,⟨(R u102 Z1906 102),(R Z5872 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2764,Z6825,Z2764,Z2764⟩,⟨Z3579,Z7641,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7666,(R u65 Z23 65)⟩,⟨(R u24 Z988 24),(R Z4887 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1998 u40 40),Z6007,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6848,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3859,Z7765,Z247⟩,⟨(R u26 Z1242 26),Z5061,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2181,Z6254,Z2181,Z2181⟩,⟨Z3082,Z7006,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z524 15),Z4184,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1438,(R Z5295 u120 120),Z1438,Z1438⟩,⟨(R Z2373 u38 38),Z6546,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3215,Z7142,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R Z5705 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z6735,Z2594,Z2594⟩,⟨Z3403,Z7456,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3688,Z7689,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1046 u22 22),(R Z4915 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6050,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6875,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7794,(R u15 Z309 15)⟩,⟨(R u26 Z1300 26),Z5125,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨Z3107,Z7057,Z3107,Z3107⟩⟩,⟨⟨Z587,Z4448,Z587,Z587⟩,⟨Z1480,Z5442,Z1480,Z1480⟩,⟨(R u102 Z2391 102),Z6595,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3241 63),Z7169,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4766 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z5746,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),Z6771,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3460,Z7585,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z7721,(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4955 u76 76),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2144,Z6094,Z2144,Z2144⟩,⟨Z2997,Z6927,Z2997,Z2997⟩⟩,⟨⟨Z429,(R Z4008 u72 72),Z7846,Z429⟩,⟨Z1375,(R Z5175 u120 120),Z1375,Z1375⟩,⟨Z2252,Z6430,Z2252,Z2252⟩,⟨Z3123,Z7102,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z658 79),(R Z4544 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R Z5491 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2514 49),Z6674,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z7351,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z4806 u72 72),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u36 Z1833 36),(R (R Z5836 u103 103) u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),Z6808,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3545,Z7626,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3803,Z7739,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),(R Z5010 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2165,Z6150,Z2165,Z2165⟩,⟨(R u63 Z3031 63),Z6978,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z472,(R Z4096 u76 76),Z472,Z472⟩,⟨Z1402,Z5236,Z1402,Z1402⟩,⟨Z2327,Z6495,Z2327,Z2327⟩,⟨Z3175,Z7122,Z3175,Z3175⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5641,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7422,Z3325,Z3325⟩⟩,⟨⟨Z953,(R (R Z4846 u72 72) u120 120),Z953,Z953⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5959,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6829,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3595,Z7647,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,Z7676,(R u65 Z28 65)⟩,⟨(R u82 Z1000 82),(R Z4893 u72 72),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨(R u24 Z2874 24),Z6853,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,Z7771,(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,Z5071,Z1280,Z1280⟩,⟨Z2185,Z6271,Z2185,Z2185⟩,⟨Z3091,Z7024,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4320,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5301,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2378 112),Z6558,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3222,Z7150,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6739,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z7481,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,Z7695,(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R Z4922 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,Z6063,Z2131,Z2131⟩,⟨Z2965,Z6879,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7815,(R u79 Z343 79)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z5135 u120 120),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2231,Z6314,Z2231,Z2231⟩,⟨Z3111,Z7066,Z3111,Z3111⟩⟩,⟨⟨Z591,Z4468,Z591,Z591⟩,⟨Z1495,Z5449,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6611,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7304,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4772 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,(R Z5818 u103 103),Z1811,Z1811⟩,⟨Z2682,Z6776,Z2682,Z2682⟩,⟨Z3467,Z7592,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,Z7726,(R u65 Z130 65)⟩,⟨(R u24 Z1135 24),(R Z4965 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2148,Z6106,Z2148,Z2148⟩,⟨Z3008,Z6943,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z441 65),(R Z4032 u72 72),Z7851,(R u65 Z441 65)⟩,⟨Z1389,Z5181,Z1389,Z1389⟩,⟨(R u36 Z2262 36),Z6450,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨(R u86 Z1528 86),(R Z5500 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2524 49),Z6682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7360,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,(R Z4811 u72 72),Z922,Z922⟩,⟨Z1871,(R Z5850 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,Z7632,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3814,Z7746,(R u1 Z195 1)⟩,⟨(R u24 Z1200 24),(R Z5036 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2169,Z6159,Z2169,Z2169⟩,⟨(R u127 Z3045 127),Z6982,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z481,(R Z4113 u76 76),Z481,Z481⟩,⟨(R u26 Z1406 26),Z5247,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2343 u111 111),Z6515,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,Z7126,Z3195,Z3195⟩⟩,⟨⟨Z709,(R Z4700 u120 120),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5652,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7429,Z3351,Z3351⟩⟩,⟨⟨(R Z965 u81 81),(R Z4853 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1957 102),Z5971,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6834,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3615,Z7651,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35473 ok35473)

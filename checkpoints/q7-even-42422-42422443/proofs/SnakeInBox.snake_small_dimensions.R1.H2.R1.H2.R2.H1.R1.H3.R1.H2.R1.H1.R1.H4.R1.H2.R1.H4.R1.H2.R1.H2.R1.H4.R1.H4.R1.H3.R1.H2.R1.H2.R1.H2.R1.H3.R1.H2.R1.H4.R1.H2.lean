import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s23949 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891930814890000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 401451) (lf 1117015860944044056) (lf 401451) (lf 401451)) (node (lf 134704470319301) (lf 882795693293994020) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114389) (lf 8707628904894762926116) (lf 16712114389) (lf 16712114389))) (node (node (lf 702640716170477700) (lf 954870335063883822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466533) (lf 7600923341861002149928) (lf 1466533) (lf 1466533)) (node (lf 1794261) (lf 1062957277017636932) (lf 1794261) (lf 1794261)) (node (lf 16980549869) (lf 118753162035248) (lf 16980549869) (lf 16980549869))) (node (node (lf 12282159251) (lf 1080983770423492698) (lf 12282159251) (lf 12282159251)) (node (lf 140750441922720) (lf 8265105217603160948794) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906709733) (lf 91262686642184) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 1098997064119550032) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 8043744265628499492880) (lf 6509830169) (lf 6509830169)) (node (lf 1613965) (lf 9298276037806919712880) (lf 1613965) (lf 1613965)) (node (lf 7584211023) (lf 801717702841729036) (lf 7584211023) (lf 7584211023)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 107215269134360) (lf 1409359877) (lf 1409359877)) (node (lf 892965) (lf 9150368772665060474908) (lf 892965) (lf 892965)) (node (lf 103367511432038939215052822) (lf 122606687223846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 8560262117887677497380) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 878307492936286266) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 8855446054063609479208) (lf 12282388647) (lf 12282388647)) (node (lf 778331) (lf 1044957722653294666) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1044932977064804402) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 864770297587499024) (lf 3959644171) (lf 3959644171)) (node (lf 5839118407) (lf 8043744292016778559552) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 129749620228104) (lf 6912794663) (lf 6912794663)) (lf 3227943)) (node (node (lf 1466531) (lf 954848888546885656) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 122606552645640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 1044912086343876620) (lf 62129722695761) (lf 62129722695761)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 837759151358033948) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 1044928579018416170) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018101) (lf 1044928579018031146) (lf 17249018101) (lf 17249018101))) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 3959840795) (lf 7822347324439237607470) (lf 3959840795) (lf 3959840795)) (node (lf 1153045214564909216) (lf 1098997064119607384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 9002920942854914785348) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 7084306408210998558736) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047159879) (lf 8265105228598277226574) (lf 7047159879) (lf 7047159879)) (node (lf 7584161833) (lf 972886377069330440) (lf 7584161833) (lf 7584161833)) (lf 3506487)) (node (node (lf 8486322024707362447522) (lf 1135002771930857496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 127558314950664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 945837291111579668) (lf 140753663541484) (lf 140753663541484)) (lf 3375485))) (node (node (node (lf 5033271307) (lf 837761900606865448) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 9298167905236374257692) (lf 7583703057) (lf 7583703057)) (node (lf 136903762043093) (lf 1004410480989077554) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980599027) (lf 9003074050948594499626) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 981901280086278228) (lf 15944596496403) (lf 15944596496403)) (node (lf 1024059) (lf 7822284278442500816950) (lf 1024059) (lf 1024059)) (node (lf 1990891) (lf 1098955282677071880) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 9002920943954426413126) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 7084387473004291375120) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 9298167936022699835476) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 666609713886167052) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 11342766245) (lf 963886874261880856) (lf 11342766245) (lf 11342766245)) (node (lf 64327403610195) (lf 1044957718492545036) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 972858889278717972) (lf 16309182643) (lf 16309182643)) (lf 878287698908119056)))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 2885984269) (lf 1135043453861691416) (lf 2885984269) (lf 2885984269)) (node (lf 14564368533) (lf 972882533879054372) (lf 14564368533) (lf 14564368533)) (node (lf 2023543) (lf 945846087204601892) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 1135014320159031342) (lf 5301723147) (lf 5301723147)) (node (lf 16443138197) (lf 9150449844055423057960) (lf 16443138197) (lf 16443138197)) (node (lf 1843413) (lf 1099000917779185732) (lf 1843413) (lf 1843413)) (node (lf 1056863) (lf 1062964968028782640) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1080987066810892384) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 93461709930504) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 8560262143176444936274) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 8265123208911926280208) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 105015306608690) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 972854491231944716) (lf 16175194347) (lf 16175194347)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 117660831105048) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 7084387479601361141788) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116164807) (lf 1062954526560845862) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 1044926379994775590) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 44533509398541) (lf 1008908582051905594) (lf 44533509398541) (lf 44533509398541)) (node (lf 1581239) (lf 9298275998224501112872) (lf 1581239) (lf 1581239)) (node (lf 1827035) (lf 129757338239056) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8560262125584258891826) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1116971880478343184) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 8265123235300205346880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 945853783786012680) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 15369314469) (lf 783718697226534936) (lf 15369314469) (lf 15369314469)) (node (lf 62128917192783) (lf 14965669896) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8707809035685718540300) (lf 62129454063665) (lf 62129454063665)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 8855364982673246896156) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882073) (lf 122608700391472) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185305) (lf 8707664936990316838954) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 8265096203806836424750) (lf 67623924949035) (lf 67623924949035)) (node (lf 843843) (lf 1099005860212703327) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 1062957271447371844) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 8855193839290336739344) (lf 270359) (lf 270359)) (node (lf 7047094341) (lf 8855446074954330406990) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803301) (lf 118753162035208) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 1384489) (lf 927847081589604376) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 1004384090159480844) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1098959680723877908) (lf 7852679251) (lf 7852679251)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 963877533915988008) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 6862972514117985091624) (lf 62126769446929) (lf 62126769446929)) (node (lf 1117015867454570708) (lf 891820484734795844) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846315739) (lf 891820483057057840) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 1117009268907638868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389140509) (lf 8265096208204882935862) (lf 8389140509) (lf 8389140509)) (node (lf 1597603) (lf 891794094777597960) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 1098987168514834502) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 8043645186436697161744) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 8855419057754612645974) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 7305649320498383061004) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 127554691580068) (lf 1117009263874179096) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135158293) (lf 882786897200971796) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867109) (lf 8707836061681529323540) (lf 68727597867109) (lf 68727597867109)) (lf 878294295977984016)))) (node (node (node (node (lf 1335431) (lf 89620666875928) (lf 1335431) (lf 1335431)) (node (lf 7315218445) (lf 8855193845887406506012) (lf 7315218445) (lf 7315218445)) (node (lf 14295802005) (lf 1044957720103157796) (lf 14295802005) (lf 14295802005)) (node (lf 7986667575) (lf 1098968476816900132) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 954870335600754742) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 8855364989270316662824) (lf 16443023509) (lf 16443023509)) (node (lf 16980385949) (lf 1004421477447696454) (lf 16980385949) (lf 16980385949)) (node (lf 974943) (lf 1098997064119550000) (lf 974943) (lf 974943))) (node (node (lf 48929945329673) (lf 1135030264486920288) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1044928579017981960) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 15100813457) (lf 8855446040869469945872) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 118760074371160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 7748434228663000907788) (lf 16040943823) (lf 16040943823)) (lf 3178861))) (node (node (node (lf 10000375941) (lf 138546786885656) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943849737030778894) (lf 9150422815860589019164) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 882810541734133802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417176) (lf 8707745999584586399782) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 82209907429036952849072136) (lf 1135009371618508858) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711688375) (lf 7084387489496965791790) (lf 16711688375) (lf 16711688375)) (node (lf 12987084341976450662480) (lf 1062964968028889170) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1958079) (lf 7748524331441874059332) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 7084252365015470014480) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 30239724199943) (lf 1080956277062172696) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223377) (lf 122608834625544) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991998988336) (lf 9002983962463372509196) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408249))) (node (node (node (lf 891803995751956615) (lf 1008913529384468508) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35737416622097) (lf 9298113862040845713436) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120901717) (lf 14965932080) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 981897981551394894) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 8265123225404600696878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 738667307118723080) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 8560262135479863541828) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 6862972500923845558288) (lf 188431) (lf 188431)) (node (lf 7046995977) (lf 8043744303011894837332) (lf 7046995977) (lf 7046995977)) (node (lf 9150666052579048063144) (lf 972892974139195400) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227973)) (node (node (lf 26940786663433) (lf 1080969471201902616) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 882782499154460684) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691)) (lf 3506559))) (node (node (node (lf 13624500363) (lf 1080956280485314600) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 8264925063722461151272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 122608700489796) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 1044942872669356080) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408787) (lf 1008923977362178134) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 9150566945342316298294) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 747687700647411720) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 9002983994349209714758) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 7822347307946563190800) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533805) (lf 8707601870102859120652) (lf 8389533805) (lf 8389533805)) (lf 3424599)) (node (node (lf 102816082649227) (lf 1080981565829988376) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 122605479264276) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 8560036937906308562980) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 837759150552727568)))) (node (node (node (node (lf 1597579) (lf 107214061027352) (lf 1597579) (lf 1597579)) (node (lf 401421) (lf 7600842270470639566876) (lf 401421) (lf 401421)) (node (lf 1761367) (lf 1098968476817285156) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8707755005684329529380) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 1080971125167358006) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 8043744278822639026216) (lf 65424633258023) (lf 65424633258023)) (node (lf 2072733) (lf 1098987168514752575) (lf 2072733) (lf 2072733)) (node (lf 2105591) (lf 882803388868755506) (lf 2105591) (lf 2105591))) (node (node (lf 10330573015638421454856) (lf 702640708586242064) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15369674949) (lf 8265096213702441074752) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 5369102344) (lf 7449944167) (lf 7449944167)) (lf 3260709)) (node (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 81370235961352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 8707754992490189996044) (lf 16040714415) (lf 16040714415)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 878294296783290396) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 7896071240443822080028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 105014769614890) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 882798990016774186) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731948684) (lf 963877535526600768) (lf 9731948684) (lf 9731948684)) (node (lf 16711688361) (lf 8265006131814288850990) (lf 16711688361) (lf 16711688361)) (node (lf 106390194929471083827036192) (lf 1044957723592818776) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 9002902928456405270596) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946329101) (lf 9297861653864642740240) (lf 1946329101) (lf 1946329101)) (node (lf 4765294601) (lf 8043735292514105196622) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642341) (lf 1044942872669356040) (lf 66528037642341) (lf 66528037642341)) (lf 3326259)) (node (node (lf 127005338443943) (lf 954858784151683096) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 118760074313736) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 7969759133148945661972) (lf 141303419347177) (lf 141303419347177)) (lf 3506553))) (node (node (node (lf 2751602697) (lf 1116999920441557020) (lf 2751602697) (lf 2751602697)) (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 6510288921) (lf 129755190755376) (lf 6510288921) (lf 6510288921)) (node (lf 8255332411) (lf 1044928579018293290) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 1080977173353726030) (lf 14161240211) (lf 14161240211)) (node (lf 532539) (lf 9298167915131978907694) (lf 532539) (lf 532539)) (node (lf 1925351) (lf 76971182751752) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 9003056050843736145988) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 8855220860888101011472) (lf 1319067) (lf 1319067)) (node (lf 7047159817) (lf 8855419056655101018196) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621449384) (lf 1062968266563715080) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424585)) (node (node (lf 57727649128485) (lf 963883575726948376) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206032956583854226) (lf 945832893937762316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 7748524305053594992660) (lf 16577880275) (lf 16577880275)) (lf 116561319460899))) (node (node (node (lf 9731940491) (lf 1135014319756378152) (lf 9731940491) (lf 9731940491)) (node (lf 16308986035) (lf 8855256902879259574312) (lf 16308986035) (lf 16308986035)) (node (lf 16846119123) (lf 1004421477313478724) (lf 16846119123) (lf 16846119123)) (node (lf 14020102025499227619436) (lf 972886377069330480) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 954848892909928580) (lf 1008926174237950042) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 90165322481672) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 1062964968028782672) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 8043735258429244735504) (lf 2214830097) (lf 2214830097)) (node (lf 1941707) (lf 9298167939321234718810) (lf 1941707) (lf 1941707)) (node (lf 16175177957) (lf 765688907835981836) (lf 16175177957) (lf 16175177957)) (lf 3318163)) (node (node (lf 1053937981793255562) (lf 1080983764853276696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311307530389) (lf 1044957719029415956) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662549) (lf 7305676355290286866468) (lf 16443662549) (lf 16443662549)) (lf 927831143100301328))))) (node (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 3288686605) (lf 1135030259721961496) (lf 3288686605) (lf 3288686605)) (node (lf 117112149942421) (lf 1004410480049553444) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 882795691481890852) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 1466517) (lf 7822284270745919422504) (lf 1466517) (lf 1466517)) (node (lf 14698586269) (lf 1062957271447494724) (lf 14698586269) (lf 14698586269)) (node (lf 1153060609606975724) (lf 127550328799280) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642899) (lf 1117012562409111587) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 8265123232001670463546) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 882796790993436680) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1062977062656868432) (lf 3408153) (lf 3408153))) (node (node (lf 4362346513) (lf 8265105194513416765456) (lf 4362346513) (lf 4362346513)) (node (lf 15906414733) (lf 105013293342740) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 891789696731316236) (lf 7584210991) (lf 7584210991)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 113262784528408) (lf 2483101701) (lf 2483101701)) (node (lf 7315169293) (lf 9297942725255005323292) (lf 7315169293) (lf 7315169293)) (node (lf 119311441748167) (lf 1004418176765280294) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 8707836070477622345764) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 927843788759089210) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282290327) (lf 9150593959243499175976) (lf 12282290327) (lf 12282290327)) (node (lf 778327) (lf 122610042732624) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1062947375842721842) (lf 2056431) (lf 2056431))) (node (node (lf 6107127819) (lf 954842291477086224) (lf 6107127819) (lf 6107127819)) (node (lf 6912860231) (lf 8265105220901695832128) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 134148203610120) (lf 16040927463) (lf 16040927463)) (lf 3260711)) (node (node (lf 1351717) (lf 981870486713761816) (lf 1351717) (lf 1351717)) (node (lf 6510223439) (lf 122606686879752) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 1062926485121794060) (lf 62129722695729) (lf 62129722695729)) (lf 3539313))) (node (node (node (lf 2617319431) (lf 878304192388087836) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 9298023790048298139676) (lf 3288719401) (lf 3288719401)) (node (lf 53332287348761) (lf 1062954526829281322) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 1062942977795948586) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812111379) (lf 1080971125838446656) (lf 1812111379) (lf 1812111379)) (node (lf 8254873651) (lf 8265069182209072152622) (lf 8254873651) (lf 8254873651)) (node (lf 843877) (lf 1062977068226936936) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 945863679390908484) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 7600815242275805528080) (lf 10805813397) (lf 10805813397)) (node (lf 5973270537) (lf 8265123242996786741326) (lf 5973270537) (lf 5973270537)) (node (lf 8121032745) (lf 1044943972181000200) (lf 8121032745) (lf 8121032745)) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 864791188308672536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 129749620613128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 972858889278455828) (lf 140753663541480) (lf 140753663541480)) (lf 3391869))) (node (node (node (lf 5033287691) (lf 864783498371137576) (lf 5033287691) (lf 5033287691)) (node (lf 35737416572945) (lf 9150666010240467468316) (lf 35737416572945) (lf 35737416572945)) (node (lf 136904298930391) (lf 972875382422962226) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 97861903990832) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 1008922875703066708) (lf 46730922074131) (lf 46730922074131)) (node (lf 8389091357) (lf 8855301946572114755638) (lf 8389091357) (lf 8389091357)) (node (lf 1925315) (lf 738671705165299720) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 972886377069412422) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 8264979093723850162192) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 9150666041026793046100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726059) (lf 6272631652368769122316) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 128104447402149) (lf 981901273039798296) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933972369429) (lf 1062926485121916940) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 1044916484390387732) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 756683904920084496)))) (node (node (node (node (lf 1597573) (lf 1116999919636250640) (lf 1597573) (lf 1597573)) (node (lf 7315218469) (lf 6420223628153316507676) (lf 7315218469) (lf 7315218469)) (node (lf 134704738771141) (lf 972867685841567780) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147479) (lf 972867685371478052) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 864791194952532022) (lf 5301723143) (lf 5301723143)) (node (lf 1351829) (lf 9298023796645367906344) (lf 1351829) (lf 1351829)) (node (lf 16980386005) (lf 122608834707526) (lf 16980386005) (lf 16980386005)) (node (lf 1056831) (lf 1098993765584617520) (lf 1056831) (lf 1056831))) (node (node (lf 13745439023113) (lf 1080987068958376032) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 7822347334334842257472) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 882798990016725000) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8707908156658962727000) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 8855419019271705673744) (lf 12953329821) (lf 12953329821)) (node (lf 61028331806795) (lf 107764958093380) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 1044912086343614476) (lf 16175194343) (lf 16175194343)) (lf 3260771))) (node (node (node (lf 2483200005) (lf 123158389325848) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 7600896313666168111132) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 1099000915765919782) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 1062940778772693030) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44533509398537) (lf 1008913531397734458) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499305) (lf 7084369475098456277038) (lf 1499305) (lf 1499305)) (node (lf 1827031) (lf 972892974609006674) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 8707908135768241799218) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 1134986279256260624) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 9298140903429819285568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 1044932977064558600) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 1026913085091496068) (lf 864783491727163416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412305) (lf 107758515421192) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 9002956940865608237068) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 954870333855924252) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 9298086840443081441308) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288981) (lf 111057050353712) (lf 6510288981) (lf 6510288981)) (node (lf 17249018089) (lf 9002812842170206535722) (lf 17249018089) (lf 17249018089))) (node (node (lf 10134659219) (lf 1135014321366990912) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 8855392014166615818286) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 1099005867393450088) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 1098986069003206724) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 9150341744470226436112) (lf 778273) (lf 778273)) (node (lf 5436383241) (lf 9150593980134220103758) (lf 5436383241) (lf 5436383241)) (node (lf 132506789388457) (lf 127550328799240) (lf 132506789388457) (lf 132506789388457)) (lf 3522881)) (node (node (lf 26940786663461) (lf 954868679756480536) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 1004393985764278284) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 7305793440084505690132) (lf 7852679219) (lf 7852679219)) (lf 3383707))) (node (node (node (lf 11476787339) (lf 981891932425502760) (lf 11476787339) (lf 11476787339)) (node (lf 91882494649641645491159056) (lf 7084333443002902364200) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136354006221012) (lf 1004411581708681284) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846315707) (lf 107757508788272) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 1135023667417153620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1024029) (lf 8855392018564662329398) (lf 1024029) (lf 1024029)) (node (lf 8929278100447367282850) (lf 81369229328392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 7969939304621831503942) (lf 3244303) (lf 3244303))) (node (node (lf 1237135) (lf 8855301925681393827856) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 9150566962934502342742) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 738667310071709708) (lf 15772246187) (lf 15772246187)) (lf 3227987)) (node (node (lf 1400875) (lf 1135023662652096536) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 1004410478975811604) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 8707908119275567382548) (lf 68727597867093) (lf 68727597867093)) (lf 783715955024183312)))) (node (node (node (node (lf 1597575) (lf 107212852920344) (lf 1597575) (lf 1597575)) (node (lf 401445) (lf 9150341751067296202780) (lf 401445) (lf 401445)) (node (lf 16443416725) (lf 1062954526426628132) (lf 16443416725) (lf 16443416725)) (node (lf 16712130803) (lf 882795692287361060) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 981891933365026870) (lf 9731956871) (lf 9731956871)) (node (lf 134152365310100) (lf 9150512894450206359592) (lf 134152365310100) (lf 134152365310100)) (node (lf 2072789) (lf 1044943972181205062) (lf 2072789) (lf 2072789)) (node (lf 909407) (lf 1062977062656868400) (lf 909407) (lf 909407))) (node (node (lf 84628054144109948558278664) (lf 1117024662070427760) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1062942977795899400) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 15101075617) (lf 9150593946049359642640) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 127558314950719) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 882782498147827724) (lf 16040943791) (lf 16040943791)) (lf 3244397))) (node (node (node (lf 11074117765) (lf 138546787147800) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 882798991828877354) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710125199448) (lf 972868784883367974) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 82209907429036952849055752) (lf 1135014320964337722) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1581225) (lf 8264979110216524578862) (lf 1581225) (lf 1581225)) (node (lf 12986944728738332016672) (lf 1062972121699680338) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 9445859000902036996286) (lf 7969885260326791331908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 7600761199080276983824) (lf 14698373275) (lf 14698373275)) (node (lf 5436399685) (lf 9150666030031676768320) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 909834881834975240) (lf 1908841) (lf 1908841)) (lf 3195187)) (node (node (lf 56628540203047) (lf 1116985074618007576) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583965201) (lf 111057050353672) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 8707908114877520871436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3424633))) (node (node (node (lf 1677795335) (lf 1080953531236483100) (lf 1677795335) (lf 1677795335)) (node (lf 62126769446959) (lf 8043744272225569259548) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973385241) (lf 118753631862832) (lf 5973385241) (lf 5973385241)) (node (lf 8389615707) (lf 8707746001783609655338) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1008919577168183374) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 9150566940944269787182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 765688905285599240) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 8707836088069808390212) (lf 17249018049) (lf 17249018049))) (node (node (lf 516119) (lf 7084333429808762830864) (lf 516119) (lf 516119)) (node (lf 7047159889) (lf 8265105231896812109908) (lf 7047159889) (lf 7047159889)) (node (lf 1080992019110461608) (lf 1062964968028782600) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741)) (node (node (lf 57727649128487) (lf 1116998268757737496) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056162730178) (lf 1004410478438940684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 8560172037099036901396) (lf 16846332147) (lf 16846332147)) (lf 3539327))) (node (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 8855220874082240544808) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 945863680263340100) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 1062957271447273520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 1080981571400237142) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 7600923351756606799930) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 765702099425329160) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 8707908146763358076998) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 8043708236831480463376) (lf 1826959) (lf 1826959)) (node (lf 1663173) (lf 9298167937122211463254) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 765688905688498188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 129205167055019) (lf 1117010363385823256) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564368595) (lf 945837291984273428) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028083) (lf 8707610890496253411364) (lf 139104933028083) (lf 139104933028083)) (lf 878304191582781456)))) (node (node (node (node (lf 1335443) (lf 107214597963800) (lf 1335443) (lf 1335443)) (node (lf 892977) (lf 7822203199355556839452) (lf 892977) (lf 892977)) (node (lf 48934106587207) (lf 860280998456541222) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1044925280483409956) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 1116999922186387510) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 8265123222106065813544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1135030266031145116) (lf 1099000917913403462) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 2105583) (lf 8560172053591711318066) (lf 2105583) (lf 2105583))) (node (node (lf 10330573015638421438472) (lf 756683904919994384) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14295801989) (lf 8855392024062220468288) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 115454224236552) (lf 7986815079) (lf 7986815079)) (lf 3309861)) (node (node (lf 1351843) (lf 783712100156669976) (lf 1351843) (lf 1351843)) (node (lf 999912930287337614) (lf 122605478772744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 9002920912068589207564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 783715955829489692) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 8043645193033766928412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401685) (lf 972882534281707562) (lf 5973401685) (lf 5973401685)) (node (lf 16712130793) (lf 891806189405732906) (lf 16712130793) (lf 16712130793))) (node (node (lf 87970662170764) (lf 981891934036115520) (lf 87970662170764) (lf 87970662170764)) (node (lf 136352328237224) (lf 8855301942174068244526) (lf 136352328237224) (lf 136352328237224)) (node (lf 17248821465) (lf 1062968272133914712) (lf 17248821465) (lf 17248821465)) (node (lf 8658034801) (lf 909834882237677636) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 6420223621556246741008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5973352519) (lf 8265096221399022469198) (lf 5973352519) (lf 5973352519)) (node (lf 8121032805) (lf 1062957271447273480) (lf 8121032805) (lf 8121032805)) (lf 3359031)) (node (node (lf 100617059360903) (lf 1008901980485435416) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 118753631862792) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 8707628896098669903892) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539321))) (node (node (node (lf 2751668233) (lf 1134996726765027356) (lf 2751668233) (lf 2751668233)) (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769369) (lf 129749620613168) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255266907) (lf 1062942977796210730) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 1135020368882270286) (lf 14161436819) (lf 14161436819)) (node (lf 4362559517) (lf 9150666020136072118318) (lf 4362559517) (lf 4362559517)) (node (lf 1990887) (lf 972854491231649800) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 9003074065242245660740) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 9150368766067990708240) (lf 1319063) (lf 1319063)) (node (lf 12101532535098593296392) (lf 9150566961834990714964) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7315742795) (lf 1098997064119549960) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 57727112224777) (lf 981897974504865816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 972882532268441612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 9002902902068126203924) (lf 16577880243) (lf 16577880243)) (lf 89619861536784))) (node (node (node (lf 86321394720901) (lf 837765199141748782) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 7084387486198430908456) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569883) (lf 1044942872669356095) (lf 14698569883) (lf 14698569883)) (node (lf 16980599029) (lf 1044943972181000240) (lf 16980599029) (lf 16980599029))) (node (node (lf 3691192343) (lf 1008926176385433690) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 9298023806540972556346) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 972867685371379720) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 1098993765584617552) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 8265096187314162008080) (lf 6509830173) (lf 6509830173)) (node (lf 1663117) (lf 9150666044325327929434) (lf 1663117) (lf 1663117)) (node (lf 16980517101) (lf 7969759128750899150860) (lf 16980517101) (lf 16980517101)) (lf 3375457)) (node (node (lf 1053944578863022218) (lf 1117012562409111576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916741) (lf 1004393987374891044) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 765702101975515172) (lf 139104933028069) (lf 139104933028069)) (lf 927848735286345744))))) (node (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 7315267627) (lf 1117024657037197336) (lf 7315267627) (lf 7315267627)) (node (lf 14564368581) (lf 891817740586237988) (lf 14564368581) (lf 14564368581)) (node (lf 16443547861) (lf 891802890870849572) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154255887) (lf 1080971124630487086) (lf 3154255887) (lf 3154255887)) (node (lf 2007219) (lf 8265006128515753967656) (lf 2007219) (lf 2007219)) (node (lf 2072795) (lf 1062972120760156228) (lf 2072795) (lf 2072795)) (node (lf 1056887) (lf 129749620490288) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 1117012562409111619) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9150566947541339553850) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 91264834125832) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 1099005860212703312) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 8855401004873196158992) (lf 6509830161) (lf 6509830161)) (node (lf 1941645) (lf 122606687084582) (lf 1941645) (lf 1941645)) (node (lf 7449960495) (lf 76971183046668) (lf 7449960495) (lf 7449960495)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 116561319460888) (lf 4630585349) (lf 4630585349)) (node (lf 892941) (lf 7084369465202851627036) (lf 892941) (lf 892941)) (node (lf 135804250415303) (lf 1004421475300212774) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621122665) (lf 8707908128071660404772) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 26939175837705) (lf 927848738104918074) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388711) (lf 9150666016837537234984) (lf 16577388711) (lf 16577388711)) (node (lf 778319) (lf 127550328922192) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1098976173398556722) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 1008885487810838544) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 8855401031261475225664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 882803388063301640) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 10773348921001831055364) (lf 1080949679992307736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 12818186248) (lf 7583965263) (lf 7583965263)) (node (lf 70926084186193) (lf 1098955282677628940) (lf 70926084186193) (lf 70926084186193)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 864780749122306076) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 8043708243428550230044) (lf 4362477615) (lf 4362477615)) (node (lf 8120901719) (lf 107764957872176) (lf 8120901719) (lf 8120901719)) (node (lf 16712114409) (lf 7231925411090868355114) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 3422724115) (lf 3422724115)) (node (lf 8254873643) (lf 9298086850338686091310) (lf 8254873643) (lf 8254873643)) (node (lf 876647) (lf 1062977062656868447) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 972885277557784644) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312397) (lf 7822176171160722800656) (lf 10537312397) (lf 10537312397)) (node (lf 7047012361) (lf 9150566958536455831630) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803303) (lf 1062958370958917640) (lf 136905372803303) (lf 136905372803303)) (lf 3440961)) (node (node (lf 8486322021408760414342) (lf 954863182198259736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 134148203995144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663525096) (lf 1044916484390125588) (lf 140753663525096) (lf 140753663525096)) (lf 3416479))) (node (node (node (lf 5033517067) (lf 878307491728326696) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446953) (lf 9298239962830412316700) (lf 62126769446953) (lf 62126769446953)) (node (lf 1117015867454570708) (lf 1044932977064927282) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980599003) (lf 1044932977064558640) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 1008922877850550356) (lf 46731190542357) (lf 46731190542357)) (node (lf 532509) (lf 9150449851752004452406) (lf 532509) (lf 532509)) (node (lf 1925283) (lf 81367081844744) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1044943972181082182) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 9297996761853464100880) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 9298239993616737894484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 738667307924226060) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 15637749927) (lf 1008922871206674456) (lf 15637749927) (lf 15637749927)) (node (lf 64327135158341) (lf 1098955282677751820) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1062930883168305172) (lf 2007157) (lf 2007157)) (lf 756694357259911184)))) (node (node (node (node (lf 1138823) (lf 1134996725959720976) (lf 1138823) (lf 1138823)) (node (lf 352269) (lf 7084306414808068325404) (lf 352269) (lf 352269)) (node (lf 119311307415701) (lf 1044940127917113380) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 1044925280483147812) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 878307492667850806) (lf 5301985295) (lf 5301985295)) (node (lf 2007205) (lf 8043708250025619996712) (lf 2007205) (lf 2007205)) (node (lf 2072801) (lf 1004418178912763974) (lf 2072801) (lf 2072801)) (node (lf 1007727) (lf 1044953867785797680) (lf 1007727) (lf 1007727))) (node (node (lf 48929945346069) (lf 1117015865977405536) (lf 48929945346069) (lf 48929945346069)) (node (lf 1614019) (lf 8043708263219759530048) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 891806189405683720) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 9003056061838852423768) (lf 3440927) (lf 3440927))) (node (node (lf 15100813469) (lf 9150566924451595370512) (lf 15100813469) (lf 15100813469)) (node (lf 61028197556295) (lf 122608834625599) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1062926485121531916) (lf 16175194319) (lf 16175194319)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 131954482479128) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 8264979100320919928860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571270) (lf 105014769352746) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515480) (lf 7453367402570055188518) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 82209907356971112272592904) (lf 1080966176089964602) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 2039991) (lf 7822239238048180518958) (lf 2039991) (lf 2039991)) (node (lf 1827023) (lf 1044950569250971730) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7453376426261984362564) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 6198808649475800924176) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 8855446067257749012544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 1062947375842476040) (lf 16040911015) (lf 16040911015)) (lf 3506479)) (node (node (lf 1368103) (lf 954855485616750616) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 122608700391432) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184944) (lf 8560262104693537964044) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 26941189333009) (lf 8265096193911231774748) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526963769429) (lf 12818448432) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712016089) (lf 7305793452179133595690) (lf 16712016089) (lf 16712016089))) (node (node (lf 10403094675) (lf 954876383787122766) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 9150539919346505515054) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 1099008059235991647) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 8560235113882099269700) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 9297915697060171284496) (lf 221207) (lf 221207)) (node (lf 7047159877) (lf 9298167932724164952142) (lf 7047159877) (lf 7047159877)) (node (lf 136905372803241) (lf 129749620490248) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 22542605918217) (lf 981890277923356696) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361361107) (lf 860280996711710732) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 7453367392674450538516) (lf 7986896979) (lf 7986896979)) (lf 3408255))) (node (node (node (lf 11476885643) (lf 1008898686447255592) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 7600842277067709333544) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 909834883244310596) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250203) (lf 945863679390810160) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 981902379597906006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 8265123229802647207990) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1044916484389896200) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 9002956972751445442630) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 9150449830861283524624) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 9298140915524447191126) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 7969732107153134878732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139)) (node (node (lf 3959808043) (lf 981902372551442456) (lf 3959808043) (lf 3959808043)) (node (lf 48933972254741) (lf 891794096455729172) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936103172250681444) (lf 747687701318516772) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878297594512916496)))) (node (node (node (node (lf 1204363) (lf 107213658325016) (lf 1204363) (lf 1204363)) (node (lf 3288637453) (lf 9297915703657241051164) (lf 3288637453) (lf 3288637453)) (node (lf 134704470204565) (lf 1062939679261450276) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 8707745998485074772004) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 1008906383028650038) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 1745053) (lf 1044957722384859206) (lf 1745053) (lf 1745053)) (node (lf 115457138689183988937637950) (lf 1099005860212703280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330573015638421454868) (lf 1135039060579942512) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 107756703318024) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178789)) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 76972189384712) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 8560172032700990390284) (lf 16040911055) (lf 16040911055)) (lf 3260781))) (node (node (node (lf 13221601413) (lf 138551552344088) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 7600923335263932383260) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1044926379995037734) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970662170764) (lf 927848738507571264) (lf 87970662170764) (lf 87970662170764)) (node (lf 2040001) (lf 7600923345159537033262) (lf 2040001) (lf 2040001)) (node (lf 12987084341976450662432) (lf 1044953873624399960) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067577) (lf 8560181070686570725444) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 8043483056850111528976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5973270597) (lf 9298239982621621616704) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642343) (lf 107757508788232) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 88859811084653856798556166) (lf 864786790262095896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 14965932040) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279994892218925104) (lf 9003056020057410568204) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 1080971123422527516) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688721) (lf 8265105201110486532124) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426865689) (lf 122610042732592) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 8560181056392919564330) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 1008919579315667022) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 9298140893534214635566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 76969035268104) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 9002983993249698086980) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 7822203192758487072784) (lf 778263) (lf 778263)) (node (lf 5973352457) (lf 9150548947436481200212) (lf 5973352457) (lf 5973352457)) (node (lf 1117020816129425576) (lf 1098993765584617480) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509)) (node (node (lf 57727112241161) (lf 1135012667535654936) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043744303020015894674) (lf 1004411577950584844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 8707745989688981749780) (lf 16443662547) (lf 16443662547)) (lf 107212852977692))) (node (node (node (lf 1946296333) (lf 1116999921246863400) (lf 1946296333) (lf 1946296333)) (node (lf 16308953267) (lf 9150368779262130241576) (lf 16308953267) (lf 16308953267)) (node (lf 12765696389844703002650) (lf 1004418178778546244) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072701) (lf 1098986069003108400) (lf 2072701) (lf 2072701))) (node (node (lf 14295474325) (lf 1117010368419266646) (lf 14295474325) (lf 14295474325)) (node (lf 1581247) (lf 8265006138411358617658) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 90163174998024) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 1098989367538090058) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 8265069165716397735952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463941) (lf 8855446081551400173658) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 7231889365801174908940) (lf 16175177963) (lf 16175177963)) (lf 3391835)) (node (node (lf 837765199679471754) (lf 1135024762163740696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307530437) (lf 972858889748545556) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114419) (lf 765702099828031524) (lf 16712114419) (lf 16712114419)) (lf 864780748316999696)))) (node (node (node (node (lf 1597587) (lf 102265520603160) (lf 1597587) (lf 1597587)) (node (lf 7315267597) (lf 8264925057125391384604) (lf 7315267597) (lf 7315267597)) (node (lf 48934106587159) (lf 105014500917286) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1062939679261327396) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1135014320695902262) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 9150566937645734903848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 972888576562495562) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 945853783786258482) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 783705503086870544) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 9150539929242110165056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 118753161773064) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 1368227) (lf 864776894657298456) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 105014366601224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 945832893065330700) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 882795696851353733) (lf 819744752848519196) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1071961176664260750) (lf 8265006121918684200988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882133) (lf 972870984376451114) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 93463857463338) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10738606222) (lf 1008911880586788928) (lf 10738606222) (lf 10738606222)) (node (lf 1531963) (lf 9150449847353957941294) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 1062968266563772504) (lf 15101272225) (lf 15101272225)) (node (lf 8658034785) (lf 7748542345840383574084) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 6715371526736136437776) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094343) (lf 8855392031758801862734) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 1098986069003108360) (lf 8121098345) (lf 8121098345)) (lf 3424567)) (node (node (lf 127005875364007) (lf 1080959575597105176) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 122610042732552) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 882786895388868628) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 1135014318951071772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362477585) (lf 9298140883638609985564) (lf 4362477585) (lf 4362477585)) (node (lf 8120901657) (lf 129757338239024) (lf 8120901657) (lf 8120901657)) (node (lf 8255266875) (lf 8707836073776157229098) (lf 8255266875) (lf 8255266875))) (node (node (lf 7748434236364146507923) (lf 963886881576763476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140539) (lf 9298239972726016966702) (lf 8389140539) (lf 8389140539)) (node (lf 1892547) (lf 1044912086343319560) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 909835981749305414) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 9297942718657935556624) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1062977062656868360) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 57727649128457) (lf 1008919572671741976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 972854491702034444) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 7748542319452104507412) (lf 16846315731) (lf 16846315731)) (lf 107212047581200))) (node (node (node (lf 9731940485) (lf 864786796906020910) (lf 9731940485) (lf 9731940485)) (node (lf 133603213631667) (lf 8855274917277769089064) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1044942872669577284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 1062958370958917680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 1080983764853276707) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 8265069188806141919290) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044925280483049480) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 1044953867785797712) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 8855391997673941401616) (lf 2214797329) (lf 2214797329)) (node (lf 15906463885) (lf 9298239996915272777818) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 8560054939110678544396) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408225)) (node (node (lf 8633913991695749628042) (lf 1135026961187029016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416787) (lf 105014366699556) (lf 16443416787) (lf 16443416787)) (node (lf 16980582645) (lf 7969759141945038684196) (lf 16980582645) (lf 16980582645)) (lf 954870333050617872))))) (node (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 352293) (lf 1135039055815114776) (lf 352293) (lf 352293)) (node (lf 16443449557) (lf 1004411579561197604) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618513108) (lf 90165322580004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 1135002774548742190) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 8855301938875533361192) (lf 12013838485) (lf 12013838485)) (node (lf 1794205) (lf 1098986069003329604) (lf 1794205) (lf 1794205)) (node (lf 1056879) (lf 134148203872304) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 8855446063959214129210) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1044926379994693640) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 1099008059235991632) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 9150548910053085855760) (lf 6510092321) (lf 6510092321)) (node (lf 129755929673868) (lf 105014769737770) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 945832893065068556) (lf 7449731119) (lf 7449731119)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 117658683621400) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 8855256896282189807644) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 1044957720237375526) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077785) (lf 91264834207782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361882121) (lf 954870335869190202) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 9298239969427482083368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 127558314950736) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 8560235103986494619698) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 1080943082922508304) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 9298122889031309770816) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 97861903990792) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 11342749829) (lf 1134992876326060056) (lf 11342749829) (lf 11342749829)) (node (lf 5436465169) (lf 6375735304) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 8560235083095773691916) (lf 62129722499121) (lf 62129722499121)) (lf 3228021))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 8265069172313467502620) (lf 3288719377) (lf 3288719377)) (node (lf 5973401625) (lf 107758515421232) (lf 5973401625) (lf 5973401625)) (node (lf 16712114393) (lf 7748434245155675324458) (lf 16712114393) (lf 16712114393))) (node (node (lf 5570207763) (lf 1116999922857476160) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 7896161322331974303790) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 1062977070374420584) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1044942872669454404) (lf 17249050873) (lf 17249050873))) (node (node (lf 720662262378037388) (lf 8264898028930557345808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973352517) (lf 9298140911126400680014) (lf 5973352517) (lf 5973352517)) (node (lf 132506789404841) (lf 111056043720712) (lf 132506789404841) (lf 132506789404841)) (lf 3473729)) (node (node (lf 8486322024707295297670) (lf 954865381221548056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 666609717040283660) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 1062930883168043028) (lf 1990771) (lf 1990771)) (lf 3506557))) (node (node (node (lf 11476770955) (lf 927848736896958504) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 6715398561528040243240) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159866687700) (lf 1044957721042681906) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980598971) (lf 1098976173398310960) (lf 16980598971) (lf 16980598971))) (node (node (lf 46730922074117) (lf 1080980471888609364) (lf 46730922074117) (lf 46730922074117)) (node (lf 1024065) (lf 9298023804341949300790) (lf 1024065) (lf 1024065)) (node (lf 1990851) (lf 882786895388639240) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1062958370958999622) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 7822284257551779889168) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 8265123247394833252438) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 7231862344203410636812) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 15637749925) (lf 1080980466318344216) (lf 15637749925) (lf 15637749925)) (node (lf 46734814781461) (lf 1004393986301149204) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 1098959680724140052) (lf 68727597867123) (lf 68727597867123)) (lf 756683906732064784)))) (node (node (node (node (lf 1204359) (lf 1135014318145765392) (lf 1204359) (lf 1204359)) (node (lf 892971) (lf 7822176177757792567324) (lf 892971) (lf 892971)) (node (lf 16443416773) (lf 1044925280483532836) (lf 16443416773) (lf 16443416773)) (node (lf 7986798647) (lf 1062939679261065252) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723237347941498886) (lf 927848737836482614) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2007189) (lf 8265069178910537269288) (lf 2007189) (lf 2007189)) (node (lf 1843357) (lf 972886377539240006) (lf 1843357) (lf 1843357)) (node (lf 974959) (lf 1062968266563715120) (lf 974959) (lf 974959))) (node (node (lf 18143619751945) (lf 1135030262339436640) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 93463857414152) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 9003074085033454960744) (lf 3473695) (lf 3473695))) (node (node (lf 12953329809) (lf 9298140877041540218896) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 115461539487826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 7453286323483111211020) (lf 16175194287) (lf 16175194287)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 136352529055768) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 8855274910680699322396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191327264458147414166) (lf 122606955397162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164312) (lf 8560172046994641551398) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 82209907429036952849072140) (lf 1080971125435793466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12953510057) (lf 8264961095818015064110) (lf 12953510057) (lf 12953510057)) (node (lf 1843297) (lf 1044957723190165586) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 891820483728162884) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 6420169578360718196752) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 9150593972437638709312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1098976173398310920) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 30239724216359) (lf 981877083783626776) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096337) (lf 108858027065352) (lf 7584096337) (lf 7584096337)) (node (lf 111225344864161882050265136) (lf 8707836057283482812428) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 8855392004271011168284) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287332377) (lf 6375997488) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360920) (lf 882798990822244394) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 963883583041880142) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 9298113871936450363438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 1099008066416705644) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 9002956971651933814852) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 6715398548333900709904) (lf 778267) (lf 778267)) (node (lf 5973254153) (lf 9298239990318203011150) (lf 5973254153) (lf 5973254153)) (node (lf 1117024664621465828) (lf 134148203872264) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178821)) (node (node (lf 57727112241189) (lf 1008911876090232856) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 105012756086796) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 882786896194338836) (lf 7718199347) (lf 7718199347)) (lf 3441023))) (node (node (node (lf 13624369291) (lf 1008913530189774888) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 7822203205952626606120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354476007636) (lf 1004413780731969604) (lf 136354476007636) (lf 136354476007636)) (node (lf 16846250171) (lf 972885277557686320) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 1008923975214694486) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 8855419040162426601526) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1062930883167813640) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 8560262136579375169606) (lf 3408145) (lf 3408145))) (node (node (lf 1826967) (lf 9298023783451228373008) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 32438747488267) (lf 1008923970718318616) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327403610133) (lf 1004411578487455764) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316500) (lf 747687703466000420) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878301992559493136)))) (node (node (node (node (lf 1335435) (lf 95668450738200) (lf 1335435) (lf 1335435)) (node (lf 7315267621) (lf 7084333436405832597532) (lf 7315267621) (lf 7315267621)) (node (lf 9002984002601856041108) (lf 1062972118612672548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 9002893903664964468772) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 1008913531129298998) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 9298113868637915480104) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980287645) (lf 1062972120894373958) (lf 16980287645) (lf 16980287645)) (node (lf 2105595) (lf 1099008059235991600) (lf 2105595) (lf 2105595))) (node (node (lf 10330573011789929414664) (lf 1135043458626453624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940565910645915652) (lf 7896161332227578953792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 108856349163528) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 319523) (lf 9150666003643397701648) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 122604941836296) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 8707745985290935238668) (lf 16040911023) (lf 16040911023)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 756694358065217564) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 7822284264148849655836) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 891817740988891178) (lf 1777753) (lf 1777753)) (node (lf 16712130805) (lf 1098969576328790054) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970662170764) (lf 954870336271843392) (lf 87970662170764) (lf 87970662170764)) (node (lf 2039977) (lf 7822284274044454305838) (lf 2039977) (lf 2039977)) (node (lf 12987084341976450596896) (lf 1044953867785855064) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067569) (lf 8707755023276515573828) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 7047012421) (lf 9298276011418640646208) (lf 7047012421) (lf 7047012421)) (node (lf 8121032807) (lf 972885277557686280) (lf 8121032807) (lf 8121032807)) (lf 3277107)) (node (node (lf 96218610196615) (lf 927837185984806936) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 115455096930312) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241)) (lf 3473785))) (node (node (node (lf 1677860873) (lf 1116982328255512604) (lf 1677860873) (lf 1677860873)) (node (lf 4362477609) (lf 8265123215508996046876) (lf 4362477609) (lf 4362477609)) (node (lf 8120967257) (lf 127556167467056) (lf 8120967257) (lf 8120967257)) (node (lf 8255332443) (lf 972870983906623530) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 1080977171206242382) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 8855446057362144362542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 882782497342062600) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 8707908145663846449220) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 8264925050528321617936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047094281) (lf 8265123246295321624660) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465768) (lf 1044953867785797640) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342661)) (node (node (lf 26940786647049) (lf 954876376337989656) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929188018558074372242) (lf 122604942393356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 891794095449096212) (lf 16443662515) (lf 16443662515)) (lf 107214597963811))) (node (node (node (lf 86321394720907) (lf 1134999476013858856) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550824083) (lf 9297942731852075089960) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 972885278027612228) (lf 14698569931) (lf 14698569931)) (node (lf 8389566573) (lf 108857020432432) (lf 8389566573) (lf 8389566573))) (node (node (lf 14295408773) (lf 1135024766928781398) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 882795691481792520) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 9003074068540780544074) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 13624713357) (lf 9150593986731289870426) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091621) (lf 7305676342096147333132) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 1053944579064422562) (lf 1008926169741606936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134704738771155) (lf 1044916484390510612) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549875) (lf 7231889378995314442276) (lf 16980549875) (lf 16980549875)) (lf 878307490117713936)))) (node (node (node (node (lf 7158066364012550996100) (lf 105564055535640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303117) (lf 8855220867485170778140) (lf 303117) (lf 303117)) (node (lf 103367511432038939215151126) (lf 1004410480183771174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1098968476817162276) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 864793393975787578) (lf 13892968591) (lf 13892968591)) (node (lf 11437512784544503480342) (lf 9298140890235679752232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794719) (lf 1044946171204460618) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 972875381953134642) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 127550328537096) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 1400995) (lf 927827290380009496) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 90166329114632) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946257) (lf 972854491232206860) (lf 62129856946257) (lf 62129856946257)) (lf 3482023))) (node (node (node (lf 1105927) (lf 878301993364799516) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288983) (lf 1044940128319766570) (lf 6510288983) (lf 6510288983)) (node (lf 141303956283609) (lf 972870983906361386) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10738606220) (lf 1008913531800387648) (lf 10738606220) (lf 10738606220)) (node (lf 3959840811) (lf 9298023799943902789678) (lf 3959840811) (lf 3959840811)) (node (lf 17248821409) (lf 1062972122102333528) (lf 17248821409) (lf 17248821409)) (node (lf 8658034753) (lf 8560199085085080240196) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 6862945479326081286160) (lf 10537361557) (lf 10537361557)) (node (lf 5436399625) (lf 8043744299713359953998) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642281) (lf 108857020432392) (lf 66528037642281) (lf 66528037642281)) (lf 3473719)) (node (node (lf 6715398561535624495238) (lf 1116988373152940056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222141603906) (lf 127550328922120) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 81369229557780) (lf 132507124990184) (lf 132507124990184)) (lf 3219847))) (node (node (node (lf 1138699) (lf 878301994170105896) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 8855446047466539712540) (lf 7583834161) (lf 7583834161)) (node (lf 123709622509781) (lf 882803389875388466) (lf 123709622509781) (lf 123709622509781)) (node (lf 8255135803) (lf 8707908131370195288106) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 981901277938794580) (lf 1220629) (lf 1220629)) (node (lf 483357) (lf 9298276001523035996206) (lf 483357) (lf 483357)) (node (lf 1892515) (lf 1062926485121237000) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 7748542346939895201862) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 8855256889685120040976) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 9150593983432754987092) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 1099005860212703240) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 10920940892388331929608) (lf 1135020364117164056) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 48933972369477) (lf 1044912086343999500) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 945837291111841812) (lf 16846315699) (lf 16846315699)) (lf 734172510832263184))) (node (node (node (lf 10537279629) (lf 878307492130979886) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 9150422822457658785832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843419) (lf 1044957722250641476) (lf 1843419) (lf 1843419)) (node (lf 17249050869) (lf 115454224498736) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838921751) (lf 1080983764853276739) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705503264) (lf 8265096210403906191418) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6778560549) (lf 1062939679260966920) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 1062968266563715152) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 9150539902853831098384) (lf 4362346521) (lf 4362346521)) (node (lf 1941701) (lf 9298240000213807661152) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 8707628891700623392780) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 3288686629) (lf 1080987063388209176) (lf 3288686629) (lf 3288686629)) (node (lf 14295916693) (lf 122606552743972) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 8560054952304818077732) (lf 16712114405) (lf 16712114405)) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p23949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a3bac7c50ee91e263e587888dcb1f2c37247738f961dca3b7c7cb0edd1d8e3e587628e771f2c39d47978f2e1ea2047c7ad011d1d7e3d6875e8e5f1eb439747138f7a1c4a36ec7bd0db91da63de87688d2b1f4c34a478f8f9a1a523c6c7d10d291e2e3e786948f131f2434a44cd8f161332389c78909991c463c784cc8e1f1e3426641578e22055a386c70f02ad1c2e38981568dd71c340ab46e58e16055a047c6eb011d000637280008dc31b8400046df8dbe000236ec6dd000111d62508474883f128c20f4421894610821c8c4a507210d8e184836286c30c241b043c386160f0a25ac49f096912c624f84b08967127c2594fd9830e3f627e8c1e31fa13f2617b8fc89f7b067c7de4faf85ee3eba7c8c5051f213e560c28f949ee71b147b94f858bc23e127aec3051eb93d1617d8f449e6314147984f3f8a263cfa11dc2fb0475090617d8240874312b41d041f5833e07d20fcc19f03f107de0cf81f686e30c441b8439b895a0e6a1ccc4ad07310e7e256839e854f0be415343d386260f4a16bc2f705ad0b4617b82d0859f0bdc16741c5833a07120e0c19d0381071e0ce81c683f7067c0fd43db86260f6a1eac31307a906fe0ce81be865f0c3c1974435895610d2219c4ab086510c625584309e470bdc791427f834209fa0fec19f03f90cc61878330865b0c3c1964329861e0ca2195c30f06550f6618983d8885b12ac216442f895610ba23ec4a908f93f7e1878fde9f7314347c04fa986263ee278dc19f1f5113a62748f1a9fdb062c7cc4f5789563d5a151c19d05453fae08a8fe98efe1c163da87048e4f1ed4393473d8f6a1cf27f2cfe50bdd3f9e2c785bc9fcb1d543d54fe383160c027f0c6fd0f553f7e027853106613f7604e8099003d3f6e00584d503553f6624f86c509693f5e12c825b12d50f5e18983d69fab0bec04a8f449fa7133c0d54fd1833614a47c1800303893f3e28085549f9b097412f89489f97049432f83b908e93f2633382d09f8f07cc16844b9893e12e27e2c5290aa910f622a844d087a27ba7e1c58b0b1213aa7e0c77f0f671ed43d94fbf893e05ec25a4ced99ba04e46764f9f8a263e7a1ebc5e107ad3ed6189830d082d28c67da8a4105b228c2745ce751b920f9c74543d781b60f5a7dec3110ad613aa78dc4dd00260712169c2f705a53c5678d8f1507722dc27ddc4ab094e11a27dcc4a909560f4a7dbc52f0a5a1aca137c19904dd3ed616f82e515f13ece10d82251ac93ec618980d107ad3ebe33382d29edb1b247b64fad86260f5a7d5c30f0a4e0cb275cceb91d820e247654799833a14a40e047298f321ca216ac2f705a93ea62b5807103f508fe17d823e9e273c4c1008d7e9f4f08ec7d2c5970b2613aa7d1ca5b00ea26327d0c4f7062d1d563bc87548dfb1de437e46ff8e861bfa7cfc03b03553c9e2988f269f3b113425a439d894e025c1ce4f9b8db2064c180422f8b060bcc12a8085045d3e6636683009f2f160c2b885b09f2b127c36083b5096d3e4e0c783009f23141c2808e149f1f198436386b29f1b06447bd44c18db21302325c63b0c961aca79ec11107de03aa398c5cb07de03142f88f3d04e102fe3de8730817302fc0ae80b89f17093c13289528983129c0c984c09f13025c05b4e179c2e13f427c8eda9c2f385427a8e169f0f13d427b8eca9f0b036c1ed429d85e20a727c1c50703553dce1768f729f0300cc0d54f7f8f961ca2384c7c50e111986331866109d53df60c78f7b812a02f27bcce071c4e073468c41ab833606aa0e1c19d03853c9e0ce8f269e7712b404f8f3a9eef127c0c38f73096e3dd63a487838f0a1e0a7b9c18705fd3dc601880cb003d3dbe17b866f1edb16243594f6b89520bdc33886b29ed302540c780b48f7f0fc406280ec8e2f13cc0d246e98e2e1efc3744f678b1e17027b2c6670d653d8e0ca81db03493d863b787cb0e0104f6040813d028205d23c9c7ad0f253d7e33b85f08dc71b8c3d485f09ebb13ec01683f1062d3d6e2dc85b70d653d661f480c701d93d5e310810908613d560bd8157096a1c2c3e5877a9ea703b437dc7190c7b1e5c37d46358c6a18f43594f5181fa182c7a7c1191e9b18c47a5c7070f0a1ee27a4c58d0b813d1e2b184eb003207ea7a2c58f047d3d0e17880fb0c1a0a7c3188f418e761f2c3d7463980ce02022e2c4a7098116fe31c86490d650a8e29481e50546012c0e240cd8b7e1a6c2e240cb819a032c0ba4f3f8a0a142c7124f3d8e621ef43d24f3b8b320e7211ec2fb04793ce6256859907413cde256839c9e6b1a542d987c90f331f2c3cc476d8dc61db239bc6e30e6d1cce3af87ad0ed51c7e38f87bf0e651d763ae87bd0f213cce3df871e8ec3141c289850d1dad08e617d82388dcf1b9c3b04f31881a0c7238ec7bd0e390c76186831c9e5f02cc796c7810de71e7c3794f2b8206041c00f4105820a040400f430185ea0c02794c5c10a02170a793c04f03893c96254836707393c8e0c583009e433c7c6b982231c853c7e10b821503fe35fa78ecd651c1e08446fa4d6d9c46382c10e8d6c9e37113c226843913e509f60ce84db04fa071a78cc69f0d2e049c1694885910a230c3fb825510fd221678c888504a2202278cc25304d21fb278bc047009605d278acf15089a10f45b34f1596ee10e45b54f13844a086c1078d729e23083c10d82211be9) (q (ReplayFast.packedGroup 6 0x1a9c6068349188930de60d90a9173a30e40ff8c4c979b0cf461b46a7862a2e7460d8c3f0d4e2f3261fcc1b21522e7410a820918592f3660d90a9173a2f341058c428d4f0e0c1bb86a71885303685e8c1b18ae2e740ff90a9187d3016123825d15752e766028b9d03c2306a5ced0bd181a306c8568b9c980b42f460d90ad1fa630345cecc05068a2e727e9cfd31835310e60d90a91886311462c8c2d070608245e74c43983642a410a81ff21762f341c18c42a18317547d650bf8a06102c18e50bd98360be417d81e50f3142ee0ff90a9186142e6321854e9fa70be417d81bf00060be417d8fd3038142a617b82f905f607dc85481f4a16f3d2c08a50b584d2095455b50b38a121a0430346a78d4e0bdc35882f905f642cc26c856d038e00340fa50b385ee0bec10b820b03ee30b23a0c2f705f615ac03881fc832b008c0ca470f8e1e1d02858cfe10f89429627790a49327112422d8982930f261c4948443132542be252808d02ad42962e590a4a15b0be417d90ab8a62013c0e350a989b200340e350a78eaa0c5a852c62707de17ba851c5d50c0d428606d85e104fd3cc601c8f3098530bdc17d9098983b00ec289831c98373074614909f0402306a84fc2f705f6404a614c21b185142760758fe10bdd105601c8414a137141418e509980ce07d237dc02b01d61bec0d24fb188463ec284bc4230a4e0cba84ac5cf01920f0220ac50f0829424e3cb8718a12300e418e508f8b9617ba83ec44920f9423617786550f11422626d832d2111422e0cf819d047542261e884348bbf1b3c2a685bc8bb7177c2ed50878322421636a85c4a107058c23e438f811a0e3a374c6e903493fa60c0805707623fa2048c0910126007a7f7cfef05fd187e30f82a6a06706141d59032a10306141d884b8a0ff08fc2c9869b1e4541f607e860b083d3da603f8f689ee3019c0cf8f7094930ebc1d18a48a0f715c4781507981f6183414f5077a0ee088c10e8e0ca0ef362c10b8d6ea0eb389474982151b6541ce224845516a541c68388a01088a27ba838c44708ba2dc2802c45908ae112c4f44d8988b240126b6cd6d20e2088c10b8d88a0e33a3c10a8daea0df042421a506d83020462802c457087e27ca504c60b0c59036607d900481ab036406a817493eb282422089f4a00b1af40c0845b200941ae36b8f66a0d3348419c8e7ca0cf152c066506585ee049c0ba5063824e0b52830c6970cd619bc79484eaa057015c815503783f2164481b505f80fe02e282ec599013e0e7a82dc20917f9416603390578ac607e2589c1f900d6019c05d4559965e0e8c58945578aae133c2ac4f3d8d82061479e5027a04e02ba82ac185093e02c437686f30dca1e0408684b8a08f16648235053847241460b582a6a09f015c08c504d8eca1e02825c109086541267ee823ea08f027c11f50459e763c6c7cb50298b021bb437a87630f4240a2375c7050dd5410e0188638a08300c4040503f8a62013c1974f97813e3e5a81ec3790b81408617b9020a077059405e50398e0a1d1417f50378ad63cda7bfc17b089e03947bf8fbe882b105418e503581ca04ea819c087015d3cf62c080871e7940c674282211c0d40be1bf8e848edf1dbc3bd84b884f706ec13d801ea05b1b5c7c9502b81f60462814c391068216ca7ccc18f1f31409e379870ca04b150402c86f69fd312e47bfcfe9023508462c180850ef61e047bf86f30f3a08bc10880aea047186c359438f8b0e0e3a810c66b05a6176e2ed86b2a03f062c80ec6d70601084610885b0a0371a6c11f50198e921c3e3c184b88dcf1b9c38750178d7212da80ac6a305a9404e2b181f6a023143c18e500f8dae170a3adc75b0f0140363648fcaa0171e2c3b88420a013015c0585007830a015c22c900589723fa408c4593847208fc2c981fa8167015c22c80b31e5a12e2801c08d07214006338847c81ff0c8430880ff08413ffe04980bc9ffb0dc41c34ffb83223fe604b80bc9fef149c1cc4ff58b020e3a7f9c165016d3fc603f81891f1116d635484328b5f16d434385ae9fdf1bd43a44fd7812a08f27e5c57b1e913f1e28185549f67160419083908f471d2c3d14fa7896e3e863c187a09f3b163c11e4f978b3208f27c5c5050a4e155237bc0b10dee16ca7bbc76d0ea511d632984749edb3cb40584f5583aa38327a8c7890ef50006000870e9e5f0ed47978f949e8f055c3c64f3d815e16c437bc6f70f453c563cb84cc9c23380c27d8e109e270f946de47d38c72020404c82388fa3163c11d413d806204f23e7c49f1ea910f621e8f148f9b0bec7d3473183321cc23e5c4491ea11f2610c8f128f8b008479e47c38d7a3e723dfc6b71f2d1ef60cf8f468f6b0bb47bb47ad84ae3f5a3cfc4a11f951e1617d8fc68cc7198c7b6477984423eca3bbc2671f151c5e1828fa0832b065438b474d805a1efa17fc2ed05fd0d961848364896f127c25b429f85e20a7a0dac19703690a6e178829a84630bcc118422d85e608b20d2c195034909c60cc8270862f0c1418b43c186160f021dfc30b077d0f1618583c4871f12941c7470b8e9a1c2a3a5c74d0e951bde3a686f682af1e140ab47678f0a1d9a3a1c7850eed1bd63c286f48e0f1e1438347398e861ce2000c77900011e763cf879c8ecb1e7c3b2475b8f3e1d6a395c79f0e551dc63da87708eb31ed43ac47a98f8a) (ReplayFast.packedGroup 6 0x12b46118fdf19192e8e25584ad17623f7c5d14be7895612b4194419583b606525e5c4ab095a2f2a5e4c4ab095a2f9a5e0c06703f127be8668bd28f7b0a2c00087bd07022f024c2c17302c202f23dec03705162f22148c55b0e25022e0c28f2e807f03242e78710806f00dc10a8a03006e00fc1118c5c807f00fc1bf8001106627bc5f7808b18e900fe000840906fe0a1c10a803e850f31e41a98c7081173124039817302c231c405d85a9015212ac2548984806f280c41980010d5e1a7435582250522179401b8c5d0b7a32cc0458cbf0c9e189c1f0834d190a10445b185a91951022e204808a806f0a442f28a03106600dc10c8bfe806f1a940b486ab006e14340d5828705a6178c3de8219041a30ba3dec6af02e6158c0fb87bd037208fa148ca03044a2fec5f7837f18060a446444bef97de00025fdcc170522333a4c2c97d13160ee44c24bf985221a0a5f8c56303f52fbe1a8834917692f9e28f851d17f63f7c6034be1830e1b1417f8f751fb12f065f5835117352e4e25584ad0a3e14745f38fdf17dd280e0008bf106ae2e6a343c3f50d0d27d6206808a93bf12ac256851f0a3a267e60f8fdf18d5261e25584ad184a3f7c6484765895612b46158fdf1935110e25384ab08d9104e2b1857c807f0d3462a4001807e00042098cb9094e12ac300846c883b1ecc3c54413883a1d9400043bb8776129c2558b5508862d7a1ddc4a70956116c8394001807e104c63f850f077600044c38cb902222f024c3c517007d104e25384ab08264372418c5c921c23d6201fc831007e0e0463f4831807e31fc4188765011520c634e86ab1972193c5e08be1000205cc25384ab02c2329c05b80a7130d1d963b28bc08dc31db43704765800210142088cb902222fe201fcccb0eca0f7401f47658eca00b40178bf9051630423b2cccb09f60c5c3a98797106217242f78ccb1062267c3b249d99f8218c24cfc4a70956000431185c909f60c5c3a78769018e0f0422490de8ecb332c41885c909f60c5c3a987970002129c2558bf9133e188c2f887651972112422d9073092a0bac52a499f999620c42e484fb1fca0c5a418cccb09f60c5c3a987970e9e02fc3ab84ab095232bc1898f8518ce20c45fc883387fe434a418c5cb0dfe13ec3a680c50be20b8c138476588123eea386c0430db900fe1f883e5007e2fe2343c3d51f52001c269831c8a2f191c7dd443d8dc61d4a1ddd09117f100060008cb907760f74204840507e6101c5fc8c7f195e332c063841b805a42b47ae43bd801a02021ddc0011972022e25384ab08cd000600083bb21ae022c4ec8001077a129c2548675093605840b483b90836051c357869d070a329c2dd868688370a3c1dd43bd894e12a44fb843913c50eee00084370d3a1aac876864f17f210f401fd0d3195d000621b89d9095612b420e830d0822103c1fd838106fe0dcc5fc8ccb21ca32bc5f08cc719420eec18583bd0836009c030855b09ea32547ef83290656309c28b803f032e00021ddc4ab09520eec2e58caf1f0a319a20ecc7f08270d3c5e0408b98861abc34e84ad08262fe420e808b0932329c2dd868721b231fc1c08be10e1a04e44cf470d894e0e8c1d289fe8d0f129c25689e513ae0ea44f3408b9886022c653441d88262fe46218cc713b22e4c253849d095212b41ee8493092a27f4418883313be280c4d3811f02f627d420783fd080e31fc6578cb9005a1c5c063841b083a1d3c04486e50e1a1dec3b2808b07221a1c25b408b894e280c25689df0d5e1a741d485bb140d0226044808b0db927d6249841317f21a743558ccb13ea438c32749f5894e280c25589f521c632e2209c69d094e12ac35590e7092610242098a031972193c4fa50e79886276425490d3195e439c4fe83b913d5439e8698caf087a17f4873443d93b2129c25584a908d232e421e90eaa1cf1a9434e8682988743a41bf838521ce31fc5f084930d0200a48698ccb195e13ec2e483e5188543a68748bf8a1db332c4ec869d094e1aac65c864f07de43ae4f4844113c9438e1ee840507e631fc657802d09f6031c2e490e2a1cb129c25489f713b21a743558cb90c9e4392874c37f070a31fc5f090e70926126486c81391341439e653838502e6129c0b084ad13be280c1d580bb1255439622089faa1c703ac870cfe10be1437e2368cb8a15b42b43ab50dd88ce32e286dc9f1096d43661f883e71996435e8688caea1ab1b041da8f9513e33e842d949ef8d5e1a742e149d98d5e1a742e184ad0956276425389ef13e20ea465350d3895612a486750cda19a2f82868c5d51f51433e06883d497972f547ef8bcaa19b0d445cb50cb8ce204cc16a4ff3893e17ac3e18fc10c593d963648f64932705647f949879326261a864c64d0aa9431e09c8f58a18b11bc86186cf0d6504a6094847ca18711bc30b8466a17b2f3409c87ab0dfa3d62799c2a103891b7e79986dea177106423550ad8dfe03aa853c3c10bde1064311846aa0df180c341472f8c4241ba390c72f0e413f4e38d8755005e13fc18b4f5fa15e1e323ddc64d0a9d1ce63a587ba8e2309c439c871098af1afc17f4c438be2429c3d54c3f81a203e261cc4d109c2181a5cec02f173930de0e681a49837193415d4c0d82e2057c05e4bcd87d217247af4b9d834a429c38d46a7983642a460690ad186e2f3461b8b9d03fe))) (q (ReplayFast.packedGroup 6 0x13c15581c6a0eb04cc16b4cfda0ea2a1c1228a728387013c0e14cf199e2074c67e50af96220e8c59650ad9c4608146fe4d718c1a3d3463f42039c02080c6b85029813240a2849c21d040a358a844ce1d040a37ea83ed07d1292090c4ac507d848e09645395077809a109c1974c05980a25ac1228958a0eb095c1218aba9be741d44a482431be6256283ac24704b229cc6f9c599065a2dc26f5cdf30f5a25222d1c5a31d91378e6f58de2a0e7124c2374deb8b52169c6f54de39bca168c6f14fdf831201fc7ef506f8c1a03ec7a350618d7a060422d84b8877b000c1de504b81720ddc1cd500789a2133c803502b88be0ca23adc75b09713fce0c884d1099e3e347f945ab8d7616aa67bc02119ed3ece0c885c49e7b3ecc79e8e249f67168c7d9502980ce08e27efcfdf201705ac05a50079efa3fce05e80970b353fa61a283511d6d29ee10d8a7a93b3115c4ec84b89fbf134426786b1132602d450480950b353d4e323846e9e7f18343184f3d8b4e386a730c283028d37ce12e8259150d331e09382d294f7331c53d85030a22389220ec41d0c6129ee6638a7b035233fc79f8cbf1c2916ae30685ab0c621ecc3cd4cbf86963872657c095047129ee351869b0d06331c1008a7b1c0232fc6f98caf1e7a392412b8e609e7b3f8c67f81d11ea5398654381d119fd32be7b1869b04b632bc79e4a7b84020864268850714f636cc72f825b1cc220ca7e6c7810f3a16aa7e0c25f04922af27ddcaa504be2a227d9c5a91c393ec604a8ee5831202f26ddc189028d29ee34d8a7b1b7639861408e609b771a8c34d8ee51e7929ee53d8aa705c229f253dc25f1e7a3f8c54582e114f5331e6638dbb043606a47b183491f530e0470a4dbb998e086c2d486a30d3636ec1008f631c0232fc6f981d3195e2844175906f154d36ee2d484d10d461a6c289851105161a0c10082811b7639844198f859e360e1a730c6a30d360b4c0ac81270602392412b8b3505d628fa724caa705ce2a1a6ddcdbb1cc2394c724874f9eba172c062874f0eae02fc37f827105be1d327bac5cb018a09c27b2c59917453d8e10d82191ae132fe26884cf197d3d4e55382eb14213cf612f82611e5e0c040c7894d05d624b2797ca8b05d62832772c1271a870a041694ccf86a2365a137c0c504dd331e10d8cc699973b2c1a88d4e998f38742898ec906a2353265fc235038600340fc4cb98d461a6c8374cb38436080472d4caf80fe3f347f18a87061709844a0403f861600fa418c3e9106132a6351906084f7068413d4ca7874a40a2108c261042102ce0be80b297ff11645ff444d8d6a1132650c4f52179326e22c8fe8992b41dc83a4c8d875a3cf263fc17d2055308e1d890069793091c61147658a462f22220c4410ec9319e01581a498bb0bdc7b24c43804e431a617c2f3215d30ae1d28fb28f87127c3e147bf84921efa613c3f91f6130960bd90168f0b19bc3c244c7898e309a611c2430fc93086310904a983f148c29286b2889b11347f94c178c1a0a72608c4b7209a0e425ffc05b20d92fee35486a30bc63f0a5e5c4dd09aa153a5a4cb4906960cfc7594b499a820ccc69b4977801e040c844497592ee25d41d383b3169125d64bb8975074a26425e4c55f0a0213aa4bbc3b1075e0e8c4bb4ba38a560cb25c6c04902e92e160c4809302e92dc65d18b71171a0d145c24b7197462dc469a833d1a712e8e5e48b8d17462e125e4cb711a612e8e5c683571d5d2e165c28ec6971b0d2c5c64b938a3e06d25c6c35106723b925c2c357067e3ad25b8cb711a960cdc69f4b7186920ccc6a14a09895a025c0ba4829833a0c3c2988660904f209c41484ea8f8b11043e24a03893e128c5b849f58b2213aa4efc6a31e6d1ed636287b4933f15c435b85b0930f175c303483380ce07ea05dc19101751f1635e8a088edf1e1c3a58f7284df172c13747658d7a06043b7907c8d0f1da41e0462584ce02c228dc02b1ea6069228bcb3d16ba0eac4be44c788220cf461044c3828e1a0c24d44118822130c2638405130d131e1ac8ba289872e8c1a8840088232e8c25384ab06b2119c4c34401895612b44cf43e386560f7e001831c87872a841d18a90806f147428f8533006e261c1f189df17460f0c4fa8a028787147428f84010eca00dc4c383e313be0f7c28d85190986131c255849d095200842088bc91ec61c5438d87190ed21bf43cb83c30d0e2fea1e1c0c707d20f0407583c30bde17c407e86250ca6402a208c51f0a3a0f8c4ef8037130e10141f18c1d13bd10061f189df0a3a147c01b89870816145a1f1c51d0a3e0d445d143df895612b45c68fdf17090eee84981a4806f2ffc1dd851d0a3e0f8c3b28627086e1aac299869d0c9e00dc1ef8a03082227a21efc3bb0a3a147c1f187650c4e10dc35585330d3a193c01b83df07f627a21efc51d0a3e0f8c3b28627006e130c26385ef0f561bf45fd80c70f8a2e8a1ddc3df0d5610dc299869d07c6193c01b83bb14060d3420889de87bf147428f83de87c7147428f83e317f643442008bfe87c700dc28e851f09860a341478bc9172600ac06383df01d618f438c81a503b62e8a1efc111174500de28e851f07ba0f8c3b290d1006e2fec1ef89de87c7147428f853307c20fbc5fd8833140500de1ee851d0a3e14cc8688bfb07c600dc1c08bca97ff0d344ef4bfb8956) (q (ReplayFast.packedGroup 6 0x15dc2c780cd0a963e6488645778292046c2bb90671509040e219810308592a2e03581f8950b046c2468149221e163c08d857709a20e3c22c8a850a92141c83990ac8237443c08d81490b1e2a2c2a5904b01992a2e883824504862a2a883cabf04ae29da719ce330452395a856ce1f178235b272ecefd1d8a0cdc7714e5b88fa058c21a41ff842e07fa70fce5d21592b1656283a315b12ffe07d8bfe9823060407d8c1086bb40b4886411b823605242c78e1e82370524056835d210e163c8878a850a6615242a5811b0486091433a848f1e5d046e88584370236122471a411b8d6a17ac1738a6b00b6046c072848f142d38d655b825714dd07fe72d81ff1c390d760a4858f06ba387e887910722192a16878814886bb052471a910f0292163c1ae9107071f0e3c1218a84871f2ae412b8a7086bb443c0568149220e05242c6858f2216387c12182451502091412181810cea15e406685050746440c3bd8763071e0d741c3807f1e5d387e2c6858f0af2033428185072212095c55a83a31c3e0bac2f58a17092a2ada887c0ad205a052270fcf07042e387a4ddc9bb048a273a886d10d04ae090c4da510d935209144d54a85848a2a12885d10b04ae090c55e510b94ea0914544510985ce29aa72ec1ff042e397271ac54921e1341e0ec81cb1a0d146e063851a9c370fd421a41d383a6386c0e58e349e3f047483741d383b2074c6f747cf823a03ec3e74df183ba07440eb8df084073c7c1014921923a091449040ad815a0524883c54b21e1108602b8420a20b42dc316510388b61af425c50f18af20332608cfeb096502b60a4858f015a26464c88c1104ae090c4a94c11932224ec12289409323096412e824714d502b60568991048605242c785791972257480f82eb125d2646056891b029216344a1858f12760ad44a5901f125a15fc2bc8cb913223e6c4a383a3182203648784c118d6a023422e8177184a1dfc60887b3068a3cfc878c2a9127902b60a4901f0b1a163c1238259135229b4505817d00ae0e9c0438075015a1bc437987b30f02163c15a8a75203e282c2bc8cb91322309435a8a7109120334537853321e143ee72c83511c9d438e08482a6a09715e40a4499194ee091c4a6459b93222a820a4d04b0292166c8498f7d056626f64de82431361424e4938259056626c283fc25b049226a2814c25b04c2246a2d5c3af08ae16aa803d0290b253d9607d87050f663d9408c495f83021af422d84b90efe1ecc12c895f01b23d960ee8f3e9c27015406c499184b226426f9c25b212505262cd8f9b0291265e5528259132d05262cd82b3200e412c2cd81490a16143428084cf1bd616644ba9101129237cc5b88e1300ae000c006809d21c63d9410a907f0c723362825c59b029215bc34d857f2096401c6f5859921f6440c0c985c5086e096c1308943127a0e942d582b5129516ae29e85aaa207401c8258deb0b32166c0a4850b0a1a1404267897516e2384c8718f65065a08dc001800d20fe18e410a8cd91b420d446c950fb8552166a803d0070b3542f61d790bca0970acc2cd4fdf8e0a3d863bf84b4884303f42108f6102313f361d481810dd5040e08183d893c33f3487d442188ba03f4210459b8b362784825830b04ae3f7c7f9c2e51421166e825830b1fe627848258a870b3616645888149165a0e8c280850d2203440c0ee81d919f143e607d8c1693c3097c825830b1fe6096c8258a850b3616644f08a81061605242808509099e1a6c2bf86a922023f7c3278a0d086e05ec87c90e5063e0ca43bf877b08c21c143b18a8313560e4407281510229440e70d81d71a9543e687c8148a203412c185859b0b3205242b7857f1fbe096c7dd89e1150a283429e845702f61baa87fc95f04ba2b8a87ec6bd0e1d289e5138ae288430c843058420a1f3142c2808b70944f0b94513470f83021c3a872c6c109713c5678a85f0a17b14f487c4701a1ca1c02387d07908b61c3a825c1490a02142c2cd850d03d206dc2cc8ba316e13d0e29e845d1e85166e67e859b1809384e67c8e1306a2386a7e6c24904be3f3485e8ab88b371344267859b02921434280904a8dd30acc37490fb8492097c4da46e993a209144de405d8dd2017287cc4570dd543de0178316a1eb0e9458750bd830215fc1d784590dd53f3612f82490a7a2af2375c6c11f9a12e2302c6eb02290c66302831881af035c0ba504b83d2133c85e809720962dc27a5c1191e9618b26bbccd31aee0d146be4d99867236627a1c6bb1e8543ce01781a4a1e311442f58632a1df36cc66f83451b3143b66ae8ed706723bca875cd4d1e060d147734e539cbe344c1a88e52a1d3061422b84b921cf3cb405650e58e760a7a803c18f200d278612f89e094f719342ab4149842629ea08dc6330f721c1c08bc11b0292045a871c4cf1eca1344267859b21bf0cb404e82389ecb070c0278f64a18f11bc863846ca1bb097c1308966a1b3097c130896ca127252c1308aa4980b301412f82610492254a4f0ca8107522a12222c44508a227827ddcfbb04ae096c599472184be096c2b88a8a8407424c101426b97261c8413550d7856e11ba18cc3190a2941f64cb825d166537ae83e82610492096c49d430b9bd61eb412f830aa1a7387410e8d6aa1a3183435e89d8a19b0f2c00f50c787e610d267eccfd04be092412d8a6aa17b) (ReplayFast.packedGroup 6 0x249e3e7869b1f26249a1e6c3cd17f5249e123824305d60acc4a647cf81c61f3c7f68f990566249c49484210926255412c8a6e925701fc80547cf8d363e4c2d580e30d361f3c495901f0566249a495cfe3143d1f3e15480ad0afe05dc135858d22361f3c4ab8ad915862abc55986b50caa129404382f11e3d1f3e159845b0d7a05dc3e7893b1ec2253a3e7c25914da299c534808705e21f3a494c95704b229c2493c92f04b2282a3c7cad71596108635e84208b5716ac24680e30f1e092412f8927142e12642d5492784be0924071878f157a1aec55c8421156e124c2d5478f8b56038c7cc91068b57038c124825b0b5629d41598fc08b571e3c12480e304be16ac55f891f891e24661758a168f5b15940fb478f9f3616ae071824904be16ac55f857113c116ae124825b0b560acc53845ab85660604124825b0afe29dc2b890bc8843116c0c080e51f7e32bc10c877d029a1c2409d426b856637aa071c58f01c609ac21085ab13a227fc12e8f8d124d16ae210826b01c6163c2cc80ad04be274c4e79109091a27241d2853d222641ec4ea44218842123421085ab04d6038c2c78b2d0b1e0b9424c8a5e8b27003404e859288431e3c7c6858f0b56108412e82e713311086354858f04d616ac83e80ad225e414c7d2878f0b2e1664588896b0f5a412c2108b248f5b1e3c247858f0b5609ac58d8b35061641f451f82ab092e2b8a3c7c5ab04d6038c2c78b7f05ce2cb22d5c5ab091a16ac249825f01c609ac5978b1908aa02b42cc8b0f0b1e4424237853d074a3bf2391d0b70c6116ae12f826b01c602b42d5848f0b1e444c5988571092a2cbc2c78b1908aa2cbc884846f0a7a3c2a390c2e1198e25822d5c25f04d6038c2d584890dc516ae2d58095015a163c889825f04d6038c371872114821c8c58e4721815a038c135825f0b561b8c04a858f22261c845218b1f0e47039488491151bc51c8613580ad0b1e444c12f85710b320bac51a91090a7a0e9478146e3947a0bac59845ab84c2097c135859b92de0bac498426b9f3609ac0718f7d0b35125e35a84968b37163c159859a84d73df4135449782ee115407285eb225109ae0718f9b04c2096c10ec2b3128d038e2c780e3043a09ac502825f13a509ae10e80e30b1e09ac4e882e705ca281c24c89a484d7087407180ad04b6097c4d58821103e3e9415589c30afe16ac2b785710f1e275210ecf7d01c6163c10e8a0504c224a210ec58f01c6424c35e85990b1e12bc4ba80e30afe098481482af0a7a247c30685ab13b215c40bd891881c7163c071821d04d62ccc17382e517021264531421d81c6097c10e826b21b21b041558ae501f602547728a4105d632bc59b8493163909ae07182b3043b163c4cb8f7d1f75038e2c78599015a0874390849704d6072437180e307462c4404a8ee505ca2922071c58f0c660254113857f0f5a038c2e38fa481c7028407146e3855609ae24b8721043a0254056858f221216647f984af07860e8c12b8b1081c7038c7728a2681c70604881877f0f66116c35e849f0c1a03643878f3f0c5a014c5c9853b04d61c8c17380e30dc51eb646182e51dca2152390c0ad092e1c840c083af22061dfc3d9825f08b61af42c79109095e15fc155853d217a3cfc77e857108de124c573472183020ebc22d858f221212bc2bf853d217a1c84249846f1df9125e7be821d88b60604056858f221212bc2cc897522061dfc382895f0f5a0c2c898821d055643fc63f892b12d50876257857f04be098429e90bd1dfa15bc2b88217043a0814237896f1e7a368472c8497226f00cc31c495f8566163c0c08599095e25d488191370efe1c1422d82a912be252463f8a78a26f06042bf821b21791e3e2fb878ea26b17dc3414ff3815a02f405c81891f0244047f98a86a2671a8c34d83850d05331e13c8cc69257116c0c086bd0b8e127c2c782270afe0b9c881899901c6124c4be491992563fb448c51318b1e02b48988fa50566414a898c2b3225f44bc403825d118144be12f82610fe9414e82988c304ba2022829c25f04c21fda6f9cdf31186095c4394df384b6097c4324def8fd209844394d05833e06740d09052932f37cc4cb41d79a0a075c6f7504d87460c8482684b8a25b148c2a9504da09a400a008c011065944ae0c283ab097144862c486a304f24482894c0fb0c1a4412893c15b086144967c080b8a247049c88b5121a22e0b4488fc12f03f13d960b580bc9ec33d947b0511d879210c288dc69b222e44660ac8300a22f162435182d305aa068413c81f900323f0a88ac191019600c405d444d83021132889c55f0af94446093827305a5443e2b28bc08f1f1a8c34d86828eeb1dd43c7510d812205d2884c5230a9d27d62ca89f4a20f16746f582b3180911261d19102884311240be8420a097117c825508984f20b4a839c6b50bd618b2065c6b10d5e032c07c506788c2412a38fc6a30d520f242fc85e2853b14f479f40e38c1a03ec0bf82ed0efe1dec382873d0f661e2408a8119053e0a7479f80e300860b0c5c9871f04e1412e1e48e35886210b4083832c9c430c4c187842c995f113c0c080e51fd63efa342c1d71c4118ce0cf819d195d18be31986850c5d2a1671a8243048a2a0a0ffc1ff21112a061d18ab48aef0e8c540411b82360964121895a823729d4123894a815b046c0a480ad2096)))) (q (q (ReplayFast.packedGroup 6 0x8b24adc79d0b59255e17282d91459254e36185ac92a33f2488f8fae929f1024237494d929a0b741748a2c929b2c2416d8a60928717dc7d2493f8e7218ba49ec45d18fd24c62998f3e8e571cac39f492fa16a2c6c1288aca9257259c4be825312a924a60c384b8924f1ea433c40d381a6007a490d0e7096d036e06d83d8923f061435e83b113b116ae2db85aa84631174118491d8d461aa472d491b86220c341c340d7824e398416940d38d621abc06980d6903306447c4475b8eb60d6a40bca3d15ea0b8c59847ed812e0e6a3f3c7e70fda0d5c19e8d408fdb355c19f8eee888b1114223845d08a62d52222c44513d210ec4f947eb9692352476283391dc51f9e6a48efd068a3b8a3e7cd491d8a0d4477e47ad98421ba2396c50322111c8628291088e3f14ac19446e99b1241c232cc15b1ec916ae280910883671ac435186af0d3606ca2acc03501010f36024832c86bb15940fc421d80da05d20d9cfb7038d04d65408ab882370e8c45a40e381c606cc08d813520fe26f209ac0e303661ba408dc11b0366038c1ae82b30366038c09a89bb023616341e6821d08ae0e8c2d5905f0ab116ae07180ad0e3e15ec249846f1cae081477f455981c606cc15985591382266c17489b48ab309144ea82eb13390f364db8245139104d608d80b90236421c244846b01c616240c88b1308fe123c159858d036602b4354807d00f20f341228817103204d21e6c07900fa421c244846b08fe123c0c8858d0d52208440f81359f860f3432c8977026910861c280b8843b26fc12289d28367046c071869b036608747c98cfc843b108424c811b084206cc10e82450b56038c1598b3503121a8c1708af720c61594589444982b240ea210c1b3043a091415985ab166628fc22482eb166a2cb421084931635112612282b3147e0bac2468b34836711240d9858d043a091407180ad203e448c57c87ad03da123c597855908b212542378e56889306cc08d80e3089240b488544498366087412280e3015a0acc46388c51f864484518423188b2114c5af41b3836612640d98493046206cc10e82450486038c2248a85141a1234210838e8e3f16240fb81f900da445a224c2310366087412284490e5a1c7c10e811b01c611bc2bd85890b1a0914351869b019a078c05c8bc11c661c843e780e517f237a41028db88f9f2c2c1d18b188e4328d41d18a3c8e3f1624071846f0af642b22c5c01501f1112624681b284eb084c1008dfa846308c40d9c21d048a162c39081b304ea125452143cd8b1a1ac435786a91f863cac4bb910c84eb1c84056821d05e609142c581b3092a1ad42c68a35108a211c7e18489147a060413a83cd0ef611221e6c847108a3f0c2fc858d146a12942bf908d0f1228a43298279079a28ea13ac60b0c1a28e451282750e3d06ce390848903651c8608d902d0e411e3e0b282d68e43162c10e824502361c84521848f03122c7c22a858d162a15fc3548b3108de1af40c0904d07462c9c881877b0ec6400c18f892b08651c862c5821d048a090c08d80e3015a1e3c0c885891626421c179848f086e1ad42c686a30afe28dc51a8a0d108a211c2f584a51f860aac512860d0c5a1ebc3c4908d0ca628a43908a3a8f1f0b8410c8201043a0914396858b0b12046c07180ad0f1e062403f8b1308de35ea3c7c845108e28a48908fc28e5b116c22a8b188b17046c816858a8e4309e483a458b843a091405680e30b12162c16f82eb1196232457d912109d5087610e80e30b561c8450f8adb091e1f3c55d82e709322b72390c721043a16ac07182eb09262b72390c21d0b56038c1758add091a16ac071821d0f1e2b6a10ec11b205a038c10e8721157a12641728a208e4308742c680e3091a1cb4390845b092615ec2468499143211bc1d1821b1dfd1cb610e80e305ca15ec05686a30d3621f443f91351f850876071821d15be0b9c55e465d82b6402a10ec21d01c619742478a2305ce285a32ec11b043a16242c680e30e42116c32e8a2303122c4c24a8ac508de080472b47218236038c82f8a1c8cbb087407180ad05ce1a8c43e887f142e3f0c1708cc7156119660c886a304f240ec16b421d81c60bac1728abe8237038c08d821d0cb2091c12182b312351966071811b123a09644d482b3043b2484123825d1369046e07186590cba087408d465d8cba02b412382450fea30143fb8fc312de1a8c17587211261197632e895305ce257232ec25d157e197448f8ab88cbb19742bf8c050b1a097455a8abf0d6a116c895877b015a12944c882eb142e448c558908d0c1a0aac555465981c602b432c8c050e5a1f9c12e887d10fe3f0c8908ab109320b7c50b47e78e5a038c32c8c05015a1fb44a987eb1f86448416c89508e5b038c32c872c8fc70034196472d815a091412387f5180a1fdc7e1912112c20b7c24c89308cbb19744ad825d15791976123824512d91966071823102370acc08d4231891a06ca10ecf9b0367249c7cc87cf048e090c10e8231124e1f3c0718fed048e090c49782a908b61af40c0849f0b1a19d41238243015a15fc210911b0566250c3f187e7127a24fc0f6811d01f606ca118c92701c63e6413541b38c1a0bcc0468c2f0e5a1ee43c682311e7e18b432c865d036613bc78a49278f9e091c12185ab0d36249c494902d0d363f8c497c2b3125924a67f182b31421) (q (ReplayFast.packedGroup 6 0x2d2425284a1093e0da45a1845f08c6123459c8be3968a17ac5a345138e2e2fe42898217080a0e0418e803b17c60d5c1118b9e97f30d4c1ab8bba880700e4201831c8a27144c38bc3490e2d2f9619e8c688a270dfc2894be386ae2e522aec0350639144e1ab8bc28a172eec1f78b9886cb129425080650aba0d9210bc21717ca144c2858c1507022f8c10a8c5a97cb144c2828be5181e0e041118bde97cb0d5c2898b9f04460e045ca475d8ab60d843ae8572979b0ca45dd8423176d2f1621183d29703003c07c4217842e2d22030c4a5094201821dfc4a1094617241df4217842e2e041a58349177d2e0610b8c7d0e2f0d5c5d542178e2e141c60085011906085c6234b558b4e311a38bc34b068e0ccc5c08bbb0a0e134c2678b9f175e00bc38b8bb708460cbc00783f31f591c5e25084a307ca17245aa8716970314045e14b559eee0efa1b0c4a50942156c1b0406180c20d8a5a4cb49190e0d2c5e24b49978a0d5c1aa8cc9198214145a4803b183200d45f2822306fe33325a4c40506392cde36084b68c330be430c86b2966b11746b84b3388ba3cfa298c04f0a612cc62a4854509d52cbe78b81c6965b393472883451a1514c6298832c964f18742194b0f8b1e3d14587823a964b13642688554962b05f402a87ca962707147a245d98bba17643594b118c361acc2ee8434961f02640fd4b099f56149c1e6804f1e892be62e985d10d652bd60f28fc481e7194c33c40ef81de03cc7ee4ae78d9e3d9a572c5010a9d25763618187075e257230ac6150c2613aa539c2ff02a21d14382868c8f63060c3d84a6b8c2e1184327492782d60e7a3d8cfef01611a3e2c686d50b851a360be904e8c5f1b0453545b38d1e16ca314c6bb0c5e16b4347868d0c52249c3d8462f8f361ecc3174a6b830a0ed425c49cf8c2e10ca3f3c7eb0fce24ee01a909a925f273c68e8e8d06a239ba128c93b14e625241288a86925724bc49549cf939e0d641a68d149283307c2a7493b928209a4129893a928329ac12a894095c740fc11f85990e3d2b7e0ce824093531aec4d44a0189b6153a393ca0104ba1c9a500c96704be25f2393d0dd1635180e3938a010c05004626f801095bb136c1e64adb899e13642be4ad9865e012479b4ad784ca16041d285b2958b1afc0c38f7308ae4062561c6a30d2e170255ec5470a96198255cc6d10b892ad62a68ab38d9e170a37dc4ff07ce031c37d4ab18a4e154a557c1e514f52aae360817b21b52a3e29190b88a570c3c295494d946a2bcc1718b14902f253440b495789ea2f32013c0271941080e101895693b315bc4ec4a858c364472540c5872005070e29881c28e2306643884a7d876640924ddc9bb21c9288e2db8a228a5714ac27549579e3a255c79082091b19287e50f8e0a8e4f180c1f583ed1b91077e0ef87270e8925b647989010772239a0e9c225041e08846b141cf83a6073a2bbc57712da3a2a0d5c50d035514b612582651595073e7038e83039e389a065c4090195070629681c08f471e8c4bb4a698d823e9c2d8438f94d20e3a53bc2731f91287650e8a86936f087c6bf49579e3a082c790495392ae26da3d1c7a312a529c602d811887870f0c1d283af151d29b61038cd2826b04d405c4a699be2341c6784a6794de2a0c1298a9494c70aec1508292949313f474b4a419d2e0fc46e34a399c2213f427f8e74885710ac23e4a318b92172c6944a1f9c7e082c7474a019d220fc46e146039cea39bc1f78dbc871f180c68f838f19e9180e3018f551bd9180e0ed81cd1c5115de74583e907e239b21c7c1db039e3402122c5c90be105261dc80e51bbd04d65008f99143e05242c6858f221e180c0568f8103fe12341c782450486095c09a4245874615dc1228a6c8c07180c0a4858f143e2804887849300fa3e0c51c831d148127564ea8e6b146234524eac9d514620ccc68b49d593aa3462520c9bf14760d2c51ecd2119ea082c6844a3b938639ca51cc603092612340a485050a9228942378a0494630cfc1a58e688293180c5008148945f28943f541498a46154c2ab81490a0a28943268a04944b2894516c355068e3452512cd19069e39aa301ca1f019a287c7cc8a01144a33f43198df30c05289e73c8d1d068a3a32512c3811419287e2bd8a01143e288e2918a218a02154a50fc383226617f40718a0c943b29f416d8a10941b283450ccd191d06285e1a88e6a941b28341a483571a29283668f834b1ce1282e32c8449017a28241e64a079a3a382c0ed8e8c8e571cac6858d110692343a395d0fb06ae1caa500c0b9056e0e045008493091a038c4cb8a059d0234741a58e6e81a706840694a01891a124c86b40db8bc2036a4f9c02b19cd278627c81a493b313dc70b49b7936e28f24eac3391ced274e8348e7293a3434c10b8da3042a434a4a1ce0704463612301c6a30d361a0c65c89428a2b180c28a49cf9a3e0d3c73849c99c1a39041058e92938738e41058e02938338141058e3a937f3a1471e820b1c0d26f67888e43040e383a4ddc6c113e126de16f8af4936b11bc70d846c927f1afc49f82fe93570b9416c8a2e935314f42d949a58d5214ac71a871e933b42bc1d790f4933722d441088c31f9a22fa4ccc30f16e1265e802823113ca114450049778d860bfa4b6cf131b81257e7d085ae92bb40647b9472b8696394214fc29f0e56) (ReplayFast.packedGroup 6 0x128c5b388fb0152144c10b8b49093a0f3c21283250e063cdc0b8809713120ecc5ba816712c611e43308ca092c71294250849f1686258c48e849906fe2de42f58b7713071b3c7a4491d923a31cc1f88bf2923b0f9448e49638942127c4c48f3113ee015c5db83e51755059e1ee8cad07ca0fa40b34703893e04b406584a1094a2d0c2c68b75076626243818ff114ad1c0e250849f019604b42528b430b1a2dd41d98989015204dc09a847987ba126a1e7c39907361aa40b58434825b11e40658029042e128c24f83cf025a0c4c381848516e6243c52d47038946127c1cc84230e0504b61e78479019600a410b849f0eda3304187812d1e6e331c0b2890f0cca11f2096c0290d4611f423c80cb079e1db46608327093e258c1d98485132a243c096496388f2163406583cf093e12145bf491d87d22fa23b6c4a3093e1c0e2428b72879f02a41ee80cb08ce00a41e785e3042e032c23c849f19820c3c3818cc711520b8c243884e8e07032c23c8029079e178c66086a302521db423e8327093e0ecc381812d026322a4171884e825b04b40988159061e297400f476d8b1a127c58382e314bd1c0e24f893705c6258a1e7c2170052032c054847907ba127c189846708460f3c1cc87ed0b1a27d440183b3121119261cc87ed0b1a260c1d98b6e88f3129424f80cb09462d045a480a9090a2d342f58b4b0c2e23544698513042e1274381842308f60f3c23c876d090e291c1718afd05ee324c3248c1f1ed613ac2b282d48edb1c0c1db84a5093e032c2518b41015227741ee8513042e0c7401c8487148e03943b68bf68e07129424f80cb090a2d340148487148e178c1718afc8bc704cc80040d3890a2d82054c0cb005210dc2898217094a128424f870301a62d0c5ab846113ee2ddc63f8a9b01520e6c21185e28153127c25084a51686025c05489888bc7127c25088f9094a2d0c47d84370d120e6c79b84250d4627d415585e315da09b479f8f4121f1034e06584a5093e034c2408b3a81a7085c01480cb0e06127c0698399061e331c471c48111c5034e240858d0d461aa410b802901961c0c24f88e311ca2d744fa83b3079e25ec48e847d0bc6025c19381590262034c52ec07d1f11296e1e789f48e07032c251849f16a6128c24f80cb022516ae251849f022712842408b66819711fc08980cb0942128c247848d14a62db415a814f85d22c82089c0cb169211fc25084a316d612242468b510bd62db2065c0cb1692144c21b802908c632c424684a108fe123c3ae839d022617ac4fe8a5d01ca1c8a089c4a1029e052c0aa89fb14b62634072805702261c0c3848fa30275032e5a482170a2610dc014846319621234250848f0b5612f423f875d1e76163454f8b7b13f6296c1d980e5131a2fdc04b80cb006202da54fc513169212842f589fd15aa2df463f8c47153e0acc595475d894a12845f145ab894a128488485ab0b3a16340718c4b18b613d43ae85eb08fe2d12663c3991e6e108c19281650cd211f2660c91d073132e64bc83b316b119a6334866d09d532c6231851308fe321a657c58d1e6d328636486b28e471a440a581550d121c8a643c45f086e128460a8b5b13c6321c02b8ffb12f1324e649833318f931fe02d8c86988f1a440a5868904a618c439c897698030f742374b55812e0e7a1b6c49f094212945a18b750766262404b82b90aa644b41b6476d9e622e645f9833f08462fb20b3cc7d21222fda054c057190d00a625284a10946127c014837b06f202a459f8b670976059c5b483b3103226020b3c4a1094612947a48b3e81531294251849f08fe0d9c5a0402986e600a41bc8c831802128424f80a902ce144c63e821708c6153c2938c69067e2eaa054c02906e60dec60080a908c61db40718c468edb12ec81e40a98942127c5e88c47015202e44c4436d8a4e0e7a0b3cb5516e900a6600836d0a26085c3b6802902ca01bc1b8816708c60ccc63f839f185e324a63fc4a1169230040b3845f08c60d2c21b8513084631fc4f18c8716b531fe1f28bb682cf0d2c0b3842317b30ccc5d741678942127c60089f706da1db4014806f06e205940b18311086e144c10b8b4917b20e7c212832502ce11846504167893e128447c8167093a2d5c63f83f107ca04fc5f9476d98020c4410b8b49094a128424e849f02b605740af84bd11f22d0c3b68bd9073e10941928caf16ae0fc41f28bf3028631fa657c49f180212f4250834b086e144c23089f719432ddc643c691029605543448f4e98ff126c7c7846e97b31aa41c98434805300a43b6c42306660d2c5d74029805230041b683110a26085c5a484a50942127424f837b0eda0f946568b8f17b231fc47c8b4317f22f1c21a865d176e029c4c44c7f88120c44231848f0b162fec1b88bf9178e10d40b5839f185f16348844bc7884e0e540ba476d8812037c21b86910942052c0aa8689093e2d5c23189e316b60d2c7a6811280532d2427d837b185e0f941df876d0ea63d7418b8029178d30be1a58bb6982b1294250849f1686117c59c4c01969230546004c1986962efa607cbfb17f23cac07c8435019e149c6074c1588ee129424f837908fe12141b3848116762d341f286771961303e2f184ea98032d24252849f06e60de423f848506ce320c33b8b4c97f7002400d80f88b1700142c54bf98a4a186c275436d86da))) (q (q (ReplayFast.packedGroup 6 0xe4c0ad85c513ee114c64e8cab18c603241e2876b0ebe0d940308c3d17822f72081c6a90b220f7400d8103064e143c18e80090a55085e1ee801b093a3cdc1cf812d064a0c9c054c3110a1e0c7400480a8805300a4792412d95f217542e8816d086100a60c6801b025a17543548e210b22165401484ea831b006c287850302cf057c63b835318f9057e1a48347196d04b6354815f00bd00a6351802902c60d9c215839a8053163435886a30d52127c218847f12120ecc401802908f62822014c49f08fe121c42781a1033e056424282d7121e0b8c454401b803611fc014403b89b6137c19280ca805300a401d80d5825a0cec1aa8bae807700ec01485130a4e035201dc49f094a00ec2518b41003600a410b8b49065a000c0b38e350c2e2d2c240849f094a2cec18e845119560f9463b4167865a000c00d8029042e0edc1e3831d031a2f341a58c76819727d41cc839f06de05ac59384ea80770cbc065801b078e00a410b8167063a00d401d837f06c60d545ee8c0b044632f21b1cb95173e088c5e14167831a00a40b3432f80520c9c00d836706da00a4289821706c632dc293832e86db128c24f864886c70cec1aa8baf0a26085c1b1832f865e000c2d5831c86c7149c5df40cb80360d9c0654327831a059e63b834b1775032e251849f0196006c289821716921db4193847d02ca3cdc2c685ab16a617ac0b38a03056e44b2193c01b0946127c06588ef11e2144c10b8b490d4619a41cc852702ce12045a9425382c605ac4ef847c8197006c014805f01961aa40afc6a30726420c21840cb8036032c0b58f24819700a402f801b08621a84792809b82ca0e5423e405f885e10b40b586a9073d006e0148b49042e006c04d84a1093e032c289805f16ee094c014801b082e0dcc0af42538942127c06f83d313ed057e04d84a1093e017c5bb801b0052128c5b38f5715da12945a185130d12057c21886a91e6e025c4c48b3513ed057e02f849f013612842528b43042e05ac79b8c2f02bd017e02f8355031a0dcc250849f0946026c5b384a51686006c0148617086205ac10b8f371e761a6c2c68ad114d62dd41b68b2904a62e9a0c6c34706aa2eaa02fc09b0942127c00d802909462d9c30b84310c460f7447c84a5168623ec5a48cab0b920efc3b587690ebe1e9402f8c7709f617ba02fc4a509420c6c795805f06d60d8c64e40cb8942127c5ab89f708a632ac1f283e918ee42445fa409b8052128425184c1091a026c5908b6d01962dac55c818d05d2294a065c4a30942123404d8b6d169217ac2448b508137123400d80290a26085c5a480cb07ba026c18783270eba0c941e881670a9e42142c6815b031a3cdc218836906d60dcc3508bf9123a002460743279572185c89340cb873a00a400d843102b6171436a869b157205ac216848d042e2d242448327064a3cdc2a7837301950e7601484a509421a6435485c502ba0e7479b848916710e76014801b0d3217140ad842f061e187430b861b091a085c5a4848907390f4e22e8722873b128419388df0151026e25284a10136056c0ae818d0866273c354839f16722d144ed8a4501ca1154391409b9572171434c869b0d9610cc49383268037026c244801a82bf00a428980d5996e0d545df40cb8052144c065401b81360f440148513042e2d2424e801b1f66421c24681910d361a7c36880d5064e0f641ce84db06e6153c065ccb7068e31f200dc09b07a200a410b84a50942127406585c502be0f4c00d89db12e62ce422983d580ae2eea00dc58d00350f4e04d8029091a123c2508cb907aa27e41e9847988a62eea1eac029098212841d9898f12d20ba449a43d39316015c4fc401b862617641cf8f3707a60f641928369003613aa065c09b091a0f440148513042e2d24250849d0d361a7c36884bf0daa0c9c06580d5073e3cdc1d983d5064a2d642a7866087a300a45a484a102ba2ae42e286d50d961224193809701960ecc5ac8b7b0bd62df2193c4a509421d7459c40cb92f226342f5898e81370c4c014821716921294250849d0946127c5b38b4311f2032c1938325085211e41e88171012e026c04f898915a20ecc5ba850b0c32001c38184eb07b2198c24a8b7912c70bac52b47038942127424f89630bb21b3c5bb4619893e128447c84a316ce0c4c00f83cb01a22d5c12386028a17127c25088f909462d9c189850b219a0c72285c4a1093e0c6c01c8b570a16015c4fb43d1894a128424f8b4308f23cdc2518b67019610a4192832711f20c4c0148513042e2d2424e836906d613ac1e485dd07a22d5c00f86610e06258c5bb86cf0a9a1acc30c8a9b05f61a9c57681af15a1258e250849f09462d9c1e48b57093a17ac2288b7917221b242ec4703893e12845ba83b3131201f405c4661996e0dcc1f58c7c88f3128424f84a316ce032c21488f9094a2d0c18980290a26085c34d858d13ea16645ba83c915a22d5c23c910906da2ca44fb825308a6314a23cc4a1093e193c65b845116ed032e24f84a111f212945a184a316ce0c4c014821701960e7c4fa83c913ee2d5c229812d991e0cfc5dd40cb893e128447c84a51686128c5b38029042e05ac59384330d52186c1cc80a986d213aa014c4a50942128c24f8029019604b45b38b430152108c1cc87ed0b1a26241d98b74815300a406584a50942127c0968b4311f2) (ReplayFast.packedGroup 6 0x1b54368801b0baa134c26d869b0d3210c42a7816b1e6e0dcc0b3406180be006c2ea80290d361a6425084a3093e2d9c030843102d627dc79b809b0bf2128424f847916ad026e250849f00ae0c9c4c483770cb90186014801b0c7e006c2fc846e80bf006c2ea80290d361a5c1b3803b8732026c79b40298036127c0148061014200ec2e985d50ba202a402f81290bc6094c218840701a629341718afe80bf006c250849f00bd02a600d803b00c200a4250849f06ce017e2fc8b5680770184014801b0076101c02f849f090e121452682eb16c100ee0c680a100be02a40308029093a127c471803a81530c4c188830f198100ee4fa803b019619a4275836f1e6e05c406486b280bf028403080290036128424e849f11f62d5c47c83fd081e101c02f832502ce06344fa84eb02261a84356861701522502089c43102d605b479b85670d6502a62ba8f4881430184251849f0052044c5a940618912018401484a1094611fc5a840618052006c03084070151018623f80610b8a12240ad80a10052006c250849d19721634246812d06c60cbc3034061803601842078407064d018601484a1029e3ecc030414f805202a623f84a108c62d6c4f1843700361794348814b02aa1a240548c868267150c63f40a986ae3d2a030c47f12f100a6014848d015100a62518061005202a4250847f16d90186054847f00360f7403086230262181c05480290bca128424e84a3091e04cc1b085c5086e053c57c858d16d20ba459082b31532038c29f85710c51053e25084a305ea053a098c13100350d8625084a30326053a099c4a1094611fc52940a98052128c24f836116e612845b383dd06ce121c52a82e3160204cc2f183d701510d86250849f094600a42428b66859b04cc054c67105a5018601480611406006c251849f0bfa0ad459184a3093e0b9c5b9406188fe00a425084a316d627b422980a91f660f544c0402987ba006c250849d005205740b58171012e018416683650b8a118c4c683b3091a2dec2c68af921660d8430343658036128424e849f11f623e44c48b770c2e0ecc5ba858d15f21acc19786430b7614242b084eb064a06c41ba8398865f185c00d843107b2001c8088326859b128424f80610052025c166898907ba006c1d98b750b1a0cbc1b1c50906c3140c2dd432f82e2127400d84a1093e025c4c483b316ea163457c86231f96181a166c62307ba006c166832f0a1e0dcc24690a3079d0cbe16682f917b22eaa17cc34b067e31a2166c02902ba1714311817107ba006c24e8397084a2be4359867b02bf181c098c50f0a06085a073c2ff0e7218aa064c6a10852026a030c0610052121423f8171093a006c57c83dd0192265c303846f0a1e140c0af8c76819301841b38399005212140b8849d00362be424f86171ed61acc3368325061e11fc243813101cd0186014816b07ba006c35485950b220e5c2198435062617540308643065e06c2030c6a9005205ac1cb8435003617541ee84850c0e143c06440298052018460080a9005104c6098890e8153191c00d406188fe040c01483dd003601840548f37073616442c6830f059a0be4197c50f063a002427542f98036118c39682178e2e085a166c58d0b22006c250849f11f22dd429583b30a1e1444284850313120e1c03f85150935032628181b08153006c1ee8061020602a406441ef8a06181a081c595064a0e7a064c02900c203240f7839f064a040a0f7c01b0b1a0e4c39681b199260d245f2410380520184064801b0362040c0f78217983231f20f7c50305561552081c029073e109424e82f90d66159c08183dd00c2032400d8349097a2f1c859867b1906181c3398511059a0dec0e941b18052040c03080c9036212f4014839f084a12741a48b8b0d66159c299842700c20f7400d84a1216619ec2dd8c830ce6168483289f916f62964577849716f906c6014810307ba0184064801b03de06c463e41ef8052040c1ee80610192006c1a58bbf0363140c246860682070f74014806108de0326188801b0942127c23188f901920e7c192836901cf17fc27540c991f20c442ff89f480c300a400d80610bea128400d85d50bae171c24e84a3042e240c48289fb02062be417d82f905ee1a9c3a08b8f17122e1c1978ad315e22c140d880c9078a039c0f786e08207128424f8b770b1a2dec1d981031319085e344815502961284348801b086e179424e8217065e2be42c683930e5a44144fc853d06e6324a197c28f1705085e21b83dd08de085c269801b09b6128424e848f134617dc4fe82e9139a0bd41598af906e615544d783930a86324a10bc0e50036179434884a102aa1a2431687b90e0e1a34247893502070dec40c406180523cec79b858d0036134c54781030942127c10b8b7511fa23fc2318b7b06ae14ec29b80610b8e2ecc2ad86e706c1018600d84d3151e040c1ab80611785040e00d85d50bae171c0814061803617542eb85c706920dfc62f80e300c1085e00d85d50bae171c08185a1069216a41ab8bc306fe317c030c2170942128c6368c7317a203241e2873300c1085e25084a3042e0e0c6368c73186603241e2873306c9085e82c8c5a820712842518c9f18ca32b406483c50ed61d7c1b0836500c23314620905917bd00a600d84a10946127c01482170d5216442cc81030b8e175c2ea805f0862)) (q (ReplayFast.packedGroup 6 0x2c43798781194e18ba231c3a1116a16041d6808708d202c437686f50ec61e8461589a91172231c30b84631c4111a60be8820874316641d0442b9142194c2f188ba87430c3c188809f074110a63fb882100aa2192213c44b08a620aa20bc58d0731103e3fb824710fd0ff604f8f3884db09b413990f911210f66448872f11b90f56793904687a717042e185271f9d0f4613982a6878f3b1478083f11bc10f1622b85430eb501be0378370877f064455c43bb8abe158435943b788b603ec836424d849a0c021cec15b02d6406c180439785ca24e21cac26512cd0e4e23b849a86db157c2b18fd686d317541ec43678be617ec275436582ba08f21b1c3630b52168a1b1cec70b4e3b5a1b0c97d152a098c58d432f84ce09a454143278ad20b4a127c52d156e093c58d42f98ac60be2125c77704960c9a126c15d047d092e126824b12d50c9e4ac826315750c962e5827082ab05544e542f997e207dc035823e85bb025411f429b812e32ba144c17b096d097e36884631f65094e178860d0f19091612282131ec509163bc8e0f043e3632116c62121c508a62a48614843b136c269854e81a708a406942098412032c1c0821d17b50826104821d843a32ec84f820d1875082610e8cbb04122f6c7dc81e7196a0d445dc4209981208b410e8209197508b66048bdb043a32ec17d9059040e30ea104d09f041230ea10ec21d041e30ea10ecc29044a2f6a10bc4ab204506c626d84d30aa902ee04a80bb0daa0e142e0418d8b92031c84e41678d761d143a387b30f3a16cc318415f85e203ec385415582be059c4918155134201d40d889e704c206344f282b3135a016404541b18dae06c40b3892302aa268403a862302f208b44eb8087042e087405789b901c63e6c2e1846f132e2c243f38d9e842f06c40aa89a102ce248c0bc86f30f02063410b89e4831b05544d0848d031908b636b815513423d242bd818c843b091c04280ae842f1af43118997097108160ea8630836306c44f5815505d626820d8c167124608144f383b50361081636682051f96275a102c16712460eac0d8c48d13c905c6335908882cf3df40b38155134226e40f689c7205a279c1248171031b0bac4f54171a05a279c2c182b513d21aec0b381eb0d9a29dc3338fc9056627141368285135a06bc30686830a7e0a6c2b7895b0e7d059e15481671f3227aa0b3d02d13ce059c1248f7d1371059e4e2902d13ce0acc4d685710d6e0ad47be89e9137214fc0d78583045a1ca42d6415582aa057e15a89e882ab3fb44f5815505c2271a0aad01f056626b47f689eb0316279c2b8853f04b63f8c7cd869713ca035c0aa807f124505561da895f1f29053e0fa806b0439052e22c84b8826709542c186c10c5e0ed44f84117822e05fc81c413189ee13c427d8f0e807700ec759412d89ba13542a8411389b213442a740e7833e2b7a06ac6a305a5034e36f81b48197032c0698c2905ee3e12069c0cb190231141028c308197311484f82011861032636785c08153190c7e34061895612b404d405f89fa0eec122403b9de20f9477540299f86170a00dc4a30d1205540a584a1094a1a4400d85e5005200ec03080a9167e305423189db168a032402f8a448193129405480290942018401d84a3167e10dc2318b4513b604cc54680c905662c32064c03b094200a425280a909220b9c5a340a988fe00ea050c3b31679026e293832880c300ec23f803b0052129425084c1161a12342478b4705d2291201dc01b00760c9c203803b064e006c030864308dd018610b803b8262018418e8035017200a401d813100c20c74001832d09b63eac5d1801b12ea02841bf85ba80c3103c00d403b81aa10dc24f8029094a006c2f286910296055434489dd00762d2c237840b05f23d2a01dc49f0052129401d8a470262128c5a0801b08c2190c59d81b101ca0c7401c8bed067e2e6202fc0e508aa441201dc029094a128424f8487168500a601d818d0052018404d805f0d3e1a6c34b801b093a127c1b384870cfe120479b86070142059404b86d30c6a02a45ae83b312f502a624f806100521a5c00d80a905120b4c40b40a9893e018406580c90151032e52f83b3126d032601d80e517ea0d4c5fb40a993fe0ecc49240a18d9e1b24303403b80c2026c014869b0d2e006c31f8367080e0e6401d842308d1026e04d80a10052128424f80c901962de436686c9165202a45ba40cb8192028407387af0e76026c01486970942055424f80d301962ca2069c0290942127c36b857116e9032605080e7013600a42508155093e034c5ba83b3019226243668b791fe2258a069c6c90dae2de40698b2881cf006c2f286910d1218b41a9862a81a71a5c3d7873b01970ba416e8a5716063c64888826d182e2bb2064c4a1093e128c5b380a10c4600a400d859d076614f436d89890cfa025c66281030a06153a04dc0a100521a4c250814b09461b5436c809b16422da4054853d04be1e8a04dc0290d960284311805f0036026c22f815e8153006c2f2869102961a242d085a701cd026e01486cb0142188c02f809b0035028603080290036128424f864116ed018602f802900361b44365806101370634244860680c312ec014405f8052018425d802900c21b54368805f0136128c25084d309b627b425184a116d22dac2a7845d0a7a32da04dc02900c2) (ReplayFast.packedGroup 6 0x1dec3b186e507220c8421488b8832702bc46584851176047c24c88468237046c23e88be82371fdc096811b1186094c0c2887f0d8208447ca411b815e232c18683110af60e1c05788cb0016006424c8080815f02bc08d856f08f622fc186831104a6064c3fb4253876a0eac4618179116902be23d88bf0d7204b443f82950fee02140c284b70f021bcc1298073015d064e0c98386852b064c129c11b0ade246a057c40f015d064e175807f108d046e14a847b117e1ae424f82eb108e0e74096887f05e60c3c1898193097e231c08d877f0ef61c143c4825311721cbc446882117fe0adc43242538c220ab4446411b873a11ec45f86b9032619e41758847092a22dc08d830d062612c41f583e11d85064e1758847092a22dc08d829508f622fc35c849f073a04b443f82f30f8e1f043c187890962182421b84391c4222e208dc193118611ec45f81790235064e2ce830d06220bac423847b117e10ac03f8495061e1fb445a8253025a21fc2c186b90626197425d882113360604299904d1cba064c45c4253861e0c441d48252885704b443f85830b3a1fdc4428185076a29a2214c72f111a03ec410439d86220c4c32a842a852b04b443f830f062215fc2c383991169094e3f688b482f30c3c1888416825b04b40bc82531efa11e446540bb8b1e02ea129c12d1f3205e4423848d117e05ec14a856f074222d4096830d061e0c4c1d184bb0af6230c2c086eb070a124c299865d04a6397214ac48d0972246c03988bf02f2211c24288bb023e05ec1d088b50746112c234877c84a7119c0c9d0c3086905e67d8812d885204b40bc829504a60e840c9839d1f36407c424885d10a206141d586b9096e1dfc38282b310722ffc409439d852a064c12983a109d20e74424885d10aa1adc159849110710e7612982b501f605f417882950742004c26e830f06220c4c7cd8fe30a6e0acc34c86970d360714094839d047e10d4041850b093e14b425b877b0f021d8c37286f3088221cc7098912888313c4433886910d621d47fa8473088113c60be80550c4913a612983a1056a208c416882f0b023e6c41582b3102a099c278419389d23fb40c9881289d31b3400984dd06020acc0ae8b128327094c1d086cd06020acc0c94179825a10a412984e90ace0aa40bc45678552159a248c17d04ce021c2c08a7c832705f40c58193109220e44288855010e015429686c1092212da2b3c17d074220fc447889d03160ad444d86b50566217c02a8567203a22622b3c087075a1604133853f0ded13a6274881a89e314fc86a44e9855210a224ec2a5038905e67f6883e825b10a409681788923099c7b6417984a60e847cd849d02f20bac488417980ea04dc00c800b010205e42488087075613a402c8057102913a666a892104b21ae443c44918922219a24ec49d04a60e8427482eb11b513a60bc82eb055e3e6c2c7889d12220eac8078ab50a66434448b449d826e0064005808109aa138c2be891a825b04dc21482530032002c2468081093a01d4159812d121620ac437826100aa3352096c3a104a604dc24e852d0032002c04082b31fb61b340bc801309ba0ad41548301025a07140ae8779047e0e3c2bf84f114d221ca24ec2b30d9a0c042c782fb02ba058424e8f450d660a94274455f861e0c4c07d80fd0aa3225c29cc72f11e1094e1298f9b1009094e12988090dae0064271853903f63e740ae83008a7315443f082531012004c26e82eb203a203c0ae846305663ccc7a2425384a60ad4405425b8fde1cbc3ff425384a61fcc17786c10aa21f840bd83a10ff60ea425b87830b02129412d87e9055e1fbc171860d101e1e34242865f1001094e36085510fc205ec1d087fb075212dc3c18581094a14e412d87e9055e094c3f7425b8a7e096c555453986260c442f18801057a196c32b82a90fde1b040bd84b70efe1ecc39e83030fba116c608870f1e7e43e4070851f0a721c422a8c3a10ff61294188831305521fbc17882b510161af43068551101216041d4855f0ef61e2432881291002194c24c880e8abf1af422b84b08aa31b5c79184e3056613a458745378a6e243436089128a6f1aec35e890a8a1721bc486890b1056142c478452d87560ed446c4515907e1cbc42645138d2e0c02288ca6d19a1142e29f8b1489e309646f7449d8032138c351866703f608f2231c6cd22323eba214c7f70852163c23188c288ef185c7104429874222d43fb847708fa22fc1d58185010e12742b7857b11961ae425b877d0f021ea437982eb108e12fc4638ab50fee219412c8429016112fe2438495117622dc2f580f2893b0e8445a87f708fa22fc1d58185010e127424c88cb0d72405c3c086f3097e248410c80b0897f127423b87f7097e01642ef8864897f1264465847d117e1fdc0c283a1116a0eac24388bb202e1df43d486b9092a22dc27384d5118e181c2f580f304363a1a25dc4591041112e61284b31196112c25cc493116d127642383a1116a1fdc23b847d117e0eac0c2808700320c34005830f010201d424e85df118e1af487484b70f021bcc819821b1b32365a24ec7f710ca124602c825919a911f624688cb08f7123c23cc2eb108d11de46187f708c7098423144698e1240d441044638fee118c02b882088c7230c3fb84690d82118c45f44698fee230c1d088b5075a021c23188bf030a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae417783b90872123c115c2db02f2236c08a88d50456208a16dc05305b60c9446a42db861e0c441898157079e1ffc16d88f085df014c187831106262344247815702f20f3c47d880105b70ed44b6421182be139c26a80530c0e10e4186830f062608447678eb10bd60e2446d815702f2203c1d989148423139c26a80530c0e0064186830f06220c4c16d8eb90422126c2f188a51156055c0bc87f3076a22ba108c30d09ce1354029860705b60c441878eb9087211fc1718211077223440ab817905de2002108c30d06220c3c75c88cf02ae05e410842ef876625b2171c30f06220c4c20c83cf022a236c424849710450b6e0af84e709aa014c303801908720074005830f06220c4c2f583e91166178c48383b911ee0f3c46d80f9087d057e27384d500a6181c21c801d061a002c188831302be3af476085eb07d2373407c82c587c2123c488844b106908ae306844c82bf0c3c188831302be0f941998ede82bf139c26a80530c0e0c3c18883331dc104a635e84b0823b0c4477a401985c20062046c3e10742055c0bc88810ffa239c31785831ea1006622b801910ba048c22b801910ba023421c830305de127c35e80c30ef61e2409488db07420472094c58711120b640964123891e244208ec11d1111030e35e83e1045612c2046c3110626194432f8129120d006627384d500a6115c30382bd08720f8400e801909c60b8c475808d12221af40bd84b50ef6048c16d812d03fa030c13f830d06260b141618e451c960f9472340c385b6030a091c6bd093e0c0c177878908f204762c3858311b605e448a408d88720bbc22b82e300a623ac08e83e102be048c34486bb0d7e245409681791112236c0468835023605dc072860482bf197c23f8906824710e4177845705c6014c4758303061e0c44189815f11b60e840bc847f111224541e78123120e160c23b88f682bf10e422b82e300a623ac181847f120e057c23cc88905b604b20afc4a5023a0bbc18783130b0e023434a878d0e861e7c47b872f113a20d40bb815e88ef1dd43cf44698d7614f459a43d98872014c187831307b1115e246845287b3182c30683d888a7014c2294261876a09842d8445387c211bc0c9443987c210e40c9443f871210fa21cc43908a3014c23744419bce0f946e7443f861a0c3c6ed83e51b9510ee1878311062637746ef83891bb110e6246843905d6245a213c6c5084d10d62a1891e884f1dbc494432587460ebc46c40538926014a181c30f0626182c21d422b84560ebc48a425b86220c4c3c4908d0ca611a2115c3a302f2236a090c30f0626182c306855080a7014c2448121092a21420dac30d1331048e25184a111d90486029812109122442090c053091220ac4868121100a0494441815711aa02342c3812282af0c3c18887ec824304840918457121605e446a858711060496174812c8247048c24088fa82471ad40bb855f08e60c3c18984a10ca6047c0ab906f0f1a225c30585388243021c042845281bf1b542e0405381be0bac0294115861e0c4c447872f119d0386187831304b5030e15480ae80a7014c24a881280a7014c24a885880a7060406f86b907c23f7c06f830f0626014c39784af07c211b40c9405383021ae41f084b50efe1ecc02983b701c1014e0c086b9093e0f84181873d00a6030c07080fb0c1a43e479f9079022a18b40cc80c509de075428f804300423d6437c871d017e1c4c25a8b9304561dec2c2908c81c3125441f40c38b9a179c31640538e7a0f840c0830d061e0c4c029811501f620fc07a8dd106723762029c3e103021ae424f83dd0606008425a877b0f0e06d406180ed0df202fc09080e1024a048c11587d700a61b72115c60d21f20c94316412186060c4418985e30906210c3ea883f02421c3483c41b58ee600841ee83e106220c4c23a80e10bc6120c4218435107e423431890f902be41e41158519018a01040ea81b501da1bf439240e187c20c34187831311263cfc1a283511d61037e22083e1106a060448b86bd096a1dfc3d9873d0e0a109c1ee830d061e0c4c22880df01c23ed423b84190e5e227487c83b7166614ec21f85cb068a0d442f88eb10d0e1e9223bc4af08d911461f0844b83021af425a877f0e0a045408dc30f062603f407d811a887f1af41f0830f062618b43e2843b8c1a046a21ac30f0626182c30685148853161c7af442787c2101c0c943eb83260f861f5843f07d60f8421a43eb87d612241f0842911e10fae213843b086e139c26a84e309ba0fac23b844b11b90fae1f5845107c223d2213c42711c911ce17682f3025a220a234c8fb0bc622aa22bc5810b06114e46a83a1110510ee2448447087620921f0c45707c21224229882487c310dc23b848908a60f8222bc43708ee115c22c845d1219115e21b84771056115c417445388a610dc23b8451105d112e2298826886b139c26a84e309ba10d2220c4950926217221cc48f10b110d622c8826885723cc81687fe8853111c415440f891e204a1f5c8e908ba20921f0c45d11d10e7670f8a1e872313fc8794295857a09c2129c12d1101049e09382ce80770c34187831300760cdc78483e51e1908464b683b30ffd064e186830f0fd5046e44e872f11ed02be23e88bf061e046c18887ed116a0e8c096887f011a161c25d849f015e232c179831303261264423817b0966) (q (ReplayFast.packedGroup 6 0x41843bf81e90f6624c2073c0c301ce045413481a1033e398c15f8e3c822b0af417e812d0235039e061808301ce06840ce819f21161f4411c86a30f1e22b2079c115033a067c3e888d681cf09a408a80e71146066c0cf80f3191a083c1108dfa81e7066c0cf820d043e37ea041c0f301860454469812910da04b44848581094a06840ce819f0c66422c11c8803024a1aa4351808302ca341416b8895115204cc15988bc82670bc40d0819d033e09a436181831cc638f471382c705920a5c14c8f46825b06740cf87d08253030c0ce819f0fa2030c08a8633025204b409288070756235a096c4d709be07240cd819d0aa6073a094c0c30c6603cc0cd819d1212200c1338f79024b03cc061811502520494401412981e6030c08a83b5075a234a092c3a90ff1048e16c82e51081048602c805b0fb5047646482e1113d046e46082d91159039e0d0819f059e0b440b286a301cd045604f859901cd03ce24780c30c6606740cf87d1002e002424680810336067c10180e189ae13942be40c381c221f416c82e710f6030c44340e181c221ec07982df107503ce07980e105c221ea079cfed110d03860d0819f059e056428982d0818706840cf8fc88177108c81f40b185a60b3c2b48bc080a7117414e403f8fd6014c01f8347066a34fa057c00b0cd619bc598408d946234bc2e78d54810b21dc02c880c80a700fc698833b1a6900fe1a18355069e3aba01dc24b04a100761b0832f072a2512005c3e10015006604282470161002e0c9800b0c9a06d2009c3511ca9002e229848d0026006442e803b015e023427384d500a6181c00e830d001620d407c80e5088210ea00cc0c30246004e00980af087217ac05d4013802602bc21c85eb0d6a030c01d84a5011a139c26a80530c0e00641878311062622ac23981210bc623ec0798ee90f82096c1c68ef4802702bc21c85eb0d6a030c01d84a5011a139c26a80530c0e0f841878311002611cc09090730f5e3bd4774838d04b5004e05784390bd60fac070801309ba045409681c709ce13540298607011a04742ad80af00320c3418783131d963ba477d8f871c6e0f9c0cb85211bce0a0c01f8ea4822b03841748439015e17ac35a808d09ce1354029860707c20c341898ecb1df6103c1f3817f2252123c41f40e1861e0c4c397805308d5030e02983eb095e11ba01dc0af0872030c01d85eb11b60454488403b81c2030c05784e709aa014c30383e1061a05e42288bcb00763b5208ac3a108720f84444815702f2203c48a853d0265038606180af011a006421c83e106220c4c46d88a511aa178c09488d10efe1dec3b887b30ee6038408a860b0772107c0a6847481c30f84306907281870c3c188831301c20f3c06140e1815e023427384d500a6181c00c843906220c4c46d88a50bd6178c77d88d10772233c24782e2818702bc04680190872014c00e800b06220c4c05d85eb116623dc41a85e3091e241c07c814910b902ee057808d09ce13540298607003a0c3400583131d963bec1f38441091e03e2057c08d003210e4029831106260f6445388eb0bc61ad447084a10ca602bc05d88cd0742055c0bc88810ffa239c12a85830a7a3cd205dc0c3011a0c4418780bb1dba0ce46a340bb8186023421c805311d61ad418983110032229c2f188e10ca602ec070848f109604942c3811a824b014c05783130622006445385e311c2194c25084390d6a0f643c687671502046e092888081c3014c05783130622006445385e311c212841ec843907c20e3419b841c8187023421c805311d61ad418983110032229c2f188e10ca602bc25083d909ce1354303830d061e030c1af8eaf071a1e2c39e8323104a3ae41868313011a3b0c02988eb0032229c3ec84390bd200fc1368e9881870c341888eba8177014c47283e10872023447583130622006445385e311c204a425086b50ef6194c1ec80af0f12161c44082e7025902be17682f304a5023600c843900a60c44189801b01860f6445388eb0bc61ad447086530176239404680af119902361d0808d05e62202057c3ab07521ff405788e68177014c06188eb061e0c44189811b0e5e0f3c44888cd104a03ec05d848f109502ee02983130622006445385e311c2194c21c86b507b2006c08f817701c20e941d3888111ce02ec3fe411b80a6030c1878311023623340bc87ed11ce0ecc3fe411b80a60e941d388e70ffa11ac84340e185e610a2061c4e709aa014c30382110186046c070833307ce014c00e800b061e03e46ed40e184220c3c08d84e709aa014c30380e08237030c1088053003a002c187831307ca0fc419980f91bb1030e1088439091e030c2f583f1122220d41f0818102363fac3e140e186260382061c211061e139c26a80530c0e0c4c06180e186663bb2061c487091e08440af84e709aa014c303843907ce030c17783b90455030e247830d061e0c441c48c991bb605141c3856f0186241c47d83ab0752200448080afa05a0b9c05740c38716006c23883b901c20c0c48886bd1ea2030a070c01b07c20c3c18986b501e61f1c3e087830f12183409083ab07523f6407080af205a10ac397889884230844243821102be10e4186830f06260b6c2f5848f12220b14758838911b6055c0bc880f076a2452162c5eb07d20b1216dc4e709aa014c303830d06263b3c1088311061e) (ReplayFast.packedGroup 6 0x2cba0bac001170905ce0008c1e82df000462e4169800243120b0c0010bb5057e000815e827b0004810412d800204f2069c0010c9502de000812c80cb000431a406180023d6a026c0011edd011600086b2807700040ba40379e7640da013c001009a0cb2000c027006e00ec0228c0305ae00041648c07068a2e82022c027006e2e841a8829f000100de01d80b7006e110c3268254806f00dc01d80b701a60dfc63880450002018403240d381a62f4c16b82c900022f5419e8bd681a7088c64282d7059200041a28c96816f00dc5cb8215175100de01b8bb5007600dc1c0826d00020d4463840378d5e1a7425384ad130a00dc2e18974806f0e04030803700cb0a64635403780c20e041a58036808b0d5c5d6403b8076011414e8000808b018413d403b807601140008353176901160308297176100ee1ac834306aa00040308c8a806f0a645d84027804e00ec0f38bee804f0a3401b80450076079c1bf828b00ca0e04013406580022ea41ac8c54808b0dfc01d81e703c205cc357823f0d3a05842de82b3017a301201bc03b03ce000401b81e1098e1ef40e4828b0d5e1a940b482c7175a3124022828118c20b4c06280b706f231bc03282f918690196184819700ca034a05bcc490436321201dc28d00760b1405b816f0516009e153840507e6009c644403b858a02dc01d80010d5e1a9434e84ad07020a346428bad0d06322433b837b0b7631c463785a1154e07545a742c580762fba153c6a50d3a129c0b081690952130a05bc28b00761ef47dc837f17de05840b48147095a0de4000817313de2eb46378139016e31c4053892d126607560ea8389080105be01d869d0d560a34327816f0076000425384ab0dd22ef41a88c7882df00ec34e86ab051a193c1bf838102c21abc0b9869d094e12ac25686e90b7602dc4ba8ca28077058401d82810a0e1a74180816e804f2fac5e98c85004e31d2143c5750b8105be0b786ab05762bd4153403b8c9a0ad414383810a0e05cc0b080b506fe1abc0b9869d0b82154c01d8529047d0a1e03082c5050e3242171c64d15e90b6e2028c1c85af101425384ab0c9a1192164c4ab095a2f9c20284cf07c50a1e143800100c22ec41a78c6a850f0d3414342c7858e00b40128b9a858f2fac0108bac84f709ec648403b894e12b401d42c5858a2ef419c8c78858b0d0c19a8bac857f14a42a9429786860a5a14fc0610672301a14cc29918e20ce45da429d99460d5c5de429986660cfc5d6427b84f62ef414bc33b176909ee1a1833f194509b625384ab0c9a11b201dc03b12ea3142130cfd30721096e0018b808493092459d425586a20002129c4fb1fca43da022c043008a1042128c6b91845092e2ba8579024d09261d583ad16b9090e29185050e3e0cb454283de845f079c7cf422b818e0f9c1e0404d809a2e32038c0710ad607e2114c1c31e7614c2108cd591da60d2c77f405189be14a42938051003d002e005836683db002c82441d3801608a20e7c00b17f100a60058028838f002c55e41b580161852077c00b01dd064e0058b3082f3002c4fa417780161d92048c00b0121057e0058f7082b3002c7d24157801632a20a5c00b04f505260058fc28267002c3e6412d80163e3a082c00b020904a60058f2a803f002c00f4127801613aa092c0c50b961c42061c0c3070d048e35185c28243183421a411d8a062a3a079c61301e5046e36289288037006c627411580363292079c4db20cd039e2c08fcc81670ec405940c3890e0dc2042c4f70ae5006604b8f368013002424c8018810306bc68040179ae6081c6b240098012123400c4009818602140d0819f00323f2404181ed1082066c00b800905ca081c106889f1f3202046b240c3840202160d0819f00323f2406180e7010a227a073c1a1033e00647e48083002e002407380810fe203cc1238d7281870b7c06140e79f320062061c0c30106039c429858304920b6442282b505660aa44088857106e20f40d780fb0c1a0a7a073c1a1033e00647e4902d02462112061c19f0032020c0cd8017001202040e982df109e1f7c06188530af6066c0cf89b71c01030e2c186c1045e1ca413040858342067c00c8fc90245006604280190342067c17382eb023a049c4224085803206840cf88c905b20b94458812710b5006606184d709ca0064816857d0109030e15984d709ca0064816857d0106066c0cf8871048626f2042c0830336067c12489bc80330acc041819b09ae13940cf8bc9003215f44de4019810a0064061805901cd030e09087e480333e6c0618085001206840cd8017033e0b8400c80810a2203cc1678159203903ce42080750fe100660d0819f024e0b843f88083030a0ec400c8f2d0d72052c40e408581063e6c06181a1033e203404283b101e6049c45881ed1a1d03ce406819b002e067c004808110b601d428840e78342067c17582e110c2049c41b40c3921e06840cf82eb05c222a4093884e8107030c04180e70c66049407983ab025a201a073c1290186039c0d0819d033e18cc84582390fca1a8c0b282d705661fc416c87f481cf039c09480c3033a067c84582390d36057408a830110c5045606180e721161aa4682819f033a1a8c357869b0fa20bec0cd84d7022a222c15c894103d10456061808301ce067c0ce87d105662304360819b033a0adc40f88c508b6))) (q (ReplayFast.packedGroup 6 0x411c7d58f9f043608646cb8d9919bd02b628380b4806700cc823821b002602dc0148f9f04ba069c7c084cf015a0f3411f40338066004c06640338066086c00980b700523e7c0d382a91e4d00ce014830b012a086c17d8013016e00a47cf800904ba069c0198f8103fa013c793903f09a2019c419814b020a0ab400f828b0256040401d80bb079606444cb8210802700a405b81ab0026001482b8fb91f3e080410c8cd31aea0d2c6bc4013802602dc0a0827505523f420a0c029016e143400981c5224a288c7dc8281028202d67e282ad1fa1004e05b8029035600147dc8f9f0026415c10082190621004e009858f201e02dc014801305020bcc2c78fb9016a050611d8f4505f205940a38faf028102d605b802900260bcc0d5800304ae02d4009858f05f602dc01481ab000a3ee428686c902de01145f88829061d02d6009858f016e00a47dc8f9f0282051c1bc8258802702dc01481ab000a3ee47cf81c520ae37ac67e865d1326063c7cc82f5016a282456d83cd0402004a0e2c0b7005206ac002850d1f720a04123830b038a09d2123c36d026a091c2be425d8436086412e42479fae264c7d78bf083fb080410d8e52805302dc0f38028826b04d488941a980e20e1a096ca3f05be2bda014c12d06260c340fe812d040208640d4905700da00a20d4ccd31afa0d5c6bc4029862604b41598c05016e158c0fb81710af6091c0d4800900520a0478c431383fa02e2188ccd31aea0d446be430d85660c4a0fec30d025a0acc60281fd01990c360fe821b040204b405b8449050209f46898e5f06ae32ca16ad0e101d907f609690590706080439541a7a1da3fa469d83371a89004e59681a7002634320d3c33706723442096c1fd019a086410d830d001202dc096823f013a05ac0b281a703da411c0fe82d504ba307407890ef05020cac1e580dc85ab0024096823f05ba411c16a82b301de0e042478495090e25d43938f031bca3b241f683f107ce0cdc77f8f071df23b9c2ea8bc484bb337c6678db283fb0c3400480b7025a08fc11d816505f2069c0f6827705a607f412e430f840208646bb425d801202dc09681a704ba0c360f080b684b33cdc12c427585020ad4071823f047609340b2827505f10c0e4b082e112dd0c064c98dba85ab00cc3e9427d80ce02c40fa425d847e07b40b2823b04ba0be413b8fae84eb1a5c1694147801205940ae80ef028d09762868412838b06ac001800505020ad415480e3038a2b6c366846306022fc41b242578a5e1272123c21304ba091c48c8abe842709d42cd413d8bfa1b1c341412d856e038a05bc30305aa02dc096813d208e25d47cd830b03d2086c13e821319fe0d2c19f83551f22386419a8256860709f4109821b1c3902de09e82d5016e002404a8449200e08fc35180ad2112056216ac2d5025b09f405b8213027a086c0668cff1c3a0d2c19f8e151c320ddc09642d584fa02dc10982d5043614a467f8e1d06960cfc1aa8e151f2238647118035063a153c230903e85ab09f4109832284fb0e1405b42598a622dc212bc2130436388a0a0c14104ae09642cd426b84d60b9c1728a5084eb0b9c1cb426b963e0bac51b404b80ce012c82041fd8d2e170a05bc0b9016d050679782e505ce285205bc26b0432084c7b1813d1ad609d46b38cd1016e0cfc0a08d6882c307540b08292816f084c10c813d04d635ac7b18501061e158c00480b70afa411c0fe4275842608646b5834b19a109ae10982191ade35ac1ab8cd082830dd4096cf3b161102de2808563016d012e033812d0282012c0af40b78afa0bec11a85290a9e06d405b41fd891a25d209ec21305aa09ac09e82f50dae09d47b1827d221e2f0403384d10ad2034c15981fc84fb09d4109831084eb09ac09e901d02ba0b5410985b704ea01c482c90571e6e00347d582191ad6334419f8d6884eb084c181413d843604f41098f6319fe32fc7d4413d842604f482c827482af00240ab413d84d60b54109830f04fa04f405c899084d70b54109835f0a020cbc1358303861e09d61c1830d04ea0804181426b84d63e64209435f85aa084c7b1820104363804609910f17821364268856901a6153a197c2d504261404100832f20b20e0c679830d06720d3c6fc8dfd066b149c3dd432f81723012192c1d5024d0b5610982d50647086c7128cff06ae3872189c0cd18090c46100821b1c010b5616a905904ea084c1c1830d04020d246ff42d584260b5410982191ad60d241bf8d66861f080410c8d62861b08046fb42d5843235ba09ec5b720ae158c17c806d027909f6294800920ae158c280800d00da07dc093827d0cd60b4a0abc15705a90c0e1a58cf2827b00242a385010b7204f409340cf819e007a179d1250a0e43c2178c9d112863a12153c2a71c0d0bbe00783da85db2b6c2a7424b8a8e092a16bc6990d521702164c9c11cf90b1e27e8c66858b07e41628b24850f162414342c5a0ae07e41ae84d90192154a153c21f1b0907fe0ff89be83fb1554592817305ee07f2057c2f7015e011214fc58d22590a7650589d48203040406e42999e920df414d411b875e046a11ec4590762109a06dd0cb01b507c635e818500b20f12097c1f1025e405411e42978a022ac213dca010c0d000600083ba84db00042df414f8002053a12ac0011621085600085d883ab000457c41978002) (q (ReplayFast.packedGroup 6 0x541e5812886e305fc0c18922860f14240ab4305860a0c1c75640af8a9202ba0d9c3fd0365092627e8370846f159411b40cf8342033a105c6a9041502be36780ae80171b1c00541018a2e092408043b5802636141068e3c847f08fc01481651f5d09261da8248879f158c4a89012846f08dc54541b387320e6c02381b28773346473b83451d050d1e30680fb1e950cae2c58c3f025108460f282be826708441a383490696357a04fcf9702650276571809d013e0caa099c1330a62133c86f41d183ce155a0e5c1d1039633e20cbc19703d10d4e012802d19c500ee01d825a869b0d340e1423988460f5a099cf970a6204cc56e8238869b0aac85541dba202381c74181db1a3104fe1e7813f06a60d341ac8d3486a704fc763834f1a950d1e69e83571db10b3e1d883af129108466658f0482870f8c218413f86aa0d1c1a98d388077050c09f803a82cf0ac4237415982ce084203dc69900f504be004812f059e05641dc407b8d421aa403d43e38d421aa4356807a81b7036c85043338dc60b9c1728a6086072f041ae4217866633a20e7c30305ce25bc16c8964825704ac09381cf042d0f862828fc483db163c0f643df95b2026a1ecc6d51fcd0f56008855687a305cc09342418b3209021e7c7cf079e355c1a48d36879f0d5c1a58ed08483027c12043c580260cda1e0cd21077733d41118cd487730594120421182fe25da07bc0f704210eb62828ab087130254545417982f20e62061c4e1071102de06180b6825b26ac09643a181a6155a1cbc52905b900ce2b48565006503ce2da80f2872b0f5482e439389b213442a9424f849e299a1c6c6a10d2e193a13ccde10272367a05bc279016d06a60d48202871701c4101438989a615f2139c27305a61a841e8404ba152012a1b8c023186d0b2600982c886c3004c4e441f1876207c209ac0110269092e004824a83db422c0f6433d8d860cf21aec01313790776009899e82670024099412f8cd6077204cc099025d06361f4818c80a71b0c029433d8a822b5a19bca2514090b4600983608537056c80e4279870e12041b842558d0a355a10bc2150861077613c82d0825304a421841059ffe3eaa03dc105008901de03b807b003d07660ee81d919f5082e350821683eb0b2c80941b586b2345a0cfc0131419055e0ea860681e709545938126815f06d4057401181720e1400880cc80170024005868280bb008c02e40c9899e136c3034069a1d601a477983571a8901a619e833f1ab900460ab80130172095c0fa854915ce01a40cf80c90b1216348878ba30e3e004470781ff00060c4c29580f3063a0d2c19b419f80d207d457381570172095c00980c9221e38140ff833f19e901a605c801300d2082c0cf83771a420d2c73940c9819207d20cfc1f515ce0e2414d819f1f56000c00885450652082c034854902ae02e412b8013019216242958d2101e60d2c18e81f6833f3eac00686cf06ba067a1c4c0690416004c12cce7d067e3482105c06900263a12034c1f515ce02e40ab838900d21b3c7a4820a80d307d45738259017201a41c54259871207d457380b902ae0a6c1c6820b9f56003400180110a8a0ca410585490d9e004c2e082591a12162429580f3063a0d2c71c438d83ea3eac0068ae701720e2e0ab825704b207fa1c4c20b03ea1b3c0ab80b904ae004c2e08ae7221e0b24684833f03fd07d60ab80b904ae07d400981ff06260cfc1a582c91f1607de0098a3a83eb055c59280b904ae2f047ea8fc50a0a004c0fa81f70696380c1b3c2211ce507de0098cf5044234820fac0132061067e0cf854503ea0ca430b80ae831307dc0c48a2905c2290a197c3511a410c4e0098a3c8213042431083d083130b641738a3282af02e40c4838302ae0a9e00981e7141906260c4815683ef0b9417582df15f507d60fb81f509b21f8a14ec0130533362c1068e408313079c0664157856e055c06680b900260e0c5064157862602e40f28fd520b20e0c15385470892055c60685b9205a0024009829d13aa28b40c48191140a254c2368425074601840e38299129a0b9c1728a4a862702e41c081e51faa004c4de81c9017230a488780df089209f45e0856900260a0c1428a39065e0c4c1b3836d99ea0d2c7014367802608845ce8e7286cb3484742833f1cf90d8674782211c150d7e67a8e050672380a103c013185a081c5fe42a78026381c1038e3c843f004c15340178026005c10f820d1be9005e0098016866b427c19a43378026270a19ac013185a416c5e7432f87ba05a4301432389f22922189ce07173a39aa188cd1d067e39e2187ce3502d63cda186c64d1f9d0a8e0b582a3047d0be602b894a85e741447a242c588fe3ff213ac3f5183909761f8841a84b32f0426882c484af141c7c0424788da1224235412b8a4e2c9a026c2f7008a0134095416d8d5a05b421942178ada073a108c0f1003d080610882011a760d1c6a64201869e0d5476441fd892a11ba091c697024507168558b70834f015c4a4416f9e4e052e1c08b70828f0e0405c4141886e1eb2095c66b024d041610b861d024d04064b883a912f502de1c98386806718dc320804480530be411d4013816e00a400980330202141c7c18f81000a0b143e441018066004c05b80291f3e07f412e80ad978213447c04033816e00a401985071f02004c0568f830006) (ReplayFast.packedGroup 6 0x356c33b8d58816b298422c89a680db08bc28381e70002066c05a806d0362052406f81e70a0e0a0405a806d0aaa14947e2803f08da08b415d829b218d02d60e8806d8c9a00fa028c1391b2500060008f9f00a201b40098d090706083466a4001854e143489280b5047e067c00081930295095e66b834919b901b60368013141a27540c98336847f37ac10bca0d032f0a5c4ea4123981a0062036c383024607ac03683570769048e7cf806d00a2004c1ab8e3c80db3e7c1c1821700a3079c2868281032e014403683cf2026048c169421783ce0a72102ce950b9639920dbc1b70516081410b83570026339210bc0131b7d08160098dc4836f085c10281b7025607420dbc217040a079c14082b5045e04ac2838a23052e06dc1c9857d047e33f451742058516081410b8de919de0d546f24217842e064c0f3828b04ad0b1632681d084af095c162833f1f3e339a162cf9f1b95095e7cf8dce842f064c145821706960ce210bc21719d508161028f9f051608940098d611b7a095c6e2835119c9081614582250026079c6728dc51ac20d441c08dbc815b02b405c40d9a0c21dfc3d9845b0d7a43f4306820501b10afe1fb846e83c7031c8588956802b001c00a415f83c6057a151c6d51e9109f61848304816f0b1405b416d97f60caa079c16d01e509ee13283d284ef149c1ef4269886e0efa132c5c3009a17020c4c189144d0276212809c83af108c0eb425b8812162a10ac527009a0852128cbc1035106de28381b6849714a410ac30d025505a62c6816882c33a6c76c8f751ba501361c2824b0a9a04ac0b0840908d616dc2dc84e10256058420481e70a8e1404004861b009a09442c5821484a304ac2a68161091e253a0b0c1e7066a16dc12585b903ce058211bce6b04670984703421583f6005a104c58b2081078e0098c29185a083c1c28c5883bf102c49d406b80d608dc0fc80d283ab027482e41d3873208dc1cd418d822206320a9c2ef1ba903c602d817f0d8615040ef80f0825704ac00085470b6e0de41bf83df007d04ae00081530b7216dc2808009049615d410a861b025601ea0e5c33f1a3901ee03d842c80030dfc000803e838f16e4280800900c205cc0e98554838b0cec1aa8d1682a7004c0a982088003004400082f505f608244c88153974a0d5462640018a4e14042aa863b0c8a16e42db800901a600040a985dd025704ac1ba83c48257149c1ef830f025506de0f182be836b140c85c41ab8026399a0cbc05120ad064e28381e70a4e43220abc5030c86101c0f7867f0cf607541e8415383260e320a7c503008a071c0ab414da08e2c2209ac1cb1ef1046e22c811a825f09a41d980ae816b04bc28681e100a23e7c7cb853116e2078405a412fa08e04bc01485930026165c1bf832d13a904be286828100a204ba096c6b904a2326c0a8814d02a6415207ec5cb018a0b52078c26505fd035607e844714e102be0be805708ba1afc53987b08127140c13d409189ea1cd439b80bf0f2613343d285730a6a17b203fc54d0889012e119804a80a3158c02881ab000a2fc403f850d1f3e0a040cf858f001202bc2dc855515ea0934151861f057501fe02881ab000a2fc41408f9f0a1a0bec2098667012201fc89683a0812301440d5800517e20a0428684131f5e3ee44c9407f97e2104c231830b141901460f3837f033d007e5208e7280330adc00f809301aa02e41be850100fe01e409a801900a2096c0cb80b91f5611bc0da4051801202e40188659002203c4048805115c90356049801f017211240f2828b0506035405c801102260c0a06ac09505ba035480340938172007c049828b07060df403f81e9025a096c15581c503d23e340dc8f3b21ae0cb40da412d85160e0c03c803103d203c40278b70819f0cbc7394093817211240498079003e0a0c145800903d2004c1ae827d036e03dc0678a0c816304b40588952819f11241ae827d00260ddc79d846f132e14c45134093803e00c403c8191017a024c067865908923e34145814f06b907e62b481f8803f0adc210801e832f0044280848d05d9007e05c801f03ce0acc0cb81e504ee0e041e242778022044c21b846f09260c0c03f8011208e004c1998be1133a40c20cbc1e700fa06447bd80bd08920ff20a5c01313a9007e05c801f056e1234249838108de04fa00fc01f00fe0c0200fc01f01720e0409f4077880a0e1a00fc32500ee065c05c807d00f207a4159814b03d210dc0d08011036e007c13b90450a62004c1dc899d066625740964197817201f403b8449055600440c88f8d032e02f456d83fc864f0fac74c414b81720d340a5432580ee0a4a16cc3451ced06d64cb87e683130d0c1a081b482eb088c6c340b1875202c451582d9146902c616f82e515e501de05c819b05660a042248659064a02c4193819f00ee124c0c4407782ea0fec06e8076864f30740cf432583c2025416e90070d46350a177c1391b2d075e1778330832f11240cb41cb8396075a0a7ca8b064e053a019c50f0c8200cc19243fd80120d74048827d04ee42620cec3fd1631013e0ce804f003d0ff658583a916350fb609883ed1db213d476b43ed89da13bc76d43398672375a1f5c3eb1a560d2469243eb86ae0d2c74d43e386ae34ea1e7c3cf0825095627d843c83b3281c0ec82548687347c1a18e7a8797368c09c8de4802b)))) (q (q (ReplayFast.packedGroup 6 0x2c2c2bf83a5002626a2098c15500222a0c2ab805b1f1a11bc6ab4125963a3df45664115869a07a2036c06d02d1043e0368156821701b40e3407b80da01ea082c06d029d00ce036803281fb01b4183403b80da00ea013c06d004d03b6036826c80cb01b4032406180da0182022c06d008903a603686c90cca05ca06fcb6505d6293a069c40b2021032e0be9008816b0b3c4a383b3154102b603680d2815700041c740a78d02101c300812b0a060bb2052c0010525028e82e807103a502861d380a08123163413b8416811f163436a8f490d1e0994794827b06f206c40bc408d8b920fa406390a680d70004034c06d002201a40468389012a01ac0894069802601a467a8e0706ae3832034c08d0712136404b83cd044201a2046c1ff062602341ab8360811b0c4c0ff809702ba041419f82c881130d2c0fb408580ae251203bd09109a6309a036c01300da0bdc17d8c2d202630a462c8225179d01b60f58001040d018e21190c080a336340538e84808302940558da2803300444d84001851a000400c80131a45006614680010032004c7434019851a0004036835700263a52000c051036e0a0400c84ef000201040108063183a0f7433b883101fa0d641ab8e9d04ea3a7a031c1b700820084000801909de01dc0288281051a0a2c33b8063010a3a640cc85cb01fa0f741f783c706f63aec184855b041e02447278f75057a20cc2688f810246435c2479136810b00641ab804080c70004020801900ee08941ab8d92808301dc03680411a6a018c12b82191a29018e03b801909de000402086771a6a168414080630f2234942e5819900e60dec0658d330a3e0c2414840638ae608942ad8cd706f634ca020c28d183a124c1ee8001003213bc02881b705020e0416d83fb092a122404686770be21eac05a86fd19b6310c6a84001803200040db8281051a01040318c1d010a34b41c082db07f6337c06f8d53214a3f84621408580c60064000835706b20b6c77f4063803201dc00080628083006403b80010082018e1f18ec8808300640288c1d07ba00040db82810082004c690404189de008407e83571d45006603b805100da00040db8281051a01047818ed71d56330c6ae8761183a031401083dd092603b437c80bf1eea0af47498219015636cc7c082b30032073a020c06d0082086c68f404189ea01b408a807700a206dc140828d0516008404283dd183a31ec74d8ec70cee066406285cb044a36541bd8ebf0612156c1078e51015a17b43d287ab0f4e02fc38986fd0f260584137860f01d215cc15e82c30582042c087859f0b4a42647a38227014602240208063011d02b604283dd183a01b403b828b051a0a040db805107de08946ca84f50cee083c7288ed10002188c056837b1d7e156c2b98791017e058415e909908de0f64247848d14c902b600083631ce102160db802109ea01440368281010a02b47504085836e008427a807700a201b41408085015b19dc07e4085804213d474d867710623a9c13a83551d5101de028806d036e0a0403b8f5d0eae1bfc3a680851a560d2c7504085850206dc03b80511eba1d5c37f874d000205240db807700a23d743ab86ff0e9a1d443c987530f2e0fc40368001051a04c414086770be2004c26580850b42398a03bc28d00da0c54099405180da0a3403b8133015a0a3414081b7000201b403b805107da0fc47ae87530f2e1d3c75586770be2004c10240ad851a0a040db800100ee014405683491a9e349c6a6867707e23d742e58254815b01dc1a8805080ef01b400081b7051a0a2c60e8077070233b416d83fb0272369c6d98db503c636b203bcc1d00020a2c056837300ee0e041e54077800206dc146828b070201dc1fd82790272369466c81e31b3902b61b98001051a02b40a581251ded052e27680ad183a0f740db8281051a04e40a9814b0702366a0a9c3811b1d052e33b85cb0be207443d240ad870202b4092855b0b4213bc60e83dd036e0a041fd81390cee15cc3ca879712ae17c42e58d90824b13bc60e8001036e0e0403b83fb0272337c6d78da90042189c0c640ad85020a340d58c1d07ba00040db838100ee0fec09c80c519c200846d88dab0222173c07586f9017e0b7c138405180da0a34099806d05020c9c0c9800100da0a2c0cc85cb015a032c0288ed702a638c41bd81e10452052a028c193015a01b40288d951c5e0dec0f0822916e1014633b81b70332172c02884c5099202440cd4051832606dc0cc85cb015a032c092835700a10496000828d00da0fb41bd81b7018a0494106830904fa38b40f08228824b156c1ab8eba81970004146806d07da34d469d8d3919ae340c1bd85a10cee07841148d331a6209f42ad851d019502b62e5819900020a3403683ed015a34d469d8d3919ae0dec2d086770a3e34cc184855b01971c4c3c88572815b000403680ad1d920d5c76b40ad836e032c000828d00da0fb409b8281051619dc1168d9506f63afc184855b041e3944033913700323e0405684cf09a2134c79d81fb057a0b340b081250e6202fc2908ed10f4a3ad44ab81d71d9908b62e580c50a3e0d5c028837b1d760c242ad820d85be1c420e8c0bf03370b7c7ba4193827206da0a5c3451d6d05261a88d2c80db052400081e700da149c0a58fab00063e0a0a5c507130615520a4c06d0a4e141c0f3855281bf) (q (ReplayFast.packedGroup 6 0x122424782d702da1112011c00d0026008a00ac00d05160112006c0130a9a01440368015132e111400186d50b8a056c246854b0a8e013400482a3050e0994093814301e62e8c121800d016d00560f3854d00a2000c0368547009a079424486e900120b5c00a8027007a07b40d4402789121ba416b831b07f6002471a812906d6009a036c05107022892028c1e700a2000c02683811ad901460018336804f10b401384308047008c2a686e9008b000c02682d08047000c02682d10a9a01442a68997008a151c02680030046009c218854b0012082c07a801120860912013c16302b605ac6578026808b000c036810702d6056c02280230a9601342a3800900de38d4105815f048901be2018a2e80db1534001842f00a30ffc4cb4045882e008e01183771449008e03f804d004605341c540238006152c2a685470012008c7de856b00f60f244cb4023809a080a001c0130005001601189f28007000c4ea80050926151c0268003000a079c02884950089017e73682611c11011600880451e921b5c1ee81c9046e0ccc1d8821280a30134001800503ce00447d58b09092a0ef40d44045854640aa002c0030a9a01342a3801101961b5415184bd008a09942c4847f091e001402883bd1f5501462a68003017e032a002c38700de009c4ea400380da00142a58381080a0b6c18e80031f560134047854d00be0144057ce050446360a028c33f12850016798854d009a0e0400280d501c601441fa846f08d602bc211836481c710142378041015e348206acdc7080a017e057846e800b3cc418a854d009a10140f3846f091a02bc74b80051c1d0146159804d039200440098d211d12101416d802107d2259c02f8e0e8083010402840cb8a9a11ba02fc2c70e361bf402f82e91eb101b602682a31586101403640bf93aa02be36a8044813f1024104408f80260f0203fc54d0a962bd2002c54d0a06428c0f785c70ba2002403f81050daa023c026809f000a3a24736893b02e9027e2a68ce506aa11bc6e14005809a079c0e4802b000a1c544f08e7312760912002c54d001207bc2e8807f020a1b5400290d7066d0016281854d214607bc2e385d1001201fc08286d5011e01340f380051a420d542378e8e800b140c18e8005127602fc06381ef0b8e30e44c38203044607ec14a8d80811f153402681e7039239fc6df8e850056278438a8769011e39ac49d82f0811f1bec11582310832023a03fc54d03de171c28190a3009a079c0e480e300fe0a3c2358419013e029c1b3839101961c5473f80af1b7d032e1c8834b0e2a346c67280af8ed208aa053c36d1c0d027e0ef824480ff16342a680e303de174428190a30a8e38d44d2807f1cf2072c740409d8c860474089821d021d006e00d9026811f119c740406387ee018a032c1770a062b94032812681071a04053812b0b7216dc32180fc80d7123423740658ac2019202cc1c904c10076026810a8037004c00d400b849e0074113800a80af015c0be877f0f021c14379811902a2032a019c059156e0ad4019405985ce0b94567849914350116071826480672b344dc800b12aa00cc5608087074e011400980cb0de21c1449e82a915590116566800b12aa00cc56083a713722adc00980ae80672b340198acd008a2b240418acb011e01ac02c8a6e811f002c4aa86bd21021e1c3a5892b1ee62ada02ccacd1592002c4aa81f1063e0484556854300b2061435e89b908de1f2c6108ac6810716340228ac90016255456680830dae09945378121155a403c7a481670255020e5668ab7001625541d88013158901160228acb0106023a022c00b12aa011455b806b14de0164133859d0aae2b3429e8d1e80d72b340058955055e2ab423489b8808b002c4aa8acd025e26e2019c45d1371002e019804500160b9c54b82e50932283a029c06b0179002e00880450026027400589e716ba11645f0400b808a0274005818702fe2792005c09d008a004c00589e5075e1ed2005c011008a00cc00989770e8e1e743a487830e8a1ecc382809d00b603c408d833d01aa06b45648b3b16a60254210800b013e2d82005c24102063cec78d856b0212199c029800b16bd027e2a085711aba155c326905d075a080204ec011008a004c7c689b9159605fc4bb8ffb0e8e2b043ce833c8067020c04e812300260044019809f05ba1cb400081e8813f079404f8f8d1ea5027e497850f0aba02e2019c6450c8e0624497809f183a07a40dc82350065014e4f2805315d1027615b804500222b34565853d1372117404e801302b102760088acb075e2b242468acf074a2b0402282e91fe2286a022c0e7024a0ad455b8131008a004458d8013091a2c7c2b88149161616041d281dd0f361dc404e825f162d02760088b1b074a04cc07f85410139052612f81d482670c840088b1b02aa16bc3cd87590ee20d6c07f805b013b2b841558a82808b039c0928155056a2adc098801116362c640c08013008a2c2c0ce85811376150415b8a82808b004c58c81330d8e1664098801116362d541d78e81208a0274333804482673fc4135413182aa09a422c8b1881cf0554098845d1efa0acc0c7813301ce3e6c56441339efa3e6456780110ae22b2a073ca6f00222b2c29f80e71ff22b02098c62302aa004455b8b1b0d7614f422e813105562b845998f430f6e06b43ce904705ba) (ReplayFast.packedGroup 6 0x9c55089b100321af40338f7e8053009424480190169009e2448a95091a26c455382b5001a125c1548a788033006401d8a868033004c0148a1100322a54013848b00d100a600c84951529006600c8aa1091e006455082fd091a01aa00cc019089e004c5f0402780322a8422c8aa10d8a3dcc213874907461e0c5488ff11f7e284200dc42300ae425a007c001001e012c326801d0036004c299806500e6018401381f903ea096c05240278c9a01d400980270706275200ec01d0c9a123c0fe401d8002003a00dc0010036003e095800e803700f42c78003000201bc014801d003608ec125800e8053163c00186d720d6092c126401d807a01bc2c780030002091400b801d049601cc01482cb05e6306a00dc01300220024299883300960194095801d005e0b2c7a2801b0149012e000800e805f01ec095400f80060044122835d009a2f0401e906b001e0a14017804b14c500be026802e801f0d74122804d10662f042c7803d00222b0c2e082d31e3205948218f450a52003c052404d86ba0134037402f848a0d745e083810026053401740658a121a041c2807715b6104c07080c300ca0a6203bc08306fe283203ac52700fd01ce292807e80d700445438a1100d30ba4553402f93a608841af401b81de027a002c02f000900360068aa300360034551848d05d62aa200dc48f1425003600d8aa9001a01aa00dc01300362a940068a1300e6252c03a8069011501ce0068a1305ca3e64544401b8022252c0068a1300ea004c0bd900d1526021c1d590330dde1bcc3848781090a2a74144811f09661a2c00d813b021a26ca006c00d151212641738aa8801b01dc039800d154901ce048808514ea3da44a586c1002626cc04d80730165026e0c582e11fc629fc34b80d6810b1efc3d087831366060459b4077810a00441d78aa4801b26cc009809b00ee004c008894b02fa0ec422c800c80ef01dc551409b80220be44a5848f15460ec4096809189322aa2042c3b1129501de035848d155101ae1758a1280d30be44d94067834e26c2031c0670ab1016e4ba8006809b15942b480ac80930a3c091403b8002063c01d8069017900ee1598013002202e41c182168073070c0e0839e804f000400b40258026001a007c50300a1001e00380c7066d001e0078007004a3cc44ea40258772003e012800707e601dc50683f3184e136c83b9097009200ea003c0390002001c012800f004a0fcc49d8026807336fc0008e07000e07247358a1907221c6c3aa80b7000e008600180090139003e0f480bb0771001e012802107ba001c007893b04ea009e1bf82f0801f009401083dd000e27542938423212e0ca40078fad09a617740d8829f01d9001e01080391b7e0ee401380071d0e0fc4735837f01a9001e0128063000e034c50c4039809a00e4506404d804a034401083dd01f20ee42118487219d009e0128275141900860128027143209d401381db004236fc0138a19007200941fc80d1051e3a1c07c8499152e19dc8174027804236fc79880250c9a27540d88c2680430094013864d0042149c211832908da155c03f82a28043000468c8021004e193401289d507ea24ec1f080b9026a0212013cd191d06000416c804d1cc600942118e831c0e009c279879714320fd423586230c8e423c743404d804a108c1eb83f51431008668c8021004a013431e80eb018a398c02d8e8314320d141fa82391ced016e02d80251a320084026863d000203ac0628e630bc20684060806b012226b42f081a1026a14a4150812704fe1e640f980da812300941fa89d480d7149c2118ab1024e0f6c04d836f0121016e68c8021009a18f407580c51cc6009402d842307e60f5a02dcd191cee0d14741850513a9013600080278e32009468c8e07004e3a1c1fb85d501c6143c0ca8e830c8642fc2ab8607000e008c0748368804f381c38c8025058e076c09a864d07c202ec4ea4025800201340128e8708160f7401381db0195009e02680251d0e102c0134025809a00940008e0700b610346df82c70392076c09a864d07c1016e2f2804d0812016c6df4025809a101438d8755009a0f7468c8e6b004a13ec18b404d9cfe013474380011c0e13f40358dbf01921c5438c87690f2e0232064c06b1b7e0004703804d1d0e0b1c0e481db026a19341f0805a80d701ac7418d19142e031e000837f206101ae68c80011c0e01347438e7f1e6239ac1f282831cc601ac71382490e2a1da484a864d217501ae000804d1cfe3a1c7988e6b07ca1724294806a80f71404171406b9cd6381c129862300fe40c2026c06b1cfe0a3c6df83e71cd60e04026406b80d6000409a807b03b501ae0358dbf082a038a035ce7f0c8e031c741802300d60322063c0e71cd6307470384f30a360e0406340e7862a038e50c8027804e275206ac38105e1032e73580010465031e09c8d8480b739fc74380011cd6016c73583e7046d016e0638d1900b6097205fc52700a102de7ae8e868153288415b8ae480ff1404028407b8a52008a016c02f06a500ae016802b19ed01be26c84d100a101b61cb805080af003c7d640518aaa000c2a7404d8002087a022c5050e423fdc2a7403d8c9a00f40958ae6807b163c55940278a4e008e0da80030151005630683b701f606bc380400d80ae12ca001c1e7009a091400a800d000601342a680310046))) (q (q (ReplayFast.packedGroup 5 0x348401481111d1e001c326802f04b100a6007800d064614146908211070238ac0208043039a0172011c355000d0086749801586ae001a007c00f004100160168005002900260048022804b002402d401d80120dc200cc0090c71005e004897e8023259c004d05f002201240044011828e02e40008009003a112432c807900fa00640918b71009e005c0048123003204fc3238025057d002601d802b00020aec01480250cb2002401980ab054a070c5b88141136a0762004c449001200ec01580010576009401b82a1037600447d782cd013200e40068a6301ee126a01cc03b00560aec01b82a100221e1400481bd089205c409382cd1f5e000c00080250632126a008c03b208a004201bc0950892196401d802b057602e41399006806700ac1ea4011804a0042015c013017200ac05c8029055a05bc055402b8c9a0e0419b4029804a00ac05c800100f2000c04b837b070200dc189802903ed00960c8800300a500460128011016100ae0128011078500a61a58024804f02241894023a08e016a010c003019900760f480198246003600c86450a060144293800d007d0066281864500320004028852300de000c122835d178201b40314019803a191424c84950125005e14280dc802b00ac6db400d8042190c011806f0012148c0d8810e8017009c00a800d0032279c00b8b1b05522bac0058019002a003400b8b1b16c603647cd8b5c804f009c15a8b1a804f006400a800d002e279a00ac2b7002600e2005c0150572003400c897d001613040508a7b056200a4055400b801a00644be89e700aa002c08082b115d60e540198027010100564f38b63003225f47cd82b316ba040400682a9072a01545758015006500e61598b1b003225f40c18b6318ae1d1438289e7002e003449e82ab15d5006601d8b1b00320b945274019963612641738b64802f25f41318017091e293c4be8019026e123406f401984c6005e11e8b5c80170ad400540038026005c1bf80390006283200bc0010026001c00b8421007a00644ba4017807a10844ba83751e7600e4155801703d204540d94019833e005e0008039056e00240f285010032411c1be8071002d00f61bf848d15b602a40cf403986fe004c0cf8197042a2752017c505017d00a61ca8027837e011c01c4019843a01d40bc400d801a009c33a82a91c91003600c800d004e19d415a8e48803329e40138019129226c40be8029152a1ad42f5845500ce0d1a013c013154e00bc0138667027a0dfc10b4027804e2a9c24c8a1c805f009c55389b1003200a454a8a870932284400684550d7e03940098067022d009e15a800d154e12645088029152a) (ReplayFast.packedGroup 3 0x7e0e283108013007c0048a0c803f001c001801f0702008664a8357011d007e00480070042000c00f831304060d541bb839d0c9a00aa00fc0a300520adc0174009800e000c19b8027003e1934004806f04a1003e00782c48013003c004400b801e002a015c00f008900a600783ac804b003c10e4023801e29ea010c00f0049006600080131e620064053401f801e2aba00cc0030032068c1224015802a348200cc14500620a2c00c835c802b005400f8e7300463a3c7988020803f0d2c0034015801e348400a8e7300523a4c0068001003e383c1a78e8f00b229ea014c0cf002b000470780291d26005469040299b8e)) (q (ReplayFast.packedGroup 2 0x3c0044005800600540068533000e009c21b8019001e19340118025039200a44ea89d9014e00140d287150e321da43cb802b003615dc00583b30566005c008826100be007449f808d1b7900ae22f8246805300bc0148405213500a601a80af067e0eea013c007003f0cdc00f802f066e001c00f82b70051) (ReplayFast.packedGroup 0 0x4c0038005141a000c1c0800100410016003801f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23949 : (runProg 6 (evenMask 217) (s23949,get4 s23949 0) p23949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h68 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23949 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 (R u22 Z1078 22) 30),(R Z5052 u76 76),(R u30 (R u22 Z1078 22) 30),(R u30 (R u22 Z1078 22) 30)⟩,⟨Z2170,Z6195,Z2170,Z2170⟩,⟨(R u90 Z3007 90),Z7200,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z294 u86 86),Z4344,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5260,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6562,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u110 Z3220 110),(R (R Z7547 u88 88) u104 104),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z550 79),Z4700,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5694,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2568 113),(R (R Z6765 u68 68) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,(R Z7826 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),Z4889,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5872,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z2814 63),(R Z6946 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4080 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 (R u22 Z1094 22) 30),Z5100,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2214,(R Z6268 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z7284,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4472,Z353,Z353⟩,⟨(R u92 Z1369 92),Z5307,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6620,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7615 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4740 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u36 Z1770 36),Z5738,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),(R (R Z6804 u68 68) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4914 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z5964 u68 68),Z2029,Z2029⟩,⟨Z2871,(R Z7019 u104 104),Z2871,Z2871⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨Z2248,Z6339,Z2248,Z2248⟩,⟨(R u92 Z3110 92),(R Z7408 u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨(R u30 Z1453 30),Z5481,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2505 u104 104),Z6687,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3272 63),Z7747,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z4773,Z708,Z708⟩,⟨(R u36 Z1826 36),Z5824,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2666 36),(R Z6851 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3578⟩,⟨⟨Z965,(R Z4965 u76 76),Z965,Z965⟩,⟨Z2107,(R Z6020 u68 68),Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7089 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4206,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1198 22),Z5189,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2271,Z6412,Z2271,Z2271⟩,⟨(R u127 Z3151 127),Z7488,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,Z4656,Z460,Z460⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5601,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u113 Z2534 113),(R Z6730 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7775,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4838,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),Z5849,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6887 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩,⟨⟨(R u92 Z998 92),(R Z5036 u76 76),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2139,Z6092,Z2139,Z2139⟩,⟨(R u113 Z2958 113),(R Z7153 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1082 22),(R Z5056 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u110 Z2175 110),Z6214,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3018,(R Z7209 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),Z4368,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1324 90),Z5266,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6568,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3235 63),(R Z7555 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4710,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,Z7834,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),Z4894,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,Z5903,Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R Z6954 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z5127,Z1130,Z1130⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,⟨Z3092,(R Z7317 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z369,Z4498,Z369,Z369⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5312,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6648 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7624,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4749 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),Z5743,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6812 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R u90 Z905 90),(R Z4922 u76 76),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2038,(R (R Z5976 u68 68) u88 88),Z2038,Z2038⟩,⟨Z2878,Z7025,Z2878,Z2878⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1186 22),Z5169,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2252,(R Z6364 u88 88),Z2252,Z2252⟩,⟨Z3114,Z7421,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,Z5490,Z1465,Z1465⟩,⟨(R u49 Z2516 49),Z6707,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z7752 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4781,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1830 36),Z5832,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2684,(R (R Z6864 u68 68) u104 104),Z2684,Z2684⟩,Z3618⟩,⟨⟨Z970,(R Z5004 u76 76),Z970,Z970⟩,⟨Z2112,Z6032,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z7094 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,Z5210,Z1202,Z1202⟩,⟨(R Z2291 u76 76),Z6535,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3162 127),(R Z7522 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4668,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u30 Z1516 30),Z5634,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2539 113),(R Z6739 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R Z7781 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4854,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),Z5854,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z6908,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z5040 u76 76),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2146,Z6131,Z2146,Z2146⟩,⟨Z2976,Z7165,Z2976,Z2976⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1086 22),Z5070,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u110 Z2180 110),Z6224,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3037 63),(R Z7214 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4444,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1334 90),Z5289,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2390 110),Z6584,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3242 63),(R Z7560 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z580,Z4720,Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R Z6790 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3465⟩,⟨⟨(R u79 Z793 79),Z4898,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z5935,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6965,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4117 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,Z5136,Z1155,Z1155⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R Z3096 u28 28),Z7360,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z378,Z4510,Z378,Z378⟩,⟨(R u92 Z1427 92),Z5443,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2475 u46 46),Z6667,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3261 127),Z7735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4757,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5749,Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R Z6839 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨Z934,(R Z4934 u76 76),Z934,Z934⟩,⟨(R u36 Z2048 36),(R Z5996 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2883,Z7030,Z2883,Z2883⟩,Z3859⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4176,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1190,Z5177,Z1190,Z1190⟩,⟨(R u36 Z2256 36),(R (R Z6376 u88 88) u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3124,Z7450,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),Z5499,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6714 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z7760,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4801,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1834 36),Z5838,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2695,(R Z6869 u68 68),Z2695,Z2695⟩,Z3635⟩,⟨⟨Z976,(R Z5009 u76 76),Z976,Z976⟩,⟨Z2125,Z6063,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4242,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),Z5218,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,(R Z6544 u104 104),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R Z7528 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4680,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5645,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6748 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,Z7790,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),Z4876,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨(R u22 Z2768 22),Z6915,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3719⟩,⟨⟨Z1063,(R Z5044 u76 76),Z1063,Z1063⟩,⟨Z2156,(R Z6144 u104 104),Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z7185,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4064 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 (R u22 Z1090 22) 30),Z5094,(R u30 (R u22 Z1090 22) 30),(R u30 (R u22 Z1090 22) 30)⟩,⟨Z2189,Z6231,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z7263,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5298,Z1356,Z1356⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6597,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3249 127),(R Z7590 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4733 u76 76),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u102 Z1755 102),Z5734,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2595 49),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4902,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5959 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z7007,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1176 u88 88),Z5142,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2243,(R Z6322 u104 104),Z2243,Z2243⟩,⟨Z3105,(R Z7401 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4532,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u92 Z1438 92),Z5460,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2479,Z6680,Z2479,Z2479⟩,⟨(R u63 Z3267 63),Z7740,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u30 Z688 30),Z4767,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u36 Z1822 36),Z5818,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,(R Z6845 u68 68),Z2658,Z2658⟩,Z3561⟩,⟨⟨Z950,(R Z4959 u76 76),Z950,Z950⟩,⟨Z2084,(R Z6010 u68 68),Z2084,Z2084⟩,⟨Z2896,Z7077,Z2896,Z2896⟩,Z3863⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4184,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1194 22),Z5184,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u36 Z2260 36),(R Z6394 u88 88),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3137 63),(R Z7471 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4640,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5505,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u113 Z2530 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z7767,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4810,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1838 36),Z5844,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2699 u100 100),(R Z6876 u68 68),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3654⟩,⟨⟨Z983,(R Z5030 u76 76),Z983,Z983⟩,⟨Z2134,Z6079,Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z7139,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3946⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4252,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1268 90),Z5244,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2327 110),Z6552,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R Z3198 u46 46),(R Z7534 u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z507 u76 76),Z4694,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6757 u68 68) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7821 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4884,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5865,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u102 Z2791 102),(R Z6939 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3756⟩,⟨⟨(R Z1072 u86 86),(R Z5048 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2166,Z6160,Z2166,Z2166⟩,⟨(R u90 Z3001 90),Z7193,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1079 22),(R Z5053 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2171,Z6196,Z2171,Z2171⟩,⟨(R u90 Z3009 90),(R Z7205 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5261,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u110 Z2381 110),Z6563,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3225 u94 94),(R (R Z7549 u88 88) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4701,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,Z5698,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z6769 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,(R Z7830 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z766 15),Z4890,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1969 102),Z5883,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),(R Z6950 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4092 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1095 22),Z5101,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨Z3071,Z7285,Z3071,Z3071⟩⟩,⟨⟨Z360,Z4482,Z360,Z360⟩,⟨(R u92 Z1375 92),Z5308,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6636 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7616 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4744 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1771 36),Z5739,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2621 113),(R (R Z6805 u68 68) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3503⟩,⟨⟨Z864,(R Z4916 u76 76),Z864,Z864⟩,⟨(R u36 Z2035 36),(R Z5968 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2872,(R Z7020 u104 104),Z2872,Z2872⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1183 22),Z5147,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2249,Z6342,Z2249,Z2249⟩,⟨Z3111,(R Z7409 u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z411 1),Z4544,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1454 30),Z5484,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2509 49),Z6702,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7748 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z710 110),Z4776,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u36 Z1827 36),Z5828,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2667 36),(R Z6853 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3613⟩,⟨⟨Z966,(R Z4980 u76 76),Z966,Z966⟩,⟨Z2108,(R Z6023 u68 68),Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7090 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4210,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨Z2274,Z6431,Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z463,Z4658,Z463,Z463⟩,⟨(R u30 Z1510 30),Z5605,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2535 113),(R Z6731 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7777 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4845,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),Z5850,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2733 113),Z6902,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨Z1000,(R Z5037 u76 76),Z1000,Z1000⟩,⟨Z2140,Z6095,Z2140,Z2140⟩,⟨Z2961,(R Z7155 u104 104),Z2961,Z2961⟩,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1083 22),Z5058,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2176,Z6215,Z2176,Z2176⟩,⟨(R u63 Z3024 63),(R Z7210 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4426,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5267,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u110 Z2386 110),(R Z6576 u104 104),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u63 Z3236 63),(R Z7556 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z567,Z4712,Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6783 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7846,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),Z4895,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1980,Z5915,Z1980,Z1980⟩,⟨(R u127 Z2837 127),(R Z6956 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5130,Z1148,Z1148⟩,⟨Z2230,Z6292,Z2230,Z2230⟩,⟨(R Z3093 u28 28),(R Z7318 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z372,Z4500,Z372,Z372⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5432,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6655,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7630,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4750 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),Z5746,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6815 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩,⟨⟨(R Z913 u86 86),(R Z4926 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2039,(R Z5991 u68 68),Z2039,Z2039⟩,⟨Z2880,Z7026,Z2880,Z2880⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5171,Z1187,Z1187⟩,⟨(R u36 Z2253 36),(R Z6371 u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u92 Z3115 92),Z7422,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z5491,Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6708,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7753 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4782,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1831 36),Z5833,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2686,(R (R Z6866 u68 68) u104 104),Z2686,Z2686⟩,Z3619⟩,⟨⟨Z971,(R Z5005 u76 76),Z971,Z971⟩,⟨Z2113,Z6040,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z7128,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1207,Z5211,Z1207,Z1207⟩,⟨(R (R Z2292 u76 76) u100 100),Z6536,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3163 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4672,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5635,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2540 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z751 79),Z4856,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z5855,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6910 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3701⟩,⟨⟨Z1023,(R Z5041 u76 76),Z1023,Z1023⟩,⟨Z2150,Z6132,Z2150,Z2150⟩,⟨Z2977,Z7170,Z2977,Z2977⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 (R u22 Z1087 22) 30),Z5071,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨(R u110 Z2181 110),Z6226,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3045 127),(R Z7250 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4452,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5290,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6591,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u63 Z3244 63),(R Z7564 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z587,Z4724,Z587,Z587⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6791 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3467⟩,⟨⟨(R u79 Z794 79),Z4899,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z5942,Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6994 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4119 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨Z2240,Z6311,Z2240,Z2240⟩,⟨(R Z3097 u28 28),(R Z7378 u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z379,Z4512,Z379,Z379⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5450,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2476 u46 46),Z6668,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3263 127),Z7736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4760,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1819 36),Z5750,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2647,(R Z6840 u68 68),Z2647,Z2647⟩,Z3555⟩,⟨⟨Z935,(R Z4935 u76 76),Z935,Z935⟩,⟨(R u36 Z2049 36),(R Z5999 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2884,Z7034,Z2884,Z2884⟩,Z3860⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4178,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1191,Z5178,Z1191,Z1191⟩,⟨(R u36 Z2257 36),(R Z6383 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3127 63),Z7451,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4634,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),Z5501,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),(R Z6716 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z7761,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4802,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z1835 36),Z5839,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2696 u100 100),(R Z6872 u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3637⟩,⟨⟨Z977,(R Z5010 u76 76),Z977,Z977⟩,⟨Z2130,Z6064,Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z7134,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4244,Z247,Z247⟩,⟨(R u90 Z1262 90),Z5219,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,Z6547,Z2313,Z2313⟩,⟨Z3175,(R Z7529 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z502 90),Z4684,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6749 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z7794,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),Z4878,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5859,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2774 u38 38),(R Z6932 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩,⟨⟨Z1064,(R Z5045 u76 76),Z1064,Z1064⟩,⟨(R u110 Z2163 110),Z6147,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z2992,Z7186,Z2992,Z2992⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4072 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u22 Z1091 22) 30),Z5095,(R u30 (R u22 Z1091 22) 30),(R u30 (R u22 Z1091 22) 30)⟩,⟨Z2191,Z6234,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z7275 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4464,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1363 u28 28),Z5303,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2397 110),Z6600,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3250 127),Z7594,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4734 u76 76),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u102 Z1756 102),Z5735,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2596 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2025 u104 104),(R Z5960 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z7015,Z2855,Z2855⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u88 88),Z5143,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2244 36),Z6330,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u92 Z3106 92),(R Z7402 u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4536,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5461,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u110 Z2492 110),Z6682,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3269 63),(R Z7741 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4769,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u36 Z1823 36),Z5819,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2661 36),(R Z6846 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3572⟩,⟨⟨Z960,(R Z4962 u76 76),Z960,Z960⟩,⟨Z2095,(R Z6011 u68 68),Z2095,Z2095⟩,⟨(R Z2906 u104 104),Z7080,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3864⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4186,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1195 22),Z5185,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2261,(R Z6395 u88 88),Z2261,Z2261⟩,⟨(R u63 Z3138 63),(R Z7472 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4648,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1503 30),Z5506,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2531 113),(R Z6726 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z7768,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),Z4811,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1843 36),Z5845,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2706 49),(R Z6877 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3656⟩,⟨⟨Z986,(R Z5031 u76 76),Z986,Z986⟩,⟨Z2135,Z6082,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z7144,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z284,Z4322,Z284,Z284⟩,⟨Z1273,Z5247,Z1273,Z1273⟩,⟨(R u110 Z2328 110),Z6557,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 Z3209 110),(R Z7536 u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z518 15),Z4696,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5662,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6759 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7822 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4885,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5866,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u102 Z2793 102),Z6941,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3758⟩,⟨⟨(R Z1074 u86 86),(R Z5049 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 Z2167 110),Z6172,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3002,(R Z7195 u104 104),Z3002,Z3002⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1080 22),(R Z5054 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u110 Z2173 110),Z6198,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u90 Z3011 90),(R Z7206 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4360,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5264,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6564,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3233 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4703,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6772 u68 68) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R Z7831 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z4891,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5890,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2821 63),(R (R Z6952 u88 88) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4096 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z5116,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2223,Z6276,Z2223,Z2223⟩,⟨Z3082,Z7290,Z3082,Z3082⟩⟩,⟨⟨Z365,Z4484,Z365,Z365⟩,⟨(R u92 Z1376 92),Z5310,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6643 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7617 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4747 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5740,Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R Z6808 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R Z888 u26 26),(R Z4918 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2036 36),(R (R Z5974 u68 68) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2873,(R Z7021 u104 104),Z2873,Z2873⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1184 22),Z5167,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u36 Z2250 36),(R Z6362 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u92 Z3112 92),Z7413,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u1 Z414 1),Z4546,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1456 30),Z5487,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u49 Z2514 49),Z6703,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R Z7749 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z715 110),Z4777,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u36 Z1828 36),Z5830,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2678,(R Z6854 u68 68),Z2678,Z2678⟩,Z3616⟩,⟨⟨Z967,(R Z4984 u76 76),Z967,Z967⟩,⟨Z2109,(R Z6027 u68 68),Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7092 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4212,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1200,Z5191,Z1200,Z1200⟩,⟨(R Z2289 u100 100),Z6439,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3153 127),(R Z7498 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,Z4660,Z472,Z472⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5606,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2536 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z7779 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4848,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z5851,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6903 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u92 Z1005 92),(R Z5038 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2144,Z6099,Z2144,Z2144⟩,⟨Z2965,(R Z7156 u104 104),Z2965,Z2965⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z5062,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,⟨(R u63 Z3025 63),(R Z7212 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4428,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5287,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6580,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3238 63),(R Z7558 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z569,Z4716,Z569,Z569⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5727,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6784 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,Z7847,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z788 79),Z4896,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1989,Z5918,Z1989,Z1989⟩,⟨(R u127 Z2840 127),(R Z6957 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4112 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1151,Z5134,Z1151,Z1151⟩,⟨Z2236,(R Z6294 u88 88),Z2236,Z2236⟩,⟨(R Z3094 u28 28),Z7354,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z375,Z4502,Z375,Z375⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5436,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6663,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7733,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4751,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),Z5747,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6816 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩,⟨⟨Z917,(R Z4930 u76 76),Z917,Z917⟩,⟨Z2040,(R Z5992 u68 68),Z2040,Z2040⟩,⟨Z2881,Z7028,Z2881,Z2881⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1188,Z5174,Z1188,Z1188⟩,⟨Z2254,(R (R Z6374 u88 88) u104 104),Z2254,Z2254⟩,⟨(R u92 Z3117 92),Z7444,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u65 Z437 65),Z4624,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,Z5492,Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6711,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z7756,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4783,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1832 36),Z5834,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2691,(R (R Z6867 u68 68) u104 104),Z2691,Z2691⟩,Z3620⟩,⟨⟨Z973,(R Z5007 u76 76),Z973,Z973⟩,⟨Z2115,Z6042,Z2115,Z2115⟩,⟨(R u49 Z2926 49),Z7129,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4238,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u100 100),Z6539,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3164 127),(R Z7525 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4676,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5643,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6745 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z7786,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z4857,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),Z5856,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z6912,Z2750,Z2750⟩,Z3703⟩,⟨⟨(R u22 Z1025 22),(R Z5042 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2151,Z6135,Z2151,Z2151⟩,⟨(R Z2987 u26 26),(R Z7174 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1088 22),Z5072,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2182,Z6227,Z2182,Z2182⟩,⟨(R u127 Z3049 127),Z7255,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4454,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6592,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u63 Z3247 63),(R Z7565 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4728,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨Z2593,(R (R Z6796 u68 68) u88 88),Z2593,Z2593⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4900,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,(R Z5955 u68 68),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6998,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,Z5140,Z1168,Z1168⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨Z3099,(R Z7380 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4524,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5456,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2477 u46 46),Z6678,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3265 63),Z7738,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4763,Z669,Z669⟩,⟨(R u36 Z1820 36),Z5751,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2652,(R (R Z6841 u68 68) u104 104),Z2652,Z2652⟩,Z3557⟩,⟨⟨Z940,(R Z4955 u76 76),Z940,Z940⟩,⟨Z2050,(R (R Z6004 u68 68) u104 104),Z2050,Z2050⟩,⟨Z2885,Z7035,Z2885,Z2885⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4180,Z158,Z158⟩,⟨Z1192,Z5179,Z1192,Z1192⟩,⟨Z2258,(R Z6384 u88 88),Z2258,Z2258⟩,⟨(R u63 Z3128 63),Z7458,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4636,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),Z5502,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z7762,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4806,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1836 36),Z5841,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2697 u100 100),(R Z6873 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3639⟩,⟨⟨Z980,(R Z5011 u76 76),Z980,Z980⟩,⟨Z2131,Z6068,Z2131,Z2131⟩,⟨(R u113 Z2946 113),Z7135,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3902⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4248,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1265 90),Z5220,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2318 u46 46),Z6548,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3177,(R Z7530 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z504 90),Z4688,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5659,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z6750 u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7802 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),Z4879,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1956 102),Z5863,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6936,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3735⟩,⟨⟨(R Z1070 u86 86),(R Z5046 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2164,Z6151,Z2164,Z2164⟩,⟨(R u90 Z2995 90),(R Z7188 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4074 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1092 22),Z5098,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2193,(R Z6238 u88 88),Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R Z7276 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4468,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z6611,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z7612 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4736 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1762 u100 100),Z5736,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6801 u68 68) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5962 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R Z7016 u104 104),Z2859,Z2859⟩,Z3829⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4138,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1179 u88 88),Z5144,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2245,Z6331,Z2245,Z2245⟩,⟨Z3108,(R (R Z7404 u88 88) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4538,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R u110 Z2493 110),Z6683,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3270 63),Z7742,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,Z4771,Z702,Z702⟩,⟨(R u36 Z1824 36),Z5820,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2664 36),(R Z6847 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3575⟩,⟨⟨Z961,(R Z4963 u76 76),Z961,Z961⟩,⟨Z2096,(R Z6012 u68 68),Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R Z7085 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3866⟩⟩,⟨⟨⟨Z162,Z4188,Z162,Z162⟩,⟨(R u22 Z1196 22),Z5186,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u36 Z2262 36),(R Z6396 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3139 63),Z7481,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z455,Z4652,Z455,Z455⟩,⟨(R u30 Z1504 30),Z5507,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2532 113),(R Z6728 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7769 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4812,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z5847,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6881 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨Z989,(R Z5032 u76 76),Z989,Z989⟩,⟨Z2136,Z6083,Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z7146,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4326,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1274,Z5255,Z1274,Z1274⟩,⟨Z2347,Z6559,Z2347,Z2347⟩,⟨Z3214,(R Z7537 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),Z4697,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,Z5683,Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z6761 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7824 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),Z4886,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1960 102),Z5867,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2801 u86 86),Z6943,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3759⟩,⟨⟨Z1075,(R Z5050 u76 76),Z1075,Z1075⟩,⟨(R u110 Z2168 110),(R Z6178 u88 88),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u90 Z3004 90),Z7197,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z5055 u76 76),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R u110 Z2174 110),Z6200,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3012,(R (R Z7208 u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),Z4366,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),Z5265,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6567,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3234 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),(R Z6776 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3437,(R Z7832 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z768 15),Z4892,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5895,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6953 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4098 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z5124,Z1129,Z1129⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨Z3085,(R (R Z7313 u88 88) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z366,Z4488,Z366,Z366⟩,⟨Z1393,Z5311,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6644 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z7620,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4748 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z5742,Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨(R u90 Z904 90),(R Z4920 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z2037 36),(R (R Z5975 u68 68) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2875,Z7024,Z2875,Z2875⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1185 22),Z5168,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u36 Z2251 36),(R Z6363 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u92 Z3113 92),Z7417,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u1 Z415 1),Z4548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,Z5488,Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6704,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7751 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4780,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u36 Z1829 36),Z5831,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2680,(R (R Z6856 u68 68) u104 104),Z2680,Z2680⟩,Z3617⟩,⟨⟨Z969,(R Z4995 u76 76),Z969,Z969⟩,⟨Z2110,Z6031,Z2110,Z2110⟩,⟨Z2912,(R Z7093 u88 88),Z2912,Z2912⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z5209,Z1201,Z1201⟩,⟨(R (R Z2290 u76 76) u100 100),Z6440,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),(R Z7500 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z474,Z4664,Z474,Z474⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5607,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2537 113),(R Z6738 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7780 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4852,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z5853,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6907,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u92 Z1011 92),(R Z5039 u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨Z2966,(R Z7157 u104 104),Z2966,Z2966⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z5066,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R u110 Z2179 110),Z6223,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3036 63),(R Z7213 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z323,Z4440,Z323,Z323⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5288,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6583,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u63 Z3241 63),(R Z7559 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z576,Z4718,Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5728,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6786 u68 68) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7852,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z792 79),Z4897,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,Z5931,Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z6963,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4116 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,Z5135,Z1153,Z1153⟩,⟨Z2237,(R Z6296 u88 88),Z2237,Z2237⟩,⟨(R Z3095 u28 28),Z7359,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z377,Z4504,Z377,Z377⟩,⟨(R u92 Z1425 92),Z5439,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2454,Z6664,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R Z7734 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4753,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z5748,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6817 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3547⟩,⟨⟨Z922,(R Z4932 u76 76),Z922,Z922⟩,⟨(R u36 Z2047 36),(R Z5995 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2882,Z7029,Z2882,Z2882⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4174,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1189,Z5175,Z1189,Z1189⟩,⟨Z2255,(R (R Z6375 u88 88) u104 104),Z2255,Z2255⟩,⟨Z3118,(R Z7446 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z440 65),Z4628,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),Z5493,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),Z6712,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7758,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4800,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1833 36),Z5836,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2694 u100 100),(R (R Z6868 u68 68) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3632⟩,⟨⟨Z974,(R Z5008 u76 76),Z974,Z974⟩,⟨Z2121,(R Z6046 u88 88),Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7130 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4240,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),Z5215,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6540,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3165 127),(R Z7526 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4678,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5644,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6746 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,Z7788,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z753 79),Z4858,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5857,Z1911,Z1911⟩,⟨Z2753,Z6914,Z2753,Z2753⟩,Z3716⟩,⟨⟨Z1037,(R Z5043 u76 76),Z1037,Z1037⟩,⟨Z2152,Z6136,Z2152,Z2152⟩,⟨(R Z2989 u26 26),(R Z7181 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4062 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1089 22),Z5091,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2186,Z6228,Z2186,Z2186⟩,⟨(R u127 Z3050 127),Z7256,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4456,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,Z5297,Z1355,Z1355⟩,⟨(R u110 Z2393 110),Z6596,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3248 127),(R Z7566 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u28 28),Z4732,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1737 u38 38),Z5732,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R (R Z6797 u68 68) u88 88),Z2594,Z2594⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4901,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R Z5956 u68 68),Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6999,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,Z5141,Z1171,Z1171⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R u92 Z3101 92),(R Z7382 u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4528,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5457,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2478 u46 46),Z6679,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3266 63),Z7739,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨(R u36 Z1821 36),Z5752,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2655 36),(R Z6843 u68 68),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3559⟩,⟨⟨Z949,(R Z4958 u76 76),Z949,Z949⟩,⟨Z2083,(R Z6007 u68 68),Z2083,Z2083⟩,⟨Z2886,Z7043,Z2886,Z2886⟩,Z3862⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4182,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1193 22),Z5183,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u36 Z2259 36),(R Z6390 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3136 63),(R Z7469 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4638,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,Z5503,Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R Z6721 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z7766,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4809,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1837 36),Z5843,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2698 u100 100),(R Z6875 u68 68),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3641⟩,⟨⟨Z982,(R Z5029 u76 76),Z982,Z982⟩,⟨Z2133,(R Z6076 u104 104),Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R Z7138 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3922⟩⟩,⟨⟨⟨Z275,Z4250,Z275,Z275⟩,⟨(R u90 Z1267 90),Z5221,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2326 110),Z6551,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u30 Z3195 30),(R (R Z7532 u88 88) u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u90 Z505 90),Z4692,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6754 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,Z7817,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),Z5864,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2790,Z6937,Z2790,Z2790⟩,Z3739⟩,⟨⟨(R Z1071 u86 86),(R Z5047 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2165,Z6159,Z2165,Z2165⟩,⟨(R u90 Z2998 90),Z7192,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4078 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),Z5099,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2212,Z6256,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R Z7277 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4470,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1366 u28 28),Z5306,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6619,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7613 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R (R Z6803 u68 68) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5963 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2862,(R Z7017 u104 104),Z2862,Z2862⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4140,Z88,Z88⟩,⟨(R Z1180 u88 88),Z5145,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2247 36),Z6338,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3109,(R Z7406 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4540,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u30 Z1452 30),Z5463,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u110 Z2496 110),Z6684,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R u63 Z3271 63),Z7745,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4772,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u36 Z1825 36),Z5823,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2665,(R (R Z6849 u68 68) u104 104),Z2665,Z2665⟩,Z3577⟩,⟨⟨Z964,(R Z4964 u76 76),Z964,Z964⟩,⟨Z2104,(R Z6019 u68 68),Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7088 u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3868⟩⟩,⟨⟨⟨Z194,Z4204,Z194,Z194⟩,⟨(R u22 Z1197 22),Z5187,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2269,Z6411,Z2269,Z2269⟩,⟨(R u63 Z3140 63),Z7486,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4654,Z459,Z459⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5508,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u113 Z2533 113),(R Z6729 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4835,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,Z5848,Z1885,Z1885⟩,⟨(R u113 Z2727 113),(R Z6882 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨(R Z995 u28 28),(R Z5035 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2138,Z6091,Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R Z7152 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4328,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1287,Z5256,Z1287,Z1287⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6560,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u110 Z3215 110),(R (R Z7546 u88 88) u104 104),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4699,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1631 u28 28),Z5689,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2551 49),(R Z6762 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z7825 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4887,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5870,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2806,Z6944,Z2806,Z2806⟩,Z3760⟩,⟨⟨(R u22 Z1077 22),(R Z5051 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u110 Z2169 110),(R Z6180 u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u90 Z3006 90),Z7199,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23949 ok23949)

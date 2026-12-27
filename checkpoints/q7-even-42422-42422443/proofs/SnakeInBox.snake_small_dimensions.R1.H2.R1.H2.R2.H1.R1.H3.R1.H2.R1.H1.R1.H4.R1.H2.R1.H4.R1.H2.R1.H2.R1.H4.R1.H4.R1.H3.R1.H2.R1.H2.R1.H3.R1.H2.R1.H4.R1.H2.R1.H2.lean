import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s9582 : Store4 := (node (node (node (node (node (lf 57349) (lf 62129722695729) (lf 93465736511530) (lf 57349)) (node (lf 1237135) (lf 3359035) (lf 1237135) (lf 1237135)) (node (lf 450585) (lf 95660598984728) (lf 450585) (lf 450585)) (node (lf 62127843434513) (lf 8855301946572114755638) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 13624500363) (lf 17181909238) (lf 118753161936944) (lf 13624500363)) (node (lf 102816082649227) (lf 3228009) (lf 102816082649227) (lf 102816082649227)) (node (lf 68723839311931) (lf 1080977167783411736) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852302357) (lf 9298240000213807661152) (lf 7852302357) (lf 7852302357))) (node (node (lf 14161191059) (lf 2105535) (lf 846774593728774194) (lf 14161191059)) (node (lf 130854635823274) (lf 123151744958480) (lf 130854635823274) (lf 130854635823274)) (node (lf 1581247) (lf 864786790262095916) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 81371645394964) (lf 8389402717) (lf 8389402717))) (node (node (lf 51129237020685) (lf 17249018049) (lf 118754235842640) (lf 51129237020685)) (node (lf 12483739827) (lf 864791188308672528) (lf 12483739827) (lf 12483739827)) (node (lf 1769670) (lf 1117005965339246636) (lf 1769670) (lf 1769670)) (node (lf 1153045214564941984) (lf 909808496374530068) (lf 1153045214564941984) (lf 1153045214564941984)))) (node (node (node (lf 1196170) (lf 17181843694) (lf 97861098684464) (lf 1196170)) (node (lf 6509830169) (lf 3227973) (lf 6509830169) (lf 6509830169)) (node (lf 8120623129) (lf 123151745122328) (lf 8120623129) (lf 8120623129)) (node (lf 7852499027) (lf 8265069192104676802624) (lf 7852499027) (lf 7852499027))) (node (node (lf 3154255887) (lf 8389615675) (lf 7785185328) (lf 3154255887)) (node (lf 33538393350187) (lf 3506545) (lf 33538393350187) (lf 33538393350187)) (node (lf 68723839311917) (lf 1080987063388209176) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973401625) (lf 666609713886167052) (lf 5973401625) (lf 5973401625))) (node (node (lf 10470203538) (lf 2023647) (lf 97864320385074) (lf 10470203538)) (node (lf 26941189365777) (lf 95660598984720) (lf 26941189365777) (lf 26941189365777)) (node (lf 4362575921) (lf 1135002771930857516) (lf 4362575921) (lf 4362575921)) (node (lf 16980353181) (lf 846758097833033748) (lf 16980353181) (lf 16980353181))) (node (node (lf 88521223348365) (lf 3219847) (lf 990910672257384536) (lf 88521223348365)) (node (lf 417813) (lf 927847081589604368) (lf 417813) (lf 417813)) (node (lf 119860593516682) (lf 1135026961187029036) (lf 119860593516682) (lf 119860593516682)) (node (lf 6912794663) (lf 972858890352525332) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 2885787659) (lf 8389599349) (lf 103358656905264) (lf 2885787659)) (node (lf 15101075617) (lf 3457359) (lf 15101075617) (lf 15101075617)) (node (lf 8120705049) (lf 864791188308672536) (lf 8120705049) (lf 8120705049)) (node (lf 6241853509) (lf 9150666030031676768320) (lf 6241853509) (lf 6241853509))) (node (node (lf 13892968591) (lf 68727329366077) (lf 990907372917112880) (lf 13892968591)) (node (lf 59926403964941) (lf 3375485) (lf 59926403964941) (lf 59926403964941)) (node (lf 68723570745373) (lf 819740897712635932) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711885015) (lf 846753699786522636) (lf 16711885015) (lf 16711885015))) (node (node (lf 12282159251) (lf 8658067553) (lf 103361878491196) (lf 12282159251)) (node (lf 62125695688721) (lf 123151745122320) (lf 62125695688721) (lf 62125695688721)) (node (lf 140750441922720) (lf 1116992771199516716) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827035) (lf 972858889278455828) (lf 1827035) (lf 1827035))) (node (node (lf 121508719730829) (lf 3408153) (lf 7785513064) (lf 121508719730829)) (node (lf 958525) (lf 1135012667535654928) (lf 958525) (lf 958525)) (node (lf 1695823) (lf 1117024657037197356) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 81371645968404) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 11476770955) (lf 2039929) (lf 103361072824368) (lf 11476770955)) (node (lf 10847144907794593103878) (lf 3490145) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9224227824150620029082) (lf 927847081589604376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852466197) (lf 9150666037728258162766) (lf 7852466197) (lf 7852466197))) (node (node (lf 10035389090458612408334) (lf 2105595) (lf 118755041148976) (lf 10035389090458612408334)) (node (lf 1433647) (lf 95660598820880) (lf 1433647) (lf 1433647)) (node (lf 105565801365660) (lf 1080949679992438812) (lf 105565801365660) (lf 105565801365660)) (node (lf 9224371956933029675162) (lf 76973062094860) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 12550627467) (lf 17249050865) (lf 118754235842628) (lf 12550627467)) (node (lf 62126769446929) (lf 819750793317302288) (lf 62126769446929) (lf 62126769446929)) (node (lf 12027736546106338197510) (lf 1116998268757737516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 106389051217826615441096736) (lf 81371645476884) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1319055) (lf 3309863) (lf 1319055) (lf 1319055)) (node (lf 135252682399922) (lf 1135030259721961488) (lf 135252682399922) (lf 135252682399922)) (node (lf 1071978770998050958) (lf 8855301942174068244526) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 97864319909926) (lf 7584210991) (lf 7584210991))))) (node (node (node (node (lf 286725) (lf 62129722499121) (lf 93466273382442) (lf 286725)) (node (lf 8191210140627507527822) (lf 3350935) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 991287) (lf 100059182366744) (lf 991287) (lf 991287)) (node (lf 62128917192721) (lf 9150449851752004452406) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 9887652997285959254020) (lf 16712122584) (lf 120952453627952) (lf 9887652997285959254020)) (node (lf 102266259726474) (lf 3342697) (lf 102266259726474) (lf 102266259726474)) (node (lf 68723570860061) (lf 1117005965339246616) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 105015306240048) (lf 1777753) (lf 1777753))) (node (node (lf 1946361877) (lf 2056439) (lf 97864320057394) (lf 1946361877)) (node (lf 1071961176664260750) (lf 131948911722512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1564859) (lf 1008901980485435436) (lf 1564859) (lf 1564859)) (node (lf 6510321693) (lf 765693303735009300) (lf 6510321693) (lf 6510321693))) (node (node (lf 85837127663780156267462668) (lf 17248952513) (lf 118755041149008) (lf 85837127663780156267462668)) (node (lf 12215279762) (lf 1008906378532012048) (lf 12215279762) (lf 12215279762)) (node (lf 14698537163) (lf 1008923970718318636) (lf 14698537163) (lf 14698537163)) (node (lf 1153045214564909216) (lf 81370840432660) (lf 1153045214564909216) (lf 1153045214564909216)))) (node (node (node (lf 4630618117) (lf 1974510) (lf 97861903990832) (lf 4630618117)) (node (lf 6509830161) (lf 3342661) (lf 6509830161) (lf 6509830161)) (node (lf 532505) (lf 131948911886360) (lf 532505) (lf 532505)) (node (lf 7852417093) (lf 8855365002464456196160) (lf 7852417093) (lf 7852417093))) (node (node (lf 5301739535) (lf 16980599003) (lf 108858631045168) (lf 5301739535)) (node (lf 59926672416811) (lf 3252619) (lf 59926672416811) (lf 59926672416811)) (node (lf 4094009373) (lf 1117015860944044056) (lf 4094009373) (lf 4094009373)) (node (lf 8120967257) (lf 765688905688498188) (lf 8120967257) (lf 8120967257))) (node (node (lf 1220754) (lf 1958111) (lf 103361072988220) (lf 1220754)) (node (lf 62125695688749) (lf 100059182366736) (lf 62125695688749) (lf 62125695688749)) (node (lf 106115624304800) (lf 864791188308672556) (lf 106115624304800) (lf 106115624304800)) (node (lf 794719) (lf 81368424251412) (lf 794719) (lf 794719))) (node (node (lf 103914386137229) (lf 3293453) (lf 990910672525819992) (lf 103914386137229)) (node (lf 958515) (lf 1008911876090232848) (lf 958515) (lf 958515)) (node (lf 1802442) (lf 1080987063388209196) (lf 1802442) (lf 1802442)) (node (lf 197919610052710) (lf 972858890620960788) (lf 197919610052710) (lf 197919610052710)))) (node (node (node (lf 5033271307) (lf 16712130775) (lf 103359462211632) (lf 5033271307)) (node (lf 319523) (lf 3318163) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 927841584031383576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852499033) (lf 9298239982621621616704) (lf 7852499033) (lf 7852499033))) (node (node (lf 44533509398541) (lf 114852675792889672658288700) (lf 115456506216496) (lf 44533509398541)) (node (lf 33538393350157) (lf 3416479) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115557187741) (lf 864776894657429532) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711950553) (lf 76970377740300) (lf 16711950553) (lf 16711950553))) (node (node (lf 14429905047) (lf 8658034785) (lf 103361878523964) (lf 14429905047)) (node (lf 35737416605713) (lf 131948911886352) (lf 35737416605713) (lf 35737416605713)) (node (lf 565315) (lf 1080966172666970156) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 990873288056373268) (lf 1827031) (lf 1827031))) (node (node (lf 270363) (lf 3424537) (lf 270363) (lf 270363)) (node (lf 958485) (lf 1117005965339246608) (lf 958485) (lf 958485)) (node (lf 100949364644900102929465358) (lf 1135039055815114796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329750572) (lf 108856349163558) (lf 1639371844329750572) (lf 1639371844329750572)))) (node (node (node (lf 13624254603) (lf 8121131113) (lf 103361341259824) (lf 13624254603)) (node (lf 10847144912192639614982) (lf 3514795) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9224227824150619963546) (lf 1080969471201902616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852499013) (lf 9298239990318203011150) (lf 7852499013) (lf 7852499013))) (node (node (lf 10134659219) (lf 2105591) (lf 120954064437296) (lf 10134659219)) (node (lf 26941189349415) (lf 100059182202896) (lf 26941189349415) (lf 26941189349415)) (node (lf 138551150198940) (lf 1116978477548273692) (lf 138551150198940) (lf 138551150198940)) (node (lf 9224371956933029609626) (lf 76973598965772) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 14698111115) (lf 17249050817) (lf 118754504278084) (lf 14698111115)) (node (lf 11216124835161333678124) (lf 864786790262095888) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430101703) (lf 1135012667535654956) (lf 14430101703) (lf 14430101703)) (node (lf 106390194929471084095537184) (lf 801722104512135188) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 1564833) (lf 3162411) (lf 1564833) (lf 1564833)) (node (lf 1107989974220161174) (lf 1117024657037197328) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1071978770998018190) (lf 9150449847353957941294) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 7785512998) (lf 16175194319) (lf 16175194319))))) (node (node (node (node (lf 90119) (lf 62129454063665) (lf 801734199945347114) (lf 90119)) (node (lf 1318945) (lf 3178821) (lf 1318945) (lf 1318945)) (node (lf 4362526745) (lf 105557411594264) (lf 4362526745) (lf 4362526745)) (node (lf 119861130453138) (lf 9150512902146787754038) (lf 119861130453138) (lf 119861130453138))) (node (node (lf 10537246859) (lf 140754200477912) (lf 6979878960) (lf 10537246859)) (node (lf 11678343306) (lf 3244397) (lf 11678343306) (lf 11678343306)) (node (lf 4362575917) (lf 1008923970718318616) (lf 4362575917) (lf 4362575917)) (node (lf 6510288983) (lf 105015977410608) (lf 6510288983) (lf 6510288983))) (node (node (lf 204821) (lf 2056431) (lf 909824989048946738) (lf 204821)) (node (lf 130854635823246) (lf 136347495104528) (lf 130854635823246) (lf 130854635823246)) (node (lf 1564855) (lf 1080959575597105196) (lf 1564855) (lf 1564855)) (node (lf 16980353243) (lf 765693308298412052) (lf 16980353243) (lf 16980353243))) (node (node (lf 85837127663781805736230924) (lf 17248821441) (lf 7785480272) (lf 85837127663781805736230924)) (node (lf 12483715218) (lf 1080963973643681808) (lf 12483715218) (lf 12483715218)) (node (lf 13893197963) (lf 1080981565829988396) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 81371108868116) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 4630683653) (lf 17181843694) (lf 97863783039024) (lf 4630683653)) (node (lf 12953329821) (lf 3162439) (lf 12953329821) (lf 12953329821)) (node (lf 991297) (lf 136347495268376) (lf 991297) (lf 991297)) (node (lf 5570600981) (lf 9150512907644345892928) (lf 5570600981) (lf 5570600981))) (node (node (lf 11745222795) (lf 16980598971) (lf 108859436351536) (lf 11745222795)) (node (lf 33538124898317) (lf 3449251) (lf 33538124898317) (lf 33538124898317)) (node (lf 8389107757) (lf 1117024657037197336) (lf 8389107757) (lf 8389107757)) (node (lf 6510288921) (lf 6936741460621285212172) (lf 6510288921) (lf 6510288921))) (node (node (lf 1278101) (lf 1958079) (lf 103361341423676) (lf 1278101)) (node (lf 35737416622097) (lf 105557411594256) (lf 35737416622097) (lf 35737416622097)) (node (lf 140750441922748) (lf 1008906378532012076) (lf 140750441922748) (lf 140750441922748)) (node (lf 778319) (lf 81369229557780) (lf 778319) (lf 778319))) (node (node (lf 121506572181645) (lf 3326221) (lf 118754504409176) (lf 121506572181645)) (node (lf 7852236851) (lf 1080969471201902608) (lf 7852236851) (lf 7852236851)) (node (lf 1654924) (lf 1117015860944044076) (lf 1654924) (lf 1654924)) (node (lf 197920146923622) (lf 81371109064724) (lf 197920146923622) (lf 197920146923622)))) (node (node (node (lf 9597722763) (lf 16712130743) (lf 972880879511109680) (lf 9597722763)) (node (lf 352291) (lf 3440993) (lf 352291) (lf 352291)) (node (lf 103916399648939) (lf 1080963973643681816) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852466245) (lf 9150593980134220103758) (lf 7852466245) (lf 7852466245))) (node (node (lf 10035389081661512728588) (lf 140754468946140) (lf 990910671452045360) (lf 10035389081661512728588)) (node (lf 59927477755949) (lf 3383707) (lf 59927477755949) (lf 59927477755949)) (node (lf 139101174472891) (lf 927827290380140572) (lf 139101174472891) (lf 139101174472891)) (node (lf 136354476007638) (lf 972854491231944716) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 10330573015638421454868) (lf 8657969249) (lf 6979977284) (lf 10330573015638421454868)) (node (lf 62126769446957) (lf 136347495268368) (lf 62126769446957) (lf 62126769446957)) (node (lf 581699) (lf 1008911876090232876) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 81370840170516) (lf 1827023) (lf 1827023))) (node (node (lf 188431) (lf 3391773) (lf 188431) (lf 188431)) (node (lf 1499191) (lf 1135020364117164048) (lf 1499191) (lf 1499191)) (node (lf 1071978770998051014) (lf 1135043453861691436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441399517228) (lf 6979715110) (lf 1639378441399517228) (lf 1639378441399517228)))) (node (node (node (lf 11476787339) (lf 8121131097) (lf 103361878130736) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 3178857) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224227823600260169882) (lf 1116998268757737496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241689621) (lf 9150593984532266614870) (lf 6241689621) (lf 6241689621))) (node (node (lf 10403094675) (lf 2105583) (lf 7785480240) (lf 10403094675)) (node (lf 131403384971407) (lf 105557411430416) (lf 131403384971407) (lf 131403384971407)) (node (lf 138551351550108) (lf 9298239962830412316700) (lf 138551351550108) (lf 138551351550108)) (node (lf 6510321755) (lf 846753703007846412) (lf 6510321755) (lf 6510321755))) (node (node (lf 14698373275) (lf 17249018097) (lf 7248609348) (lf 14698373275)) (node (lf 1466419) (lf 1080959575597105168) (lf 1466419) (lf 1466419)) (node (lf 14362984647) (lf 1008919572671741996) (lf 14362984647) (lf 14362984647)) (node (lf 106390194929471084095471648) (lf 801722104780570644) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1269903) (lf 3309867) (lf 1269903) (lf 1269903)) (node (lf 135252682399894) (lf 1135039055815114768) (lf 135252682399894) (lf 135252682399894)) (node (lf 62128917192783) (lf 9150666020136072118318) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 846770192460939306) (lf 16040714415) (lf 16040714415))))) (node (node (node (node (lf 1204363) (lf 111225898279995991730552880) (lf 846774590507466800) (lf 1204363)) (node (lf 2214830105) (lf 3195205) (lf 2214830105) (lf 2214830105)) (node (lf 8120705079) (lf 117653515894808) (lf 8120705079) (lf 8120705079)) (node (lf 6241804357) (lf 9150666024534118629430) (lf 6241804357) (lf 6241804357))) (node (node (lf 10470137994) (lf 17181909208) (lf 7248314416) (lf 10470137994)) (node (lf 12483649674) (lf 3482023) (lf 12483649674) (lf 12483649674)) (node (lf 8389140541) (lf 1117010363385823256) (lf 8389140541) (lf 8389140541)) (node (lf 8120901719) (lf 12818743344) (lf 8120901719) (lf 8120901719))) (node (node (lf 237589) (lf 2023663) (lf 97864320352306) (lf 237589)) (node (lf 35737416622125) (lf 85764859985936) (lf 35737416622125) (lf 35737416622125)) (node (lf 1564847) (lf 1116988373152940076) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 801722100888240148) (lf 15101304989) (lf 15101304989))) (node (node (lf 103914386186381) (lf 3187075) (lf 7785513040) (lf 103914386186381)) (node (lf 499763) (lf 1116992771199516688) (lf 499763) (lf 499763)) (node (lf 14698504331) (lf 1008926169741606956) (lf 14698504331) (lf 14698504331)) (node (lf 7047274535) (lf 81371645739028) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 4765048839) (lf 2097393) (lf 97864319909936) (lf 4765048839)) (node (lf 15100813469) (lf 3293511) (lf 15100813469) (lf 15100813469)) (node (lf 991257) (lf 1080959575597105176) (lf 991257) (lf 991257)) (node (lf 7852417045) (lf 8855446067257749012544) (lf 7852417045) (lf 7852417045))) (node (node (lf 13892706443) (lf 16846119099) (lf 7785283632) (lf 13892706443)) (node (lf 59927477723179) (lf 3187075) (lf 59927477723179) (lf 59927477723179)) (node (lf 8389107741) (lf 783712100156801052) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 765688909715030028) (lf 8120901657) (lf 8120901657))) (node (node (lf 5838675991) (lf 8658067569) (lf 103361341620284) (lf 5838675991)) (node (lf 62126769446959) (lf 113254932512784) (lf 62126769446959) (lf 62126769446959)) (node (lf 1153027620231151776) (lf 1080963973643681836) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 945837291111579668) (lf 1843423) (lf 1843423))) (node (node (lf 121508719730837) (lf 3457297) (lf 118755041312856) (lf 121508719730837)) (node (lf 499733) (lf 1116998268757737488) (lf 499733) (lf 499733)) (node (lf 1802380) (lf 1135030259721961516) (lf 1802380) (lf 1802380)) (node (lf 7315742795) (lf 81371645935636) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 10403029131) (lf 16577650871) (lf 990895278289027120) (lf 10403029131)) (node (lf 10847144912193109418018) (lf 3473761) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 103916399583387) (lf 1116992771199516696) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973254165) (lf 9298167932724164952142) (lf 5973254165) (lf 5973254165))) (node (node (lf 82209907429036952849072140) (lf 140754468946108) (lf 118754235842608) (lf 82209907429036952849072140)) (node (lf 59927477723149) (lf 2952986640) (lf 59927477723149) (lf 59927477723149)) (node (lf 139101174472861) (lf 1008892084880769052) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510733439179) (lf 990868890009862156) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 3959660571) (lf 17249050873) (lf 7248412740) (lf 3959660571)) (node (lf 62125695672337) (lf 138546786959376) (lf 62125695672337) (lf 62125695672337)) (node (lf 178125514752004) (lf 1080969471201902636) (lf 178125514752004) (lf 178125514752004)) (node (lf 1843297) (lf 81371108605972) (lf 1843297) (lf 1843297))) (node (node (lf 1319063) (lf 3162407) (lf 1319063) (lf 1319063)) (node (lf 104465887019158) (lf 1117015860944044048) (lf 104465887019158) (lf 104465887019158)) (node (lf 999912930287337614) (lf 8855256906177794457646) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 7785021478) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 11476885643) (lf 8121032793) (lf 115454224400432) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 3211625) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1548349) (lf 1008919572671741976) (lf 1548349) (lf 1548349)) (node (lf 7852498965) (lf 9150666047623862812768) (lf 7852498965) (lf 7852498965))) (node (node (lf 12013707411) (lf 2105567) (lf 7785513008) (lf 12013707411)) (node (lf 104465350082702) (lf 113254932348944) (lf 104465350082702) (lf 104465350082702)) (node (lf 516155) (lf 819750793317302316) (lf 516155) (lf 516155)) (node (lf 8389369947) (lf 76973599457292) (lf 8389369947) (lf 8389369947))) (node (node (lf 1286173) (lf 17249018081) (lf 7785513028) (lf 1286173)) (node (lf 102816619585683) (lf 1116988373152940048) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777863) (lf 1080977167783411756) (lf 1777863) (lf 1777863)) (node (lf 106390194929471083827036192) (lf 846758101054357524) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 1564827) (lf 3326257) (lf 1564827) (lf 1564827)) (node (lf 532535) (lf 85764859985944) (lf 532535) (lf 532535)) (node (lf 53331750412305) (lf 7600923349557583544374) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 93463052156970) (lf 62129722695761) (lf 62129722695761))))))
set_option maxRecDepth 524288 in
private def p9582 : Prog := (q (q (ReplayFast.packedGroup 6 0x1ce0888105070d019603380b505a603341ab405380a603f2031c10105c100d618e803480a3018c0398064803f049400f823d051a01dc123822101fa00b608180d7018d007e09280a1048e08f41108067003e04cc123807b01fa00b402880f883ab035406b82ee83a301c409e41a786fa032417d4103834e043c08182ba834f0b9c08082c4826704cc0d380d304f9069e1c88103070104ce06a80d705c2040c17740c7818e043c0818314818f0e1c080832c80cf031c06a80d701960b6a00bc01700cd037e0ea8133041501f61c5817f071d007e03e801f017d020e16180c9061d00b6016808101bd00b6126824b048e020c01680fa818f0a9417680c705b905ce100845682cb0594102820307d905961f2820107c5014602880e4822f05cc1a880ff06b10436087810d0609019e0338026803f045c00f81f4824b08f41238165047a091c1108125051a01dc0d3810f020603f418141a7861a040407e8350824b091c11e8221024a043c06c4173820604341a540d9860a036415b4135826a03920b2c221029f0dc4087830a8293079c0b94143843611ba092c3590243036416a40498092033e0038026816b02d406880cf059902d61a080d9059102860508121029202d411e814d048a091c11b822108a2053c0a18124829f02d40a741498142048411e814d048a091c11b82210292046c1ab4149847a05340a7816502920d6a0b2c14f040608c4232414f8406112a096c17f06bd0486050844f01e211c2050c0a10242091c11e822104020534096814381a6043417d412d8722043c18d4125872608441c840cd819a0d12090c201047a05341ab82470442046e08683708143048411e8245046e0534050812501aa035c09682f08143091c11e8221029a0914229821b01d603cc22083df007e081c0048059023602840a18391018e0df20a1c0d501960dea090c247047a08840a681430242081407884668287114c10d812b86b2042c1864125825a04ac092833d029e0e4a098c00b025f050c0ab4121848a08f411b8120824f079c0f5412186e60484093812f06ae074419c412186e60d4c0988121029e0d5a098c33902620dca09fc17f027d048e0d381e0806f022c01b40578246015a017c165005e05da04cc1e701310786193832b064e06a41ce403781a200a40c1803703c1075600c80a683a708f41228234836b0064052415d847e092411081d303aa06d40ae816083bb038c08e403982fe00ac04581dd0071008e005802304d609fa103c03f01c9055600781e902a901be037804c82d300840b441cd807e012a0a2c1cd040d050e13181ea813f07c4058809e81c3050c0a280e0854b0324069837884fb03fc17241db84fa076c15242ab820a0b2a154c2bb020e0af2153c39102120e02051c143028e028a152c0110045028e00c80a283db07940f640418082012a0dcc25d041104fe045802b027e077a089c05d045e06e202bc0570452044a098c13102460d4a14cc21f043a11c214ac295073e0bec0bf8398852b0a540c1818107290a5617b817d05e50a4e0fe803102f509be1b8836d03060b520b9c26f02ad00de18e803682cf07f40b340f780a203da06fc0bf01420ad2016c0df005904fe0b9813f052d06ee01680c482cf00c4062405b82ce016c0dd4291851a08ec11e8282851703441a34283818a020407e427f8516055a137c1ed04c709a41434227847a0312107c263041907d605380be83bb0c740ef41cf856a03f20e3c0df01ed023e04781c6839b089c15441cb84de0782048c1410121071e0e381ce82b300a401c4153805600e2059c18b079502a60a981f4813b02cc054407b80f6083a04ac0950139026e0e581dc8127024c04d40978126025a04cc093013105560aa815882e707340b9426d850609fa135c28304d9076e149826a827f0a9c1484113827e044a0ecc1cb03b505460e581d8812302440a841e181160a62060c147018105de0ea817682eb07540ba417b83aa05ea07cc14501f103f60a280fc823b050c08e40f7828a03da07dc14501f507460a182b0829b05040a6414b8282052a0dcc1d1037106ee0e881ba839f073c0f04137811a04da139c295055a09ca0a7c08d029d00b6016800883bf072c0ef41a7835e06ac0d38324853f08ec1218234831b10a41ec818d086504660a18118836b074c0e781b48237050c08d429b8042029a062c147018909960a0808d029502be05780a9075a02ac1de40a988e602a41d740af87560ec405783b8813f0254008809e82a309940a84233849e08ca137c297054e09bc01c425b84ca02440a74137826e096c0a74299839609540c181dc82af054c0ab41e384ca073c04881e284eb0acc13a428f828209840a8428d82820542113c29b0531088e113823b044507be0f781f283eb055c0fa8289851209e615582a4841f01e403b80c5048e03f2105c019004d00f6105823d041d00ee01e803b0105030e0a380c282f307540bc426784f20a4c147400384ce0a32000c0030002079c04c427b855e09ea134c269053d02fe0a380be84ef0abc13b431d852e0c5e153826e856b0144004414f8282053a158c133011a053a140c281056a0ac2188c317063a043c0818310863b0c5c1c1810106390c5e08680ff02160c5a193c1ad03560694193441988ea080c0ff841888eb106c102844e88e702dc05a80af0755) (q (ReplayFast.packedGroup 6 0xc44025803f00b101b60e481d300da072414f828280db0724036807b84ae01ea036c137062101ae0d482ca8043007c0618064800303a40004005852600840024069814602f202ec12d020e0c8a024c29b0042017406a4031838200c201dc17302a900c604481ad03a900961ec801f003a0f0401283c5018202ec018803d068900c61f7820507cd00961f783c103ce0f6400e803d07e20804093830b053a0a8c150827704da09e40f783e1004202e404b81050191006603e80e5025203e2004c025041606d4034806d003201fc02080a7001200ec018816a8013009400c8008804b012403582650092009401e8041009201b4004803f01ee0c4406680c100ca044205ec40701d61072051c0e701e2000203fc0e10146051c0a0807f00ca0e9c1d180ed074901fe070807e81470934120820c80ff028c03f814100d602ba04ec151013a0dba002c175017a05da000c4430892111c20783f9003a08040f381df03d60a74150827b04ee09e4000800503de02e42228021080904460c48187031501ee0a282348027004c011403985fe067c01c820f02260b1c0888337035a022419c81a5052e0c5c080833100f60cbc0db81588227044c088c091066604440c881f5067500e617f810f05fe00e419d8125033d00e619b81d7007205a419c4039835a00e4163419f82160cca01cc255003e069414b8317033e0cbc0fe80390669067e0c1808902b105a619b81ad003e07ec19a81690676091c0fc4169858e094c01c4113866e0b1c0c1833905fe05a40fd820f066606e4088833a813302640cf40db81b61162053c113014d06c616a801d05160dc20d3c065033901f60d8807d0306069a0c3c19b030e10ca0d4c109056d041e0838318831710c40c5843a825b06a4088824881f304b407c82d103020d720dec01d06920b5c0688372836f007419780d10671040e00f80c100c902f605e81028137026c10e821f08c903be0db83d901de10720dbc0f101e60f220d8c2ed03620baa0c4c41f0852062421141b182fa060c17441a783020e2206bc0d7063e0604194419381ca084414a417384ce05ca095c12b03e5064617f8105066105fe0bf82b6831b0c241aa8105069905fe15582cc82d30cdc163817f066902c600e83d7078602c41d4412b8512055a08ec2cd05aa044415b4115800e04ea086c01d084e104405b83b281cb039408682f903020e5a086c17d03060bd2056c0d7030602b207dc1ff07ad039617e83a102fe0e6a06dc20108b5035e16181a7057d034e0b6816902dd032e0c880cb0842066c21a40cb832a064c21140c9803a036a063c11501ca029a04fc0b1013d016615a80fa800f001c02c81dc818b043409540b5861a010c19d40af823a04f204ec1bf06cd020e04e801d049602ba03cc3ff076602c42134067838a007601e80b5003a019c1478077010604040ec8078816b00f400e8083021e031a03cc0b500f1020e04180d701960ae203cc2e501920dda016c2610319007601e801d003e030200ec01d00f6031403c828f0059018e14c80d2803b007c00e806282d306dc0b4416b82d205aa06ac29302d1031600f80c48103052c0a68079044d007606281bb010200740e380a68143079c102812e812b007c1044063812a028406a80d700c502860d880d5014106c615e80d7063505161218239044100fe01f800880e701cc0f1814483530e340828384834f05f4160418d842a08820aec2130362089201dc15d007505460e081bd06d1023e12f808e814b063418481a906c5008601080a48273060c04581ca818f031c0d34087835a021a01ac08b0069021e0438150817f02fc11e80790519047608e813883f3097411041f5842a097c0d9822483b3085407e41d584a207620ccc261029905ce0f4823e828708841218236811b0234147412d85a604b41b5404b800e012a090c121040a05ca090c45504061172069c14308d9025604a810101fe0c6a055c19901a607540904099883207d204ac31502160e02002c0ab017607c404c80050129077e0f3812e83b7096410640ad82fe0c8204ec11f015e0274056409f83b6027a0e2c43f077602c4201417988d20804235414580e60cb208cc0d103f209540d281830289016e0e2805a80bb017411781188037005400d817882f701e40bd411d845a04720d2c2550116060c0ef4191887210ec0c8842881a70bec069837083330d640ea8390831f063c1318198833b0674211843b03420f4a0cfc4190825014e10b8052832f086c10e821f0879063e0cc8195032e0f620c6c1a5035a0c1a059c18f016606320cec19d07b2066c1e5419d833e06742144263887206841e84199885210840cc83ca831f06340c781a1083d041e083831284970ff4058841a815b02b42398400849304241bf40b381660f3a10dc437043610e211fc00f012508c6102820308e1026e231821b08c100d601a809a83c308c4154811103c108c617782c5020a0b9a103c28d00ee03f20fac44d0402112a0f1c315020e0c6a039c073054d039600380e483c30424170413382660c340d6836c82a3070c021815104e601520d7c3eb04020fa203dc07b052106ae022804705fd04ce0d781ab061104960d981e28207007405240518086014200fc03d003d03e60c1817d059d033611e82470441031e06580d705bd02d606580d705b1028616180d30635) (ReplayFast.packedGroup 5 0x7401680b700a706541dd405180860b240c18342807b00f4035404f807a0172026c03d009d010e01e8042803300f400c4047807a01fa022c03d01f1009601e80aa804700f4137401183fe00b2000c0ef005a000406e8045023e0094003840303e210a400683bb00ce011c00880a90256008c114806100ae0a04119400180020092023c429001a0eec023809e808b00940638000805b00b402281cd08190116075843e805b109c1eb81a1087d009e02580b10342019a010c2eb05c60414160401b82be0a4a00bc16507aa03ec04b4015832a1072003c0170012001c02c8027019e082c02d8015003602bc0718053030a02ca00dc015000e002401e804f014202b200ac00700b2009c00a820b001200f4010804f014203cc07583db00a20f72003c03d000e006c016804f01be021c0de8211014d00b6003801b003e007401e810300ca045c06380f70375006e01e81450446006c032813d02ce057c0478044800f00240038145003607440ce401b811a00b406f8115004d001e04b8009009a00f409e8027041604ec02780910326006c123823d048a081c003404d80e20672025c01d00f10116019809700fa042c044403f807e000c1428156807f055c1438269007e0fd40f683f2807f05540a4842a8067025400e8033008a0594004804b007e01340b6816f011a01bc0248102808b00740d5808d008a028a04ac25d012902ee0d783d08173115c04b8455007a0142014c02901a204e2056c0f301d60f1a035c043014e01ac068830102120cfa050c059019e04d2043c0bf0181016e115805a810b095c0a140738302054a036c1f704aa04fa02ec1e100e6060402e4055847603f2027c06d009e024404280510872065c1118055052a0244111816102b6048a042c43d003a00cc101846480db013c0af805500da010c10181ff087901b6027801d087a10a421681ff03ca01b409883ba80db0024012800d025d0156232809700a3080400e8032809f117c233804f087e11c400483bf001608c40ef83fa809f00941fd845f08e2119c00680a1087d010e185810f06e202e41858101005a0d3a019c03306d602441ab811b00660dac0fa834f00660dac04880ff06ad00ce0eb80ad029e02e41308199051e0234036811f05a60214185803902ba0d940278043010e0154019827104ea014205cc35702160c2a056c1c3038200e402c837280eb060c0438075027101ee21e807b07a9029e00e81b0814b08540e740a3803a03641854097885e03ac20580f3039a0f32044c0ad01ad01fe18582b706020464184407b83421092036c15d014901660e4805900da04dc0e981db034d016609b829f00f6))) (q (ReplayFast.packedGroup 4 0x5c401f4003801e0004021800502da002400b800d02be001c0168097002a07fc0ab809107ea10ac0018284800f05b400c80070017000400d4005800200440058005012e006400dc14b0102053403b80550079001600580110002057c002801f003202440a5817b0089006600080c4800b001400580110002010c0af83f50856005412d8117023a03d40c0803a802b0004002815f08560fd40d18045004605c400d803b0212011a005c0010086004404c800f02be086401981b3010a066404b801902e200bc00d8163007e0294028809d0016063401b817e8023057c0088001008600cc016809703fe010403d40118002010c00380c502de013403780f3002d003e05c8001001e010a002c001000a010a007c121000a1092001c00304ee003c0f48155012605c40be818101ea013c0d98020800b08140084001800a00240004005800a001c00e80ee800300740168005009605b400280010336009c00a806f010607340af8048804f00741db8041016e105a00ac015003a0ed405b806f0829001600e818f01660014013404b803a01040864001803a0eec05b841d0002010603780410221000600e8000800b057c00280d2802b068c00e8197003a005402984290096031c075840880a70074029801d0016065421e814907ed005600e810d002a) (q (ReplayFast.packedGroup 2 0x1600280030446000402182d506da0c340998039016a070c03a80bb004a05e4037800a800b000c111805f00020164021802305aa0dd41b6830d0266093c01881c101160a5c0148317068e059c1b0802b00e601b401a801301b5000e0af80010086003c002816d0012005c0068003043200cc0d98097008a) (ReplayFast.packedGroup 1 0x1800500c600040cb80430406026a002c003044600140488025031e032c0e6806f00d1))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9582 : (runProg 5 (evenMask 217) (s9582,get4 s9582 0) p9582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h42 h68 h82 h86 h88 h90 h100 h102 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u86 86) u90 90)
  have u114 := (R (R (R u82 (R (R Z915 u66 66) u81 81) 82) u86 86) u90 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u84 (R u82 (R u68 Z999 68) 82) 84)
  have u116 := (R u84 (R u82 (R u68 Z1012 68) 82) 84)
  have u98 := (R u114 (R u102 (R u100 Z1750 100) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u100 (R u84 (R u68 Z177 68) 84) 100)
  have u72 := (R u100 (R u84 (R u68 Z186 68) 84) 100)
  have u76 := (R u100 (R u84 (R u68 Z187 68) 84) 100)
  have good : Claims4 f s9582 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2872,(R (R Z7409 u88 88) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z3589,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R Z4937 u76 76) u86 86),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2040,Z5605,Z2040,Z2040⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z7526 u88 88) u98 98),(R u65 Z239 65)⟩,⟨Z1063,Z3795,Z1063,Z1063⟩,⟨Z1504,(R Z5033 u76 76),Z1504,Z1504⟩,⟨(R u42 Z2156 42),Z5870,(R u42 Z2156 42),(R u42 Z2156 42)⟩⟩,⟨⟨(R u65 Z441 65),(R u127 Z3252 127),(R Z7586 u118 118),(R u65 Z441 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z4747 u72 72) u76 76),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5316 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u42 Z2360 42),(R (R Z7067 u83 83) u122 122),(R u42 Z2360 42),(R u42 Z2360 42)⟩⟩,⟨⟨Z689,(R u127 Z3297 127),(R (R Z7824 u104 104) u116 116),Z689⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z4827 u72 72),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R Z5395 u86 86),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R Z2504 u104 104),(R Z7151 u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7491 u88 88) u98 98),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u15 Z765 15),Z3635,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u28 Z1404 28),(R (R Z4948 u76 76) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u42 Z2142 42),Z5728,(R u42 Z2142 42),(R u42 Z2142 42)⟩⟩,⟨⟨(R u15 Z308 15),(R u63 Z3128 63),(R (R (R Z7530 u88 88) u98 98) u122 122),(R u15 Z308 15)⟩,⟨Z1078,Z3831,Z1078,Z1078⟩,⟨Z1515,(R Z5051 u76 76),Z1515,Z1515⟩,⟨(R u42 Z2246 42),(R Z6887 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R u127 Z3258 127),(R (R Z7632 u118 118) u122 122),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1185,(R (R Z4784 u72 72) u86 86),Z1185,Z1185⟩,⟨(R u28 Z1617 28),(R Z5326 u86 86),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u102 Z2394 102),(R Z7084 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨Z708,Z3320,(R Z7843 u116 116),Z708⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z4851 u72 72),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z5411 u86 86),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2610 49),(R Z7164 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u26 Z2978 26),(R (R Z7512 u88 88) u98 98),(R u1 Z200 1)⟩,⟨(R u79 Z794 79),Z3684,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u28 Z1413 28),(R Z4980 u76 76),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u42 Z2147 42),Z5750,(R u42 Z2147 42),(R u42 Z2147 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3195,(R Z7553 u88 88),(R u79 Z346 79)⟩,⟨Z1086,Z3873,Z1086,Z1086⟩,⟨Z1520,(R Z5075 u86 86),Z1520,Z1520⟩,⟨(R u100 Z2276 100),(R Z6948 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u79 Z550 79),(R u63 Z3267 63),(R (R Z7731 u116 116) u122 122),(R u79 Z550 79)⟩,⟨Z1192,(R (R Z4795 u72 72) u86 86),Z1192,Z1192⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5350 u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7090 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z717,Z3433,(R (R (R Z7852 u116 116) u118 118) u122 122),Z717⟩,⟨(R u28 (R u26 Z1301 26) 28),(R Z4858 u72 72),(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨Z1977,(R Z5415 u86 86),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R (R Z7172 u118 118) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3071,(R (R Z7519 u88 88) u116 116),(R u65 Z226 65)⟩,⟨(R Z940 u20 20),Z3762,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1496,(R Z5004 u76 76),Z1496,Z1496⟩,⟨(R u42 Z2152 42),Z5835,(R u42 Z2152 42),(R u42 Z2152 42)⟩⟩,⟨⟨(R Z378 u4 4),(R u127 Z3248 127),(R (R Z7560 u88 88) u122 122),(R Z378 u4 4)⟩,⟨Z1129,(R (R Z4736 u72 72) u76 76),Z1129,Z1129⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5085 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2344,(R (R Z6957 u88 88) u118 118),Z2344,Z2344⟩⟩,⟨⟨(R u79 Z658 79),(R u127 Z3292 127),(R (R Z7760 u98 98) u116 116),(R u79 Z658 79)⟩,⟨Z1202,(R Z4800 u72 72),Z1202,Z1202⟩,⟨(R Z1788 u36 36),(R Z5371 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2476,(R (R Z7094 u88 88) u122 122),Z2476,Z2476⟩⟩,⟨⟨(R u79 Z744 79),Z3505,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4900 u72 72),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2027 u104 104),Z5461,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7331 u83 83) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2875,(R (R Z7410 u88 88) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z3613,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z4939 u76 76) u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2050,Z5606,Z2050,Z2050⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z7527 u88 88) u98 98),(R Z272 u38 38)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3800,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1510,(R Z5034 u76 76),Z1510,Z1510⟩,⟨Z2242,(R Z6350 u88 88),Z2242,Z2242⟩⟩,⟨⟨(R u42 Z472 42),(R u127 Z3253 127),(R (R Z7596 u98 98) u122 122),(R u42 Z472 42)⟩,⟨(R Z1179 u88 88),(R (R Z4748 u72 72) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5323 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u42 Z2361 42),(R Z7068 u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩⟩,⟨⟨Z696,(R u127 Z3299 127),(R (R Z7826 u104 104) u122 122),Z696⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z4834 u72 72),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨(R u102 Z1899 102),(R Z5404 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2505 u104 104),(R (R Z7155 u104 104) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R Z7494 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),Z3641,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R (R Z4949 u76 76) u86 86),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨(R u42 Z2144 42),Z5729,(R u42 Z2144 42),(R u42 Z2144 42)⟩⟩,⟨⟨(R u15 Z309 15),(R u127 Z3153 127),(R (R Z7536 u88 88) u116 116),(R u15 Z309 15)⟩,⟨Z1080,Z3854,Z1080,Z1080⟩,⟨(R u26 Z1517 26),(R Z5052 u76 76),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u42 Z2254 42),(R Z6932 u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩⟩,⟨⟨(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R u127 Z3260 127),(R (R Z7715 u104 104) u116 116),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106)⟩,⟨Z1186,(R (R Z4786 u72 72) u86 86),Z1186,Z1186⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5341 u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7085 u88 88) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z714,Z3378,(R Z7844 u118 118),Z714⟩,⟨(R u28 (R u26 Z1292 26) 28),(R Z4855 u72 72),(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),(R Z5412 u86 86),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),(R Z7165 u118 118),(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u127 Z3050 127),(R (R Z7515 u88 88) u104 104),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z3756,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1470,(R Z4983 u76 76),Z1470,Z1470⟩,⟨(R u42 Z2148 42),Z5751,(R u42 Z2148 42),(R u42 Z2148 42)⟩⟩,⟨⟨Z369,Z3200,(R (R Z7556 u88 88) u122 122),Z369⟩,⟨Z1090,Z3875,Z1090,Z1090⟩,⟨Z1529,(R Z5077 u86 86),Z1529,Z1529⟩,⟨(R u100 Z2285 100),(R (R Z6949 u88 88) u98 98),(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨(R u79 Z557 79),(R u63 Z3270 63),(R (R Z7732 u118 118) u122 122),(R u79 Z557 79)⟩,⟨Z1196,(R (R Z4796 u72 72) u86 86),Z1196,Z1196⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7091 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z3434,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R Z4881 u72 72),(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2001,(R Z5416 u86 86),Z2001,Z2001⟩,⟨(R (R Z2776 u38 38) u50 50),(R (R Z7311 u83 83) u88 88),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u28 Z3086 28),(R (R Z7520 u88 88) u118 118),(R u65 Z227 65)⟩,⟨(R Z941 u20 20),Z3763,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1497,(R Z5009 u76 76),Z1497,Z1497⟩,⟨(R u42 Z2153 42),Z5836,(R u42 Z2153 42),(R u42 Z2153 42)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z3249 127),(R (R Z7563 u88 88) u122 122),(R u65 Z434 65)⟩,⟨Z1130,(R (R Z4738 u72 72) u76 76),Z1130,Z1130⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5086 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2345,(R (R Z6958 u88 88) u122 122),Z2345,Z2345⟩⟩,⟨⟨(R u79 Z659 79),(R u127 Z3294 127),(R (R Z7761 u98 98) u118 118),(R u79 Z659 79)⟩,⟨(R Z1204 u20 20),(R Z4802 u72 72),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u100 Z1796 100),(R Z5372 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2477,(R Z7104 u116 116),Z2477,Z2477⟩⟩,⟨⟨(R u79 Z745 79),Z3517,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1390 u92 92),(R Z4901 u72 72),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2028 u104 104),Z5462,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z7397 u83 83) u118 118) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2878,(R Z7422 u122 122),(R u1 Z8 1)⟩,⟨Z758,Z3632,Z758,Z758⟩,⟨(R u28 Z1400 28),(R (R Z4941 u76 76) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2135 u97 97) u121 121),Z5630,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3122 u92 92) u116 116),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u102 Z282 102)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z3813,(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R u26 Z1511 26),(R Z5043 u76 76),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u42 Z2243 42),(R Z6358 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R u127 Z3254 127),(R Z7611 u122 122),(R u42 (R u26 Z475 26) 42)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R Z4749 u72 72) u76 76),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5324 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2382 102),(R Z7081 u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨Z697,(R u127 Z3300 127),(R (R (R Z7831 u104 104) u116 116) u122 122),Z697⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z4835 u72 72),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨(R u102 Z1901 102),(R Z5405 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2597 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7499 u88 88) u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z3642,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R (R Z4950 u76 76) u86 86),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R u42 Z2145 42),Z5730,(R u42 Z2145 42),(R u42 Z2145 42)⟩⟩,⟨⟨(R u79 Z340 79),(R u127 Z3154 127),(R (R Z7538 u88 88) u122 122),(R u79 Z340 79)⟩,⟨Z1084,Z3861,Z1084,Z1084⟩,⟨(R u26 Z1518 26),(R Z5054 u76 76),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u42 Z2255 42),Z6935,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u90 90) u106 106),(R u127 Z3261 127),(R (R Z7716 u104 104) u118 118),(R (R (R (R Z511 u66 66) u76 76) u90 90) u106 106)⟩,⟨Z1190,(R (R Z4788 u72 72) u86 86),Z1190,Z1190⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5348 u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7088 u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z715,Z3380,(R (R Z7846 u116 116) u118 118),Z715⟩,⟨(R u26 Z1295 26),(R Z4856 u72 72),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),(R Z5413 u86 86),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R Z7170 u116 116) u118 118),(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u127 Z3051 127),(R Z7517 u88 88),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z3760,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1478,(R Z4988 u76 76),Z1478,Z1478⟩,⟨(R u42 Z2150 42),Z5833,(R u42 Z2150 42),(R u42 Z2150 42)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z3224 u118 118) u122 122),(R Z7557 u88 88),(R Z375 u4 4)⟩,⟨Z1091,Z3881,Z1091,Z1091⟩,⟨Z1530,(R Z5080 u86 86),Z1530,Z1530⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6954 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩⟩,⟨⟨(R Z587 u4 4),(R u63 Z3272 63),(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z587 u4 4)⟩,⟨Z1197,(R (R Z4797 u72 72) u86 86),Z1197,Z1197⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7092 u88 88) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z3452,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1341,(R Z4882 u72 72),Z1341,Z1341⟩,⟨(R Z2024 u104 104),(R Z5417 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R (R Z7317 u83 83) u88 88) u116 116),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u28 Z3087 28),(R (R Z7521 u88 88) u122 122),(R u65 Z232 65)⟩,⟨Z1046,Z3793,Z1046,Z1046⟩,⟨Z1499,(R Z5010 u76 76),Z1499,Z1499⟩,⟨(R u42 Z2154 42),Z5858,(R u42 Z2154 42),(R u42 Z2154 42)⟩⟩,⟨⟨(R u65 Z437 65),(R u127 Z3250 127),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u65 Z437 65)⟩,⟨Z1171,(R (R Z4740 u72 72) u76 76),Z1171,Z1171⟩,⟨(R (R Z1552 u86 86) u90 90),Z5191,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u42 Z2349 42),(R Z6990 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩⟩,⟨⟨(R u79 Z660 79),(R u127 Z3295 127),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u79 Z660 79)⟩,⟨Z1235,(R Z4810 u72 72),Z1235,Z1235⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5393 u86 86),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2478,(R Z7105 u118 118),Z2478,Z2478⟩⟩,⟨⟨(R u79 Z748 79),Z3524,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4902 u72 72),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2038,Z5506,Z2038,Z2038⟩,⟨(R u127 Z2852 127),(R Z7400 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2884,(R Z7490 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z3633,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u28 Z1401 28),(R (R Z4946 u76 76) u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u42 Z2141 42),Z5650,(R u42 Z2141 42),(R u42 Z2141 42)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z7529 u88 88) u98 98) u118 118),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z3830,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨(R u26 Z1513 26),(R Z5045 u76 76),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u42 Z2245 42),(R (R Z6398 u88 88) u122 122),(R u42 Z2245 42),(R u42 Z2245 42)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R u127 Z3257 127),(R (R Z7631 u116 116) u122 122),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1184,(R (R Z4752 u72 72) u86 86),Z1184,Z1184⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5325 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2389 102),(R Z7082 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩⟩,⟨⟨Z705,Z3318,(R (R (R Z7832 u104 104) u118 118) u122 122),Z705⟩,⟨(R u28 (R u26 Z1289 26) 28),(R Z4836 u72 72),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R u102 Z1906 102),(R Z5408 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2598 49),(R (R Z7157 u104 104) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R Z7500 u88 88) u122 122),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),Z3649,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z4963 u76 76),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u42 Z2146 42),Z5747,(R u42 Z2146 42),(R u42 Z2146 42)⟩⟩,⟨⟨(R u79 Z341 79),(R u127 Z3166 127),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u79 Z341 79)⟩,⟨Z1085,Z3866,Z1085,Z1085⟩,⟨(R u26 Z1519 26),(R Z5073 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u42 Z2258 42),(R Z6944 u118 118),(R u42 Z2258 42),(R u42 Z2258 42)⟩⟩,⟨⟨(R u15 Z519 15),(R u63 Z3266 63),(R (R Z7730 u116 116) u118 118),(R u15 Z519 15)⟩,⟨Z1191,(R (R Z4791 u72 72) u86 86),Z1191,Z1191⟩,⟨(R Z1656 u88 88),(R Z5349 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7089 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z716,Z3395,(R (R Z7848 u118 118) u122 122),Z716⟩,⟨(R u28 (R u26 Z1300 26) 28),(R Z4857 u72 72),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),(R Z5414 u86 86),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118)⟩,⟨(R u49 Z2706 49),(R (R Z7171 u116 116) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u127 Z3063 127),(R Z7518 u88 88),(R u65 Z225 65)⟩,⟨(R Z939 u20 20),Z3761,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1481,(R Z4989 u76 76),Z1481,Z1481⟩,⟨(R u42 Z2151 42),Z5834,(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z377,(R (R Z3225 u118 118) u122 122),(R (R Z7558 u88 88) u116 116),Z377⟩,⟨Z1096,(R (R (R Z4735 u72 72) u76 76) u86 86),Z1096,Z1096⟩,⟨Z1542,(R Z5084 u86 86),Z1542,Z1542⟩,⟨Z2326,(R Z6955 u88 88),Z2326,Z2326⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z3291 127),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u15 Z621 15)⟩,⟨Z1198,(R (R Z4798 u72 72) u86 86),Z1198,Z1198⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R Z5370 u86 86),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨Z2454,(R (R Z7093 u88 88) u118 118),Z2454,Z2454⟩⟩,⟨⟨(R u79 Z743 79),Z3498,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4899 u72 72),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2025 u104 104),Z5440,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7319 u83 83) u88 88) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u28 Z3091 28),(R (R Z7525 u88 88) u98 98),(R u65 Z237 65)⟩,⟨Z1048,Z3794,Z1048,Z1048⟩,⟨Z1500,(R Z5032 u76 76),Z1500,Z1500⟩,⟨(R u42 Z2155 42),Z5869,(R u42 Z2155 42),(R u42 Z2155 42)⟩⟩,⟨⟨(R u65 Z440 65),(R u127 Z3251 127),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u65 Z440 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R Z4743 u72 72) u76 76),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u42 Z2354 42),(R (R Z7036 u118 118) u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩⟩,⟨⟨Z671,(R u127 Z3296 127),(R (R (R Z7768 u98 98) u118 118) u122 122),Z671⟩,⟨Z1273,(R Z4811 u72 72),Z1273,Z1273⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5394 u86 86),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2479,(R Z7126 u118 118),Z2479,Z2479⟩⟩,⟨⟨(R u79 Z749 79),Z3551,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R (R Z4905 u76 76) u86 86),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2039,Z5600,Z2039,Z2039⟩,⟨Z2871,(R (R Z7401 u88 88) u98 98),Z2871,Z2871⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9582 ok9582)

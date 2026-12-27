import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s35031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 8707746006181656166450) (lf 57349)) (node (lf 121508719730829) (lf 1080981571400237142) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 630578720997998600) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517))) (node (node (lf 9739988966106397196292) (lf 3473723) (lf 1044938475428446268) (lf 9739988966106397196292)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 1044916484390510612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 7453376395475658784780) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 100067235512366) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 958485) (lf 909832140706365500) (lf 958485) (lf 958485)) (node (lf 16846315731) (lf 7453367392674450538516) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515673) (lf 138553498501216) (lf 1515673) (lf 1515673)) (node (lf 6510321741) (lf 8559919828922833928200) (lf 6510321741) (lf 6510321741)) (node (lf 139105067180253) (lf 945846089486581796) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597575) (lf 3457297) (lf 7231970454783723536440) (lf 1597575)) (node (lf 1319055) (lf 7084252365015470014480) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 990866691188293640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 6124985642184786214924) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3293509) (lf 990899677946413124) (lf 1006739467)) (node (lf 12416508041) (lf 963853888912982040) (lf 12416508041) (lf 12416508041)) (node (lf 12249124504285601153036) (lf 990896932388569124) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554573168874) (lf 1044912087149379596) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 12684927125) (lf 131953610063926) (lf 12684927125) (lf 12684927125)) (node (lf 9076798001593970114710) (lf 1062957271447494724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 8707809040083765051412) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094446217) (lf 13423108168) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 7896107285733515526202) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 6567779555349635563528) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 846767997195878438) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 891813889074315320) (lf 4630683653)) (node (lf 4362346521) (lf 819734302119346192) (lf 4362346521) (lf 4362346521)) (node (lf 4899528773) (lf 891789698409218060) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 738667312487628812) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944059559947) (lf 3539277) (lf 8560280153176907939914) (lf 15944059559947)) (node (lf 129205167055019) (lf 113260167282716) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079625) (lf 891817740988891178) (lf 16175079625) (lf 16175079625)) (node (lf 16040911055) (lf 8707610881700160389140) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991257) (lf 990902981514461258) (lf 991257) (lf 991257)) (node (lf 141303956185273) (lf 7748434241857140441124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 107214061273134) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 1008916274136842312) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 7305676339897124077576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 7231925411090868355114) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 8117450201319434911804) (lf 4764803079)) (node (lf 303139) (lf 9297861658262689251352) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 860285395295158292) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 828739305035202572) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 85771370446980) (lf 3408225) (lf 85771370446980) (lf 85771370446980)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1062954527366152242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 7231952420594004721684) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910035) (lf 878304192119652376) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 16643981388) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1062977068226936936) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 7453331372673524531236) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 1080973874818842696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 1135043453861691468) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 8707691939896383438856) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 8560199070791429079082) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 8117459203021131530290) (lf 155655)) (node (lf 8117414157133615939724) (lf 1117012567442522202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 860280996443275272) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8560199052099731406856) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205143287027277830) (lf 3350935) (lf 891820486144081988) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 7379562404179991855128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 122605479559188) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 891789699818504204) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308953267) (lf 11677564974) (lf 16308953267) (lf 16308953267)) (node (lf 7852302357) (lf 105015977869372) (lf 7852302357) (lf 7852302357)) (node (lf 8121131123) (lf 8707745989688981749780) (lf 8121131123) (lf 8121131123))) (node (node (lf 31337759285257) (lf 107212853313564) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711688377) (lf 7600959373956556062766) (lf 16711688377) (lf 16711688377)) (node (lf 53332555702301) (lf 6124985639985762959368) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653501) (lf 1062939679798427684) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8560136028093227171896) (lf 1335443)) (node (lf 1269903) (lf 102264245534736) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 105012488208392) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 7453151215494289850380) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3227975) (lf 8560199086184591867974) (lf 5033517067)) (node (lf 15637880997) (lf 9150548914451132366872) (lf 15637880997) (lf 15637880997)) (node (lf 13893198023) (lf 105014367256612) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 6936714443421567451156) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 101167016476820) (lf 109963645616186) (lf 101167016476820) (lf 101167016476820)) (node (lf 712729) (lf 909835989198389318) (lf 712729) (lf 712729)) (node (lf 16577781943) (lf 8707908119275567382548) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 1335372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 900825483691229248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 7305649318299359805448) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8117450189224807006246) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 909828287583830072) (lf 13221568645)) (node (lf 6510092321) (lf 9150449830861283524624) (lf 6510092321) (lf 6510092321)) (node (lf 4899528713) (lf 1044940126306500620) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 747674511742386188) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 1062960570519355466) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 131951865233436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123159128375440) (lf 1044928579018416170) (lf 123159128375440) (lf 123159128375440)) (node (lf 1974385) (lf 7453250299084138692628) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 927848735286345744) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 13422395464) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120770585) (lf 111063493148746) (lf 8120770585) (lf 8120770585)) (node (lf 136905708339384) (lf 801730901410463780) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698373275) (lf 878307492667850806) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 9150548940839411433544) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 7453286321284087955464) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 7231952432688632627242) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 7453376421863937851452) (lf 11208302727)) (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 1004403881905946644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960491) (lf 7748479264659274694668) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301739535) (lf 3539297) (lf 5301739535) (lf 5301739535)) (node (lf 1433745) (lf 7896107269240841109532) (lf 1433745) (lf 1433745)) (node (lf 958547) (lf 882806686598291512) (lf 958547) (lf 958547)) (node (lf 1974509) (lf 8117396136133673811988) (lf 1974509) (lf 1974509))) (node (node (lf 3691175955) (lf 107212584878104) (lf 3691175955) (lf 3691175955)) (node (lf 1405189058262908952) (lf 131955220676686) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 129755190820972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 119859854393420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806208975238779568160) (lf 9150593984532266614870) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 7453331357280361742344) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 8707908131370195288106) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8117513246216660074546) (lf 1106053)) (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 125907571875973) (lf 882810539452432392) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070777794724) (lf 945830696323792904) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 13490004103) (lf 3473729) (lf 8707773037675025088580) (lf 13490004103)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 860290893927120932) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 8707773006888699510796) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 12685090995) (lf 136351119769646) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 909834883244310596) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 8707754996888236507156) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797321) (lf 1080971123422527516) (lf 2214797321) (lf 2214797321)) (node (lf 33539064487979) (lf 9150593962542034059310) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 6936642379230459625480) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606910140) (lf 801732000922091558) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 872488965) (lf 3391773) (lf 7453367412465659838520) (lf 872488965)) (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 860277698176778252) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 6567779557548658819084) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3162443) (lf 945864781184254022) (lf 13624254603)) (node (lf 1908873) (lf 9150666008041444212760) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 945860936248999974) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 738671710534139924) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 3408255) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796967) (lf 131953878499386) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885321) (lf 990900782491205702) (lf 8120885321) (lf 8120885321)) (node (lf 8121147497) (lf 6936723459416915230756) (lf 8121147497) (lf 8121147497))) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 1116998268757835840) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 6936723444023752441864) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 8707755006783841157158) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 8707854095871248138296) (lf 11074183301)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 105012756643852) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 801717707270930444) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797112474035109892) (lf 3293529) (lf 1062964968565866578) (lf 9887797112474035109892)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 131956429357200) (lf 882803388063408178) (lf 131956429357200) (lf 131956429357200)) (node (lf 1657386792662171752) (lf 7231925398996240449556) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10268876947) (lf 1116999919636250640) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 1062964973599031378) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 7453313358275015016484) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069837) (lf 1135014320964337722) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091037) (lf 9150666034429723279432) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 8707664918298619166728) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 8560136020396645777450) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 8560199080687033729084) (lf 11208417415)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 891817739512496148) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 846753703544717324) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 1974465) (lf 1134992876326453276) (lf 1974465) (lf 1974465)) (node (lf 7852417093) (lf 891817741928415288) (lf 7852417093) (lf 7852417093)) (node (lf 1990771) (lf 7231970434992514236436) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 981891931351760920) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 131955757547606) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 6567671468958578475016) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7748515306650433257508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 136347495530563) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 9150666047623862812768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 828760195756130354) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 990889782341763122) (lf 1597573)) (node (lf 778255) (lf 7084234350616960499728) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 909832137216704520) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 8707908112678497615880) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 3178821) (lf 8707809066472044118084) (lf 13490069641)) (node (lf 1368229) (lf 8265042148516679974936) (lf 1368229) (lf 1368229)) (node (lf 59928551661581) (lf 891802892548751396) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 945832895347048460) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 12013838485) (lf 109963377180726) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951430) (lf 990899676537126980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 8707773011286746021908) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 12215148598) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 7748299118475156291592) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060608667254972) (lf 8707691956389057855526) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 860290892316508172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 7453223273088327909388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3293515) (lf 1062958371496099910) (lf 13624369291)) (node (lf 10994520702000933650442) (lf 102265050841116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174932169) (lf 860288695306485802) (lf 16174932169) (lf 16174932169)) (node (lf 16175194319) (lf 7305658332095684329492) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 12885524544) (lf 30239992635415) (lf 30239992635415)) (node (lf 991329) (lf 1062958376529264710) (lf 991329) (lf 991329)) (node (lf 8121131065) (lf 8560054952304818077732) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537361555) (lf 16107462768) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 8707610875103090622472) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 8560280133385698639910) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1062950674914705464) (lf 1105927)) (node (lf 12953329809) (lf 7379400274593406222360) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 860278798225293332) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 7453313345080875483148) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 702640716170477700) (lf 3490139) (lf 1062977063193772136) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 8264979100320919928860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757748243) (lf 891817741525762098) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107241) (lf 8117369114535909539860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876933) (lf 10200834072) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 13825065036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1044956072647655516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 8707691955289546227748) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 109962102145096) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1135026961187029068) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 7305739390291907379208) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 882798993238163498) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3211577) (lf 8560280145480326545468) (lf 1122313)) (node (lf 1315106069256880132) (lf 136349643374616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 945860935041040404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 8117450174931155845132) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 32439284424723) (lf 9150593952646429409308) (lf 32439284424723) (lf 32439284424723)) (node (lf 958557) (lf 105015709433912) (lf 958557) (lf 958557)) (node (lf 8255332403) (lf 8117414150532183326740) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 131956025983066) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369947) (lf 7305541231908302716936) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 8560181053094384680996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 105014367084580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 7453367409167124955186) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 882803391284674610) (lf 90117)) (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 860268901815189512) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8707754990291166740488) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 7453376426261984362564) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 7379517368183718068248) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 1062954525352886292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 8117459182130410602508) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 102266258800686) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852499013) (lf 1044938474622804028) (lf 7852499013) (lf 7852499013)) (node (lf 16846315699) (lf 7748515297854340235284) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 2039993) (lf 136355548954736) (lf 2039993) (lf 2039993)) (node (lf 8389402717) (lf 8707493781512778776584) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180221) (lf 8560280132286187012132) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204363) (lf 3490065) (lf 7453331383668640809016) (lf 1204363)) (node (lf 1564833) (lf 8264843985735028801552) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 1044940126038065160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 6789068428839538032652) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3342661) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 1515685) (lf 1008889885857775640) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 1044940127917113380) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1062926485658894348) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1319057) (lf 3375485) (lf 1319057) (lf 1319057)) (node (lf 846777896962130068) (lf 136351656640566) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 794711) (lf 107764958265412) (lf 794711) (lf 794711)) (node (lf 16577880279) (lf 945837293393559572) (lf 16577880279) (lf 16577880279))) (node (node (lf 6789122479188201341064) (lf 13422362691) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 6789140484234552836104) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 7305793449980110340134) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 8117477220718175928376) (lf 4630814725)) (node (lf 6509830169) (lf 9150404794865009737744) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 909832137485139980) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 6789149493632830849036) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42332338626571) (lf 3359055) (lf 8707854105766852788298) (lf 42332338626571)) (node (lf 129204361715851) (lf 117658213859356) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101141137) (lf 909832139498405930) (lf 15101141137) (lf 15101141137)) (node (lf 16040911023) (lf 747678909788897300) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 89619861962768) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967241) (lf 1044946177043005514) (lf 8120967241) (lf 8120967241)) (node (lf 140754200477928) (lf 8117369123332002562084) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14698111123) (lf 927848737299611694) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472891) (lf 1117002666804346952) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 7453250292487068925960) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 7453286339975785627690) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 8560172059089269456956) (lf 4765048839)) (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 801722103908155412) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 7231970430594467725324) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 3473761) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218744414351) (lf 9150449837458353291292) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 97864320016434) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175177961) (lf 7305739396888977145876) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 16912449612) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 1062977062656868447) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 7748479277853414228004) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 1117002671837872200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 828737106011947016) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 909820591002435626) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 891810590539431986) (lf 155659)) (node (lf 8117414155484147122316) (lf 1135026965952036954) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 860285394489851912) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8707773004689676255240) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277828) (lf 3375425) (lf 7748542345840383574084) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 864774696439644184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 860280998322323492) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 7748542315054057996300) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550824083) (lf 113261375242286) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 891820491177246788) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 882786898610257940) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893641) (lf 927848736091652124) (lf 1677893641) (lf 1677893641)) (node (lf 136902151184537) (lf 8265042160611307880494) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725987057693) (lf 6272559592575707807752) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 7231889380094826070054) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3293461) (lf 8707709980683172020280) (lf 1597587)) (node (lf 1564827) (lf 105562780467216) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 74774576095240) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3293511) (lf 8707773038774536716358) (lf 9597722763)) (node (lf 15637717129) (lf 9298122867041077215256) (lf 15637717129) (lf 15637717129)) (node (lf 16040714443) (lf 90167738884132) (lf 16040714443) (lf 16040714443)) (node (lf 7584211047) (lf 7231862348601457147924) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 103366039732372) (lf 12482871354) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510272585) (lf 909835982755938374) (lf 6510272585) (lf 6510272585)) (node (lf 16577650871) (lf 1044916485195890708) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278472) (lf 622659) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 7896107289032050409536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 8560027915313891016712) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8560172046994641551398) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 8117513249515194957880) (lf 10000375941)) (node (lf 10805813401) (lf 9150485859658302554128) (lf 10805813401) (lf 10805813401)) (node (lf 57729259986953) (lf 1044912086343999500) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 8560054939110678544396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 990907374527807570) (lf 81000833945388945089052676)) (node (lf 1053937981793255562) (lf 136349911810076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131955221397648) (lf 1062954526829281322) (lf 131955221397648) (lf 131955221397648)) (node (lf 62129856946281) (lf 8560054943508725055508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946361877) (lf 981874338628845584) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449786056728) (lf 111058459811914) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1153058410315186360) (lf 6936804524210208047140) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 107214598144054) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 9298122893429356281928) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 7748434226463977652232) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 7305739408983605051434) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 8560181066288524214332) (lf 13355786375)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 8117414146134136815628) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154239499) (lf 3162467) (lf 3154239499) (lf 3154239499)) (node (lf 1974447) (lf 8265042150715703230492) (lf 1974447) (lf 1974447)) (node (lf 679957) (lf 882810542673657912) (lf 679957) (lf 679957)) (node (lf 17248952553) (lf 8560117993903508357140) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838659603) (lf 927848735823216664) (lf 5838659603) (lf 5838659603)) (node (lf 1405189058732695576) (lf 136353267253326) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029675162) (lf 129750157590623) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 846766897684250660) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 123156241842252) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 9298276023513268551766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 8560136001704948105224) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 1044928579823796266) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 8560235103986494619698) (lf 1138821)) (node (lf 778273) (lf 5756068777307456864272) (lf 778273) (lf 778273)) (node (lf 125357748953282) (lf 882780300131205128) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455))) (node (node (lf 10268778629) (lf 3506497) (lf 909834884653596740) (lf 10268778629)) (node (lf 12282290311) (lf 9298023787849274884120) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 882810541331480612) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 909804098328018956) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956873) (lf 3506545) (lf 9731956873) (lf 9731956873)) (node (lf 12416606357) (lf 138550143057966) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 945863686705791044) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 891794097865015316) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410057) (lf 1116999920441557020) (lf 3825410057) (lf 3825410057)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 7231790284410349322248) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606779068) (lf 6936804525309719674918) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 7748515317645549535288) (lf 1409359877)) (node (lf 1564815) (lf 117657408552976) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 860280996711710732) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 6789140486433576091660) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3195211) (lf 8560280150977884684358) (lf 11476787339)) (node (lf 1044936279761125512) (lf 9298275989428408090648) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714383) (lf 105014501474342) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 3441023) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796951) (lf 136351925076026) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839069209) (lf 990900776048754758) (lf 5839069209) (lf 5839069209)) (node (lf 66528440295481) (lf 8707610890496253411364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107144219) (lf 14631067738) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1135012667535753280) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 7231871349203642138632) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 891803993469665318) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 990893080876646456) (lf 13221666949)) (node (lf 10805780625) (lf 85772107743256) (lf 10805780625) (lf 10805780625)) (node (lf 7047028745) (lf 76973599350796) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 6936804511016068513804) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797112474236461060) (lf 3359067) (lf 8707908158857985982556) (lf 9887797112474236461060)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 882810542271004722) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 7305712375291212873748) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537312403) (lf 1134996725959720976) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 115461539659858) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 7748461263454904713252) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888187405) (lf 105564055633984) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 1117005965339246668) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 801715508247674888) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 7305793452179133595690) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 8707773033276978577468) (lf 13355901063)) (node (lf 160531180961796) (lf 119856968712216) (lf 160531180961796) (lf 160531180961796)) (node (lf 99739700883462732043010058) (lf 891794096455729172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 7305793435686459179020) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3342691) (lf 13892722831) (lf 13892722831)) (node (lf 1974417) (lf 8265105201110486532124) (lf 1974417) (lf 1974417)) (node (lf 5570600981) (lf 1004418177973239864) (lf 5570600981) (lf 5570600981)) (node (lf 7852679251) (lf 7305757411287486660628) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 136353804124246) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 6789032397843495747592) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366077) (lf 8560172045895129923620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 136352529055820) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559225) (lf 9298240000213807661152) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 7453367386077380771848) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8560136024794692288562) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 8707908135768241799218) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 945860934235734024) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 1044909888126124040) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3195205) (lf 945863681672626244) (lf 13490135177)) (node (lf 1515687) (lf 8855337958876459368472) (lf 1515687) (lf 1515687)) (node (lf 59929625468941) (lf 909832139095752740) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 8560280119092047478796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 12685090981) (lf 12214435894) (lf 12685090981) (lf 12685090981)) (node (lf 999917328870719638) (lf 1044942878508122180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 909808496374530068) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462601) (lf 12483584058) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 1116992771199696950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 8559955857719852957704) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 7231970444888118886438) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 882806689819557944) (lf 2483134469)) (node (lf 4362346525) (lf 136349106503696) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 882810539720867852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8117306059743079727116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624500363) (lf 3342667) (lf 8560235117180634153034) (lf 13624500363)) (node (lf 10994736874783047434250) (lf 105563585773596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893181585) (lf 860290894329774122) (lf 13893181585) (lf 13893181585)) (node (lf 16175194287) (lf 7453232284685629177876) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 878285499884830736) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 113262583201856) (lf 65424633258023) (lf 65424633258023)) (node (lf 794649) (lf 1062958370959122502) (lf 794649) (lf 794649)) (node (lf 8121032761) (lf 6789203550022498926628) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361547) (lf 16644333688) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 9150593972437638709312) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12987084341976450695200) (lf 747672312719130632) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 8707908129171172032550) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 7305793462074738245692) (lf 1006706695)) (node (lf 15100813457) (lf 7895909108658213191704) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 860280997248581652) (lf 15638012103) (lf 15638012103)) (node (lf 16712081641) (lf 8117396131735627300876) (lf 16712081641) (lf 16712081641))) (node (node (lf 702640716170477700) (lf 3539291) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 909832140035276850) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 8560090972305744085012) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312389) (lf 10939990040) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 14362001484) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1044956066809110620) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 828752499174735908) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 927851487487967304) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1117015860944044108) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 7453313342881852227592) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8560181056392919564330) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 8707854098070271393852) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 138548666662936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 945837291984273428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 8560172032700990390284) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 63225878470707) (lf 9298167905236374257692) (lf 63225878470707) (lf 63225878470707)) (node (lf 761877) (lf 101162855161912) (lf 761877) (lf 761877)) (node (lf 7718199347) (lf 8560136008302017871892) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 1135014318682636312) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 136354072559706) (lf 1581241) (lf 1581241)) (node (lf 6241869853) (lf 7453115184498247565320) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 8560199067492894195748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 1135020368882270286) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 107764958093380) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7748515314347014651954) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7453376416366379712562) (lf 155653)) (node (lf 8117288054694580748428) (lf 1135024766928781398) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 666607518017028104) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 891787500795248648) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205138888510980100) (lf 3522875) (lf 8560181070686570725444) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 819738700165857304) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 1062930883168428052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613))) (node (node (lf 18143082815497) (lf 3342701) (lf 18143082815497) (lf 18143082815497)) (node (lf 12550856883) (lf 105564793733166) (lf 12550856883) (lf 12550856883)) (node (lf 6241689621) (lf 1044940129527726140) (lf 6241689621) (lf 6241689621)) (node (lf 16309182643) (lf 8117450179329202356244) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 900827138327379996) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 138554572243056) (lf 16711622809) (lf 16711622809)) (node (lf 6510321693) (lf 630578722407284744) (lf 6510321693) (lf 6510321693)) (node (lf 139105067049149) (lf 8707908128071660404772) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335435) (lf 3522833) (lf 7748479288848530505784) (lf 1335435)) (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 1044909887320743944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 6936642381429482881036) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3162439) (lf 1044942873474957380) (lf 5033271307)) (node (lf 1351817) (lf 1116976278525280280) (lf 1351817) (lf 1351817)) (node (lf 12322920488879339945998) (lf 1044925280483532836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554573168868) (lf 6567779561946705330196) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 103366442500260) (lf 138550679928886) (lf 103366442500260) (lf 103366442500260)) (node (lf 712777) (lf 107759924928580) (lf 712777) (lf 712777)) (node (lf 16577880247) (lf 8560280123490093989908) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 13423370312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109995) (lf 9298167921729048674362) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 6936714436824497684488) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 7453367402570055188518) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 8560199078488010473528) (lf 9463472261)) (node (lf 4362346513) (lf 864770298393133072) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 945860934504169484) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 7231871351402665394188) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42332338626565) (lf 3408207) (lf 8707908148962381332554) (lf 42332338626565)) (node (lf 129205167022219) (lf 119857237147676) (lf 129205167022219) (lf 129205167022219)) (node (lf 16175079569) (lf 945860936517435434) (lf 16175079569) (lf 16175079569)) (node (lf 16040714415) (lf 6567806583544469602324) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 107212048007184) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 136352327729216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510157849) (lf 1044946171204460618) (lf 6510157849) (lf 6510157849)) (node (lf 1153058410315186360) (lf 8560090981101837107236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 981891932828155950) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 1135017065582264392) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 8560054936911655288840) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 801734199945347114) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 8707746011679214305340) (lf 9597689991)) (node (lf 352291) (lf 100065759117336) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 828743699524943892) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 7305757406889440149516) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 105015306780722) (lf 761939) (lf 761939)) (node (lf 17248952557) (lf 7453313349478921994260) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331224) (lf 119860592590926) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003407855819) (lf 127556167565416) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8117414159328276348964) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 1135017070347386952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 9150593980134220103758) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 7231970428395444469768) (lf 1925315) (lf 1925315)) (node (lf 17249018081) (lf 8560235099588448108586) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 8560199075189475590194) (lf 548883)) (node (lf 8117414157133615890572) (lf 1117015865977405536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5167980613) (lf 860288693024784392) (lf 5167980613) (lf 5167980613)) (node (lf 15906676901) (lf 909801899304763400) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 3408193) (lf 8117477227315245695044) (lf 10268778631)) (node (lf 12282355879) (lf 7896071238244798824472) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 860285396368900132) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8117477196528920117260) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16308986035) (lf 117659421818926) (lf 16308986035) (lf 16308986035)) (node (lf 5839151175) (lf 891820484734795844) (lf 5839151175) (lf 5839151175)) (node (lf 13724936103172250681444) (lf 7748524305053594992660) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3825410069) (lf 963877533110681628) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 1116988373153185838) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 6567707497755597504520) (lf 8389369933) (lf 8389369933)) (node (lf 139104127525053) (lf 7453250308979743342630) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 846777892800528440) (lf 7158066364012550996100)) (node (lf 1237135) (lf 109960827043856) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 860268902083624972) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3342663) (lf 909835984165224518) (lf 10403029131)) (node (lf 1515657) (lf 8855446045267516456984) (lf 1515657) (lf 1515657)) (node (lf 13893197967) (lf 882810541465698342) (lf 13893197967) (lf 13893197967)) (node (lf 7584211023) (lf 8560027921910960783380) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 103366442385556) (lf 113262180548666) (lf 103366442385556) (lf 103366442385556)) (node (lf 8120967255) (lf 945864786217418822) (lf 8120967255) (lf 8120967255)) (node (lf 9150697582724241866934) (lf 1062930883705405460) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302635262088) (lf 13825761358) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150619963546) (lf 8265042170506912530496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 8707601867903835865096) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 8707745999584586399782) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 945857084602859576) (lf 11074117765)) (node (lf 10805813393) (lf 1116971880478769168) (lf 10805813393) (lf 10805813393)) (node (lf 7047028805) (lf 1062954524816015372) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 7231925394598193938444) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797105876965343236) (lf 3178841) (lf 8707908153360427843666) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 138548935098396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131956429406352) (lf 105014769909802) (lf 131956429406352) (lf 131956429406352)) (node (lf 70926084186217) (lf 765693308298412052) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182728842672787832836) (lf 981891930814890000) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 1044950575089516626) (lf 1794139) (lf 1794139)) (node (lf 140754200363192) (lf 7231952429390097743908) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1286173) (lf 1116999922186387510) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 8855446071655795523656) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 8117369107938839773192) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 7453313361573549899818) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 891816088097570876) (lf 11208351879)) (node (lf 1400995) (lf 10201169944) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 882786897200971796) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266859) (lf 8560136003903971360780) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301985295) (lf 3195235) (lf 5301985295) (lf 5301985295)) (node (lf 16174669969) (lf 981870486714155036) (lf 16174669969) (lf 16174669969)) (node (lf 6241804357) (lf 882806688410271800) (lf 6241804357) (lf 6241804357)) (node (lf 1974505) (lf 8707691946493453205524) (lf 1974505) (lf 1974505))) (node (node (lf 5838921751) (lf 963859940656201752) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 138552290541646) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029609626) (lf 5460866824533992112136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 7305793448880598712356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186389) (lf 131954482479180) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 8855446081551400173658) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 8707709954294892953608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 1062942978333311018) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 945853786067976242) (lf 1204357)) (node (lf 221199) (lf 83572547584016) (lf 221199) (lf 221199)) (node (lf 109964384813188) (lf 891817738707189768) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449944167) (lf 8707854069482969071624) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 3522881) (lf 8117513256112264724548) (lf 13490004101)) (node (lf 15503646887) (lf 900803493458673688) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468997) (lf 882795693293994020) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 8560235083095773691916) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187983) (lf 3539313) (lf 1187983) (lf 1187983)) (node (lf 12685041829) (lf 102266795671606) (lf 12685041829) (lf 12685041829)) (node (lf 135804116164759) (lf 945863680263340100) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 7748542319452104507412) (lf 7986896983) (lf 7986896983))) (node (node (lf 84626873552489231146975240) (lf 1135014318951071772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 864791189114060854) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 7305577260705321746440) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 7231952430489609371686) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 8117450199120411656248) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 119856431841296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 860285394758287372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 6936714439023520940044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3244363) (lf 8707908146763358076998) (lf 13624270987)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 91267250511910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 6936723450620822208532) (lf 16175194347) (lf 16175194347))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 138550948364346) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120885273) (lf 1044943978019749958) (lf 8120885273) (lf 8120885273)) (node (lf 8121131113) (lf 6789167521225479897124) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959644179) (lf 15033720928) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 8265105220901695832128) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 7305658325498614562824) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 909818391979180070) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 8707908139066776682552) (lf 13221798021)) (node (lf 12953329817) (lf 6715317487938654404632) (lf 12953329817) (lf 12953329817)) (node (lf 12101532526851584983048) (lf 860277698713649172) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712016101) (lf 7231952416195958210572) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3391835) (lf 1044956067614490716) (lf 86321394720907)) (node (lf 61026049810471) (lf 7379517370382741323804) (lf 61026049810471) (lf 61026049810471)) (node (lf 6107619411) (lf 882803389875388466) (lf 6107619411) (lf 6107619411)) (node (lf 1657395039200723048) (lf 7453286327881157722132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321931657349) (lf 1135014318145765392) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 136352864600136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 115456506323026) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 8117396144929766834212) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 107215269232704) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564735) (lf 1117010363385823308) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 7453367404769078444074) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 8560235109484052758588) (lf 13356032135)) (node (lf 160535408844834) (lf 123155503644696) (lf 160535408844834) (lf 160535408844834)) (node (lf 99740291179273090748661770) (lf 909832138022010900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 7453367388276404027404) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 131954281660560) (lf 8265123215508996046876) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852417045) (lf 1044940129259290680) (lf 7852417045) (lf 7852417045)) (node (lf 7852679219) (lf 7453331363877431509012) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 138552827412566) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 6936606350433440595976) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 8707745998485074772004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 138551552344140) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559201) (lf 9298276037806919712880) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 7748515291257270468616) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 846774594265645106) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1044932977870307378) (lf 1204359)) (node (lf 1319067) (lf 9150269686876188377104) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 945830694914506760) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1062924286635638792) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 8560280149878373056580) (lf 7379382255801213173892)) (node (lf 1368201) (lf 9150485864056349065240) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601153092) (lf 945860936114782244) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 12685090965) (lf 113261912113206) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951382) (lf 1044942872669577284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 12886237248) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648939) (lf 8265006138411358617658) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295962) (lf 8707529810309797806088) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056879) (lf 7305757421183091310630) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 6509830173) (lf 138548129792016) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 882782499154460684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 8560027917512914272268) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 8707809069770579001418) (lf 7453250302387237781643)) (node (lf 10994736881380117200906) (lf 109961632350236) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079631) (lf 882810541734133802) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 7748380189865518874644) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 117660629778496) (lf 65424633258007) (lf 65424633258007)) (node (lf 991305) (lf 108864469893190) (lf 991305) (lf 991305)) (node (lf 113643749955258445950943288) (lf 7231925407792333471780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 16644595832) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 9298167925027583557696) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 17248821469) (lf 6789167505832317108232) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 1044926380800540710) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 7453367414664683094076) (lf 1543577607)) (node (lf 15101075617) (lf 8264843990133075312664) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 765693306889125908) (lf 13490512009) (lf 13490512009)) (node (lf 16175145161) (lf 8560117989505461846028) (lf 16175145161) (lf 16175145161))) (node (node (lf 79174300680324) (lf 3318163) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 945860937054306354) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 801722105317441556) (lf 16175194349) (lf 16175194349))) (node (node (lf 702645114753925252) (lf 10201096216) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 15033172044) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 1062970471157170268) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 7231970443788607258660) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 963880284506996808) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 1135030259721961548) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 8117396129536604045320) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 891806192492920874) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13745036271621) (lf 3359035) (lf 990895279899902012) (lf 13745036271621)) (node (lf 1351813) (lf 8264925054926368129048) (lf 1351813) (lf 1351813)) (node (lf 120410416439435) (lf 990873288258060308) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 8707745985290935238668) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3178861) (lf 13892968591) (lf 13892968591)) (node (lf 11289668611578869858322) (lf 9150666010240467468316) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 958533) (lf 882810542942093372) (lf 958533) (lf 958533)) (node (lf 16577880275) (lf 8707709960891962720276) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 10940022812) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 131956428636256) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605901) (lf 7748263089678137262088) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 8707773020082839044132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 129755190755423) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 882780301540491272) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8117450195821876772914) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 7748524321546269409330) (lf 90119)) (node (lf 8117414157133615939732) (lf 1080983770423492698) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 860277697908342792) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8117477194329896861704) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143286557491204) (lf 3277117) (lf 8707755023276515573828) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 8264961083723387158552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173196812426) (lf 105013293514772) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 8707754992490189996044) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 7852498965) (lf 1062954528037240892) (lf 7852498965) (lf 7852498965)) (node (lf 1126035163082014898) (lf 8560172037099036901396) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1677910025) (lf 89620667269148) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 138555109113976) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057741) (lf 6051198663690790535176) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653533) (lf 1044925281288912932) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597579) (lf 3391763) (lf 8117414170323392626744) (lf 1597579)) (node (lf 1269911) (lf 100065222246416) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 1062954524547579912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 7231790286609372577804) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885902347) (lf 3211591) (lf 1062957271984472132) (lf 2885902347)) (node (lf 1908901) (lf 8265105198911463276568) (lf 1908901) (lf 1908901)) (node (lf 12322920488879339913230) (lf 1062954526426628132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500244) (lf 105565599039546) (lf 103366442500244) (lf 103366442500244)) (node (lf 991319) (lf 122608700784708) (lf 991319) (lf 991319)) (node (lf 16577781975) (lf 990873289667346452) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 622627) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 9298276008120105762874) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553499295900) (lf 7231862342004387381256) (lf 138553499295900) (lf 138553499295900)) (node (lf 115457138689183988937637950) (lf 7748515307749944885286) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 8707773031077955321912) (lf 10000343173)) (node (lf 6509830161) (lf 8265006115321614434320) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 990896930777956364) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860028488) (lf 7305658327697637818380) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42333143965709) (lf 3457359) (lf 1044946172009840714) (lf 42333143965709)) (node (lf 837765199679471754) (lf 123155772080156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429406408) (lf 1044940128319766570) (lf 131956429406408) (lf 131956429406408)) (node (lf 8855513644349823500462) (lf 6789167512429386874900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 138551351017536) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967193) (lf 1062960575552520266) (lf 8120967193) (lf 8120967193)) (node (lf 140754200477880) (lf 8707664933691781955620) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14698111115) (lf 1116999921649516590) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 8265105225299742343240) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 7231925392399170682888) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 6936804527508742930474) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 882808888842813500) (lf 10134560903)) (node (lf 417827) (lf 102264782405656) (lf 417827) (lf 417827)) (node (lf 15638012041) (lf 860288693830090772) (lf 15638012041) (lf 15638012041)) (node (lf 7315742763) (lf 7453331359479384997900) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3514795) (lf 3154255887) (lf 3154255887)) (node (lf 1581231) (lf 900805692481929244) (lf 1581231) (lf 1581231)) (node (lf 680005) (lf 97864320278578) (lf 680005) (lf 680005)) (node (lf 17248952557) (lf 7748461254658811691028) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838675991) (lf 89620398833688) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058732695606) (lf 123159127523406) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 127551134302303) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 8560136017098110894116) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 113262784528460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 7305757404690416893960) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 8560280135584721895466) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 909824989048946738) (lf 77978150488493595035746308)) (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 97926681079912863791333380) (lf 860290892048072712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 8560235080896750436360) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 3440961) (lf 8560199085085080240196) (lf 110511187370119)) (node (lf 11745419399) (lf 8265006119719660945432) (lf 11745419399) (lf 11745419399)) (node (lf 59929625469003) (lf 860288694903832612) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 8560199054298754662412) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 123156980039726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986667591) (lf 909834889686761540) (lf 7986667591) (lf 7986667591)) (node (lf 2023543) (lf 8560181044298291658772) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 981891931620196380) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 8265105211006091182126) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 6789068426640514777096) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606910172) (lf 7231925408891845099558) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1089541) (lf 3375389) (lf 7305793459875714990136) (lf 1089541)) (node (lf 1564823) (lf 9664299024) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 666609717040283660) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 666609718449569804) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3424585) (lf 8560235114981610897478) (lf 11476770955)) (node (lf 1908921) (lf 9150593950447406153752) (lf 1908921) (lf 1908921)) (node (lf 16040714439) (lf 882796792805621798) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 8707601874500905631764) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 945864779774967878) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 14362632278) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9150485886046581620800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 738665113464373256) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 882796794214907942) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 8560280143281303289912) (lf 13221601413)) (node (lf 12953329821) (lf 1134986279256686608) (lf 12953329821) (lf 12953329821)) (node (lf 4899512329) (lf 1062926485121916940) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 8560090967907697573900) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474236461066) (lf 3277145) (lf 1044950570056351826) (lf 9887797112474236461066)) (node (lf 8633913991695749628042) (lf 8264925057125391384604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069697294480) (lf 93466273767466) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13577380161132323242088) (lf 6789203541226405904404) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657363) (lf 1080971122617221136) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 119860189937736) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 1044950569250971730) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 7305739405685070168100) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 107214866579514) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 9150593976835685220424) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 8560090965708674318344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8560118005998136262698) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 7748542341442337062972) (lf 13355835527)) (node (lf 1466531) (lf 113259898847256) (lf 1466531) (lf 1466531)) (node (lf 58829174317131) (lf 1004410478975811604) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 8707709956493916209164) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3228003) (lf 9731956875) (lf 9731956875)) (node (lf 1581201) (lf 1008892084881031196) (lf 1581201) (lf 1581201)) (node (lf 6241804309) (lf 1004410481391730744) (lf 6241804309) (lf 6241804309)) (node (lf 2105585) (lf 828743703081713684) (lf 2105585) (lf 2105585))) (node (node (lf 10268893331) (lf 963877532842246168) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 123159664394326) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 6051162634893771505672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 7453367401470543560740) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572230805) (lf 136350381572172) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 9298167939321234718810) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 846751504521461768) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 7231952437086679138354) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8560280139982768406578) (lf 1335429)) (node (lf 188431) (lf 6715299469142098378768) (lf 188431) (lf 188431)) (node (lf 1026930679425286276) (lf 891787499385962504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 990866692597579784) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268844169) (lf 3547567) (lf 8560235113882099269700) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 7896107267041817853976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 891817740586237988) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 8707809035685718540300) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731940489) (lf 3277173) (lf 9731940489) (lf 9731940489)) (node (lf 12685041813) (lf 105565330604086) (lf 12685041813) (lf 12685041813)) (node (lf 135804116066455) (lf 1004418178778546244) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 8560199058696801173524) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122774184073) (lf 11678277678) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924883483) (lf 900819986133090358) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890977949) (lf 7453151213295266594824) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548160517701820) (lf 8117396146029278461990) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 2214830105) (lf 123154966773776) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 860288693293219852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 7231862344203410636812) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3260747) (lf 1044943972986585158) (lf 11476885643)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190345) (lf 860285396771553322) (lf 15101190345) (lf 15101190345)) (node (lf 16175194343) (lf 7231871355800711905300) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 109964048269376) (lf 65424767508503) (lf 65424767508503)) (node (lf 794697) (lf 1044943972181205062) (lf 794697) (lf 794697)) (node (lf 66528306077753) (lf 7453250307880231714852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 15033983072) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9150548936441364922432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 945847188998209574) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 1044936276405190712) (lf 7231862348606289805445)) (node (lf 15100813465) (lf 7084252369413516525592) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 738671709124853780) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 7305739392490930634764) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321394720901) (lf 3473755) (lf 1062970466124005468) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 9150404801462079504412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718232147) (lf 1004410480989077554) (lf 7718232147) (lf 7718232147)) (node (lf 1657395039200706664) (lf 7748434233061047418900) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537345173) (lf 878287699444989976) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 138551887888456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 122609640308818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 8560118002699601379364) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1116999922857476160) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1008926169741606988) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 7231952413996934955016) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8560172049193664806954) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 945859283626115132) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 131951596797976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233316286277107722) (lf 909808494965243924) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 7748515293456293724172) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3211625) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 761925) (lf 1062954527768805432) (lf 761925) (lf 761925)) (node (lf 7986896947) (lf 7748479269057321205780) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 1116976278525206552) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 123159932829786) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 7231754255613330292744) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658419804) (lf 882795694703280164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 1080977173353726030) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559293) (lf 105012488036360) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 8117450172732132589576) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 7305793456577180106802) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1062947376379822130) (lf 1335431)) (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 990896930509520904) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 6051198665889813790732) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3260741) (lf 8707854102468317904964) (lf 1138699)) (node (lf 1908903) (lf 927825091357147160) (lf 1908903) (lf 1908903)) (node (lf 12249052438445024641036) (lf 945846088077295652) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957302051044) (lf 8707908114877520871436) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187981) (lf 3187075) (lf 1187981) (lf 1187981)) (node (lf 12416491669) (lf 123157516910646) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553853078) (lf 1062957277017636932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 8560235087493820203028) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 13087801408) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399583387) (lf 9150449853951027707962) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155868) (lf 666607519426314248) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056863) (lf 8560136018197622521894) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 8707755016679445807160) (lf 2483200005)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 891817738975625228) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 8707601870102859120652) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3490125) (lf 945866980207509578) (lf 1155085)) (node (lf 102816082649227) (lf 10469605404) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 882798991828877354) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 8560036929110215540756) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 119859653066816) (lf 65424633159703) (lf 65424633159703)) (node (lf 598041) (lf 108859436556358) (lf 598041) (lf 598041)) (node (lf 136905775456441) (lf 7453286336677250744356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 16912769148) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465884) (lf 9298276011418640646208) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15101304993) (lf 7231889363602151653384) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 1062940779310055462) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 7748515319844572790844) (lf 2617319431)) (node (lf 8265006124671490523280) (lf 9150287705672744402968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 128106595147913) (lf 801722101760671764) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 8707691942095406694412) (lf 16712016073) (lf 16712016073))) (node (node (lf 85771571798154) (lf 3375457) (lf 85771571798154) (lf 85771571798154)) (node (lf 11745419407) (lf 864776895462899740) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1044940128856637490) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974511) (lf 6936804515414115024916) (lf 1974511) (lf 1974511))) (node (node (lf 1237015) (lf 878301993096364056) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 16107044940) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 120954064461916) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 7305757420083579682852) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 981894683016511560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 1117024657037197388) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 7748542331546732412970) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 8707908141265799938108) (lf 40133852274697)) (node (lf 1876133) (lf 9297942723055982067736) (lf 1876133) (lf 1876133)) (node (lf 129206509461643) (lf 1044940126843371540) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 882782500563746828) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3195245) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920815357227327522) (lf 9298275991627431346204) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 565269) (lf 882808887433527356) (lf 565269) (lf 565269)) (node (lf 16577880243) (lf 846758101591228436) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 10469531676) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 8117197971152999383048) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 909817292467552292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 860264503768612872) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 8117459179931387346952) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8560172053591711318066) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p35031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f221cc405087110d62028434886f101421b4485880e1212243c407090d138e20484e28a3316d428c451b8b6a146a1fcc3df07f117062d885c08adf16cc2b7456b8b6615aa2b4c5b30ad115b62d9856ca3c710148f151e186f247828d0c26d234144962da9124a2670f8c89951db809e4402416c91b105920f641e821a9f6f476c76184ff1f5d21d648d887480db01b411a4ebd9d7a3eda314c6310c521d128f2c06900ea11a28f1c0750c6610f207cc0f901ea00b28f0c3e30e4205cc1aa51df89d2140427e8f02a3bb1d742cc879289c3102427051db8a0213f475b4ebda3b63af42848fa6a3b713d42788eb6a3b308ec1d991d78362078a8eac50909ea425a474c23d11d2078c41cc8971071474e3af83a88833012420c51d18a8214e42938aa6a39f0f8c0b98350a39b37ac6c081d71b353a4e24584991d25472e78584eb213547263d587b30f1d138638284e0a387470c5654fb79d863edc2798faea38f095c0d344e1828e13828e2c1b309aa15528e1cb4507662cca8e0c5b104ae1f7c2e043ab87c20eaa8dfc21d044e068a8dec2570b81218633380a30b9e0aec479888910c1106e02a841aa37704f427151b9861e00b415f81c5075918b6318862d0f850c061338300a36f092c0d151b5881204f427051b38ebe0eaa35ac7dd0d6946c63f083f8a35f102427051ad8c32018432191ab810e46a647c880f91ba203a889c3df04aa0f341fc4863a226218a8d3c0e705b1200e30f86f70676173c145880311e50eb61f083aca34b0f843af83aca34706f410451a18d0202ec166519f8bea190a361c6c30d7e17b2763c26501460af274ec469095e10f2748c549178d3a3629a852f0a662f3a73cc1930316388a73ace751d1a39e42458e9c9d1b39d474684891cf93a362478e759d223a3424a8e749b7b36f40c58ec6a33b1ecc3d4874aa3371f243bc519982ea147284fc491091a427a477c21d044e0692450c26501520af242fc8dd1141217610e8227035520ae46e882a90ab125424b8d8290430f7c3f6825d07f11c5e12387d50b521abc1ee80e7071e237c471892f122220ec431892d1042243c8cb82d90216043436986d5056a186c02f80a30062199c2f882bd10be217446e89190ffa23bc42a800f0b9e0a2c0b4871704361e9c0d7874f0759465e35783dd01ce0b5a8cac5a90faa16ea8c9c5f9232300d4872518f8bf21dcc34a518d8bfa199c13280a3228a0aec42d8846a31745cc3ed87c28e83064c0c58ee08e7f1cfc3a087c2a31302a415d486b923e21aa8c3cb5d0d1a2e020d6c1ad0c0217f485341ad9eea17e47bb41a98352087c0d6434387b60d0a8c2c80b113545761eb915ca30700dc2075181925e218a8bfc5a90b7607848bec8e11063249c418517b84aa45e60ba81aaa2ef1b548bad113118545ce3ad87590bd9038e33c86c681bf037c00980e2a2e302c4242516f842a042a8b6c75d0b321e528b5c1b30ab145a635786d4a2cf02c424351658c0a458e33a869ea2c316a4124915d0b76457e44988e591ce23928aec24907e1456e0259117005945660b9825506e206aa35ac6b50f85105e2d983e10ed21f0a106c053082d082e105821d041909e62fb8278a2af18840318424a2ab43948a9c08522a32124405c9211015453e08f80dca29b07342a6876b0b491d363af87c28e931d343d58748a29717148a4c9011095451e3b8849b0d294516130803b04f5450e3328690a283011408b80dca27f199c348513d8ee6171289dc24b034d44e62078695226f2274480c91912011ffe45087ff226b213c87251338e5605fc1aa5131908e4392458c8b1123e2262897c1d901a144b6458891f108d09de01e82650c0609da895c19d032e08d2894c5e90baa106a893c60104f54496395817f0a39448e4268829920e20a2409c8b1123e204a890c04f082d44763ae856a8d2f02bc06c4693880e44722e2c6970b8a1a4a88fc665091e1a5288ec6810176121288dceff06363bba88cc3151db9445e09c813704691e662db86c50969105620184148f2f1e5c3d4879890b305cc1b781a29007200c42c48ab91ba22aa88ac7a70daa24b4889c92f1211229648f88b08fe71fcc4525111914a247c47a485b923e216a887c60b0835443645586430ffe23e2885c8a7116544260ba823491ef1864211486f8c1e43fa3fbc7f711ed1fee3fd886e914f1fdc45351078806106287fc4030835182601b8035006200bc3048e3721fe38f2882c8b1123e23f2881c7c90da9440630390ff8806118420b48b98ffe22e2304c6091c6e181c71e4853923e214a436c86d21fb246442e50fb8c36190a304c6090c1e39ea87cc8e321ef244441046a582f205f401646a18d4a174c35050f582f605dc01650f382e205bc016480781ce04321f7c3d707dd201635787d50b56039c12385bb11be238c403880511a6208448785590216124c36942e384d60b8c16350f18a7614e42918aa8a1df139427b9032a1db087c1138208a1d743ac81a848d208543ae2488497206143a612581730355439e8739047093240c2873c493091a40e282ec49920b941ee8738e6f092e41ea873c499092a39aa872c26104ed438e3d887a9037a0eaa870c06d00e208d286fc37502e606a286ec04f0835436e27384f71e39387e86d90dd006200d470f50dda1b6361c01d8d6ca1b700cc01c803f1add) (ReplayFast.packedGroup 6 0x5140a08234a57b1a345c352bb94f61a3453b52b988c649e295bc1bd078a080a95ac3e1037a08d2959c1bd07594ac6127837b23614abe14682e4a55b02bc9555281a502103a955c677059520161e48804a3ef09248fb52a9837a46ca953c245232e1f5c8c092a591160fc2951c2390f92031c932525d91d649728b7c239104620dc8b7523f81d208e491f92a1a1f2042a930d26102154a7e02f828aa53b19fc1665289a512078a94dc04701394a660bb8350918f231c471529782fe147a94ac1750a3d4a4e20484070ad14a4641d88caa51f05b438c916aa51b01e4086528ba35a0432944c83711054a1e43f8864a42306c43aa921103c94a160ba91468aaf06cc2ab52838fee173a940c64324ff1fdc44d527d81760b2a93dc04f221d49e60248414a4ef18bc21d5275837e165c104527385e61a82921d243094949c60a581e0a4df0a8c1fc526da3f24572935c3ef03ca49a641b8892a4cf03a408552658d1a491291dc1b12475498e0dc81bb005948ee1db923aa4c343dc41f525fa2ea1292462c8d51189497648486d2a4b70e1c41051a58fda1702402c1bd23491d5e0db87571009496639187c2a4af11b492ac6b30949494e37f87c2a4a31acc16b524f8c8649363fb8848a4971d9c1d652498eba16543ca52478fe244c2922c0e70d5e4582905c3b92415490e8d6810aa483039c085523f8b1648f63e585baa43f0ee490f523b8eaa0e6a91cc677059144262da9108a46f1f341f7877b246b245c446523382aa053c01652318492457a917c04f082948b610a9214a45721444515229a32e489e8c0881ca44b08b40d152238eae11b42ac522181da129a90fc23b0b16457a90ec7690add486e2d3856ca3eb1ab48fa521981ce485290bc04b01b548561f791f90215484e469882ea4231dec41cc839125546260f291890215483e0b98356a2df45bc0f2520d8c16104a905c7cd07dd48260df856ca40f1ab425252058c6610ea901c1b30afe48063a98558a3ff17f43ced1e70daf452434a46d18dae1e7436851fd847647ee3eb83eea3f3208c44951f78fb20fba8afc7d907de457c2dd51f581d212928f9d0f7021947c648786d4a2fb07948be85baa3df1d742b651ed912a24528e5c5bb238b23944894825904a236a8dcd155021946b6461881ca34f1acc16c5189a1ee20d2479c91711e5460e11681aaa2ff01940338234a2d7086c478516182161b4c8aac8251229451e214851e92231d4c488513981d20432893c7790bf21dea38bc3e10e2d446613791b8a13f17fc898486184ca218249cc3fb227120162ba88049007098c4014937889646b249ac23d22fd24ce01a91549263477c8e5492f8b564712493c5f9228d24961eb91609243124c84f46b58eb61ad248fc3dd234d246e1fd9182923319bc8c449118b5645aa47bc3fd11ed239e01f912691bb1804872427984c209e246cc32122310bf613382fc84e7098413943f187ae0fc216bc3dd05ad0af613282bc8577099415d447987fe11e244bc245100d16ee2d485ba883f0ff420f442587fa10921a2c3db06890a2e131828a8513098c144428784c60a1a16cc3dd05b111d61ff847486830f6c1a0427584c209d215cc26505710c0e133830285ff099c17f43ed87ae0fb21f5c3d707d50fa61eb83e8881f0fec207442187fa1082211c3fd0845109e1fe84268aab16ac2aa45598b561562252c5af0949154e2d585529077225c41d4895912e2252442c8971109209644b88248437239c10d483791ce20da45fc8e7117d232647388c89113239c46c482391ce208a007c889001d214644488509037222440d4811911220423fec8dd0ff9234646e88d09033237440c490f9222243a463c911118d219e4888866915f246c4574135924e04d248bc9271249235649388d4917b249c45e487f924e21fa475c92f11d52006497880091a724bc46948c3925e230a43ec92f10f921ce4978872920f241c48b48cf920e233a443c907110d21ee483887a916b246445a48179232205a43cc92110f1211648f88448fe3247c3f847a7926a1e9a496c9390f4d23ce49887a691e324dc3d348ed92661e9a475c92d0f4d173e47685ce908b23ac2e7484391e6173a420c8f10b9d086e421821a907f210410d483b908a086a413c83f0435200641d821a826b209c09a400f9002003a3fec7fd001d1fe63fc800e8feb1fd400747f18fe2003a13dc2610bf209ea8f5c05321fd0e661ec839887370f641cd45578b56155a253c5af094d11ce1ff847288ef0ffc23b447187fe11c286dc4ff21b5443e201910ea3a70f848e944198806106288ec5b3223946c61ef91b0a37b16c48de50dd8806437220dc403083546662da9198a3670f848d951bb881246ea889c37d222547a61239194a2bb1f648ae48a18cde22828b3c40722cd479e2fe9144a2e3101c8b8515787fa455a894c04f22510836201820ca243100c89042e587ca0b9225ac5b709690b1e13682c6859709b416542c984da0b222b3c5b30acd104e20184128907101c2414481880e12021a9c3e306a50d5e1f1835686b30f8c1ac44dd881213721d7c3e1075d0ea61f083a8874f0f841d3429784d60a5a166c26d05990b8e05982e289bf102426f443b880a10ea290c5b50a41147e2da851e8a3b16d428e435187c60d421aac3e306a90c3e137830e859f09b4167443d880a)) (q (ReplayFast.packedGroup 6 0x307c9ba8bfea6f3010c1fd938304ce4de44215383a69a0f8c1f286130c320a5c0348c14a703122c021934d21ca213c42f840f08864dfe14e8c14a6fb0a74604537ba6ee0a746035377a69a4ddc6858c97267e34e29bcc85104f14cfe2288043269a0f941ef90e5109e2124407885f0fee246c24c8c3f26f21b2499f537987c60f9432086470c260a5c02c8541010d4dde9b08c93194e4d7c9bb8c9aa6bf00dc30c844b00c2122c20788991146226c3f9881126bd4dde01b8619089601841fe826726d2322c333937311f2210432186f10df632749bb840f1132228c3f98811084a14d4043537787c60f9424a8499194230c49bac55b0162138c243801d0bb60a5a9b9c0370c32112c03088ab101e4dc62128529010d4db601b844b109e217c48d849909164db29b0c6190896018401a936104f14dbe01a8619089601841f283df1146226c40887f7010a190408086c905e94db630c844b00c2211c42788490fe6203c3fb88f7010e0214320823f01d21b2c921536b806a211c13c536987c20f949b3c68101760b3a9b2c3e107ca0b1a9b0c847109e21243f9880f26bf1fdc212808719bb14d4321441b98b24d341f083e307ca106c2e885ef0ba6175430786070c160a5c02c801b003a01a4167830f26be4d9421f8cdd1a7a35946728ca91ad233341fe861904ce00d433390e5108e1fcc42284250df6142c8d78d5299bb10fc1f083e3061e0f94167936119b2323466f8cb719c20ff430c8261006a199c87288470fe6211421286f319b94d8621f822f0f7a099c37a851f235e4d9c9b084e91a594d8639a83e107ca0b3c30c935b0c86322c9b088f4a6cf13a46a653618c320ff49b0536598b2106c1f283e30ba20a5c9b1c01108294d863f9884511ee19bc33384a3090a351a9afcc29184e30546118c071812302c33383fd0c32098437a8845108e09d2941d2830c854d763338844a6b7112430c864311f64d664289357806a09e29aac66f08e94d4e5528bb197622e6a9a8c01521fd4a962ed8484a49f21cc9524bb186ba0d845d85247852e004487f441b8836316266dc5f7249e09e2662d151010d318645387f4942f285c1af8a1898b7128c08086c90995106e9a6822f07c20f8c3de83e5083643fc20980110026005401780530092013c14b85db0bba184c32782cf19b61214251851f235e316c61684eb1889316e3de822f0a3e46bc1f083e3061e4d441fe8cc518fe300c62a8c5b18c231e42fb806104c2028c0999246998b0ff48d78cc501464d4c9aa8c06998b46bc2758cc4a6ab0ff421f80a304e64d4c4238c1b0fe6143420f535198e213ac6964cdb87c20f8c187822f0f7a4d4466d83ff014a4d5c9aa93531a6a330464b8cd90bee099433790e50a3e211c8d788450df634b29aac3ff07c20f8c187822f0f7a301c6048c231816098433785f70a3e43948d7884726aa306a9abc3ff07c20f8c187822f0f7a31fc62a8c5b18c217dc130866f0a3e43948d7884718f24d5637d8844a6a701841f083e3061e10fc9a98c8b191a099409587f103162024043535380c20f841f1830f04c24d4c3f987f1084a04b40958cdd8a1646bc66e5353908e4b8266dcc751a52330c60c8c9b19b60ff413280a300c204ac9a792e0a6a331246168c3f186a310c5ff8c3118660ff4133812b00c202a413c934f8ffa213a9a6c3e307ca4d2e3198075052d4d269a4873b0e7235929a4ccf50e6a33e29a3c6590e854d161f183e50902120c9a1c5db00360a5a8b3c67522cd4d061f283df0dd24cfe08f82f4a67b2144872533b8d224ce6482933790a209d299ad26903c54cce0c98086a6631bb426353098c0e47aa659c0a51963213c40c80d0995b12a43494c5999624c2462c8cb323d632b2997c619083d32ce9848c590baa46d49978cad995a13f4659532f845e1ef4029841508ae147a996c55b22cd4cae035843aa65302a43378476a64f029406853258dc61a82991c46308314c861db8b26a63f2134483870ca63b1184209531b8c0e104a98cc3e107c64c5e0a38705061d4c5633a869c996332c42748cb2a6272404347531184e64c3e97f80cca61b000c00282bd10da0c0a985c6ed05e94bf61f083e525f94c262808cb2a60f2d141ae8b22a4730f841f29238a60b028c068530387224c063338ec6a5ff205c42552fd815e0b1a97dc44b0c32018421252f9813606aa97bc4430c32467a97ac3e507be0bd2979c62708754bc6158874aa5df1ec43de874aa5db048404e52eb8f621ef43a352e988ca181c20c52e78d5e1b4a972c3d90eaa23aa971c873111548563eb82452429494e38192528ef71d543bd52e1807e09ca96fc25702ea17043d5851ea51b18dc9468468a4ab03b492a52dd806a180496dc08725b3454487252d783921da42b540f18fca1d1a077c0ef01e200b296ac7e5259d47e68fc83f0a5a706c4968c75507314b3e12885c0a59b091c93352118b260edc90850f5a1ea00b41838354a5971ab436952c9921e20d28adc0af04da456a8c3d18716f93a461b08165068b1c4c1a24e8d9d1a415439c90d89d1b1cd439d905895333a345578a990a622a9a746ce8d1d222fa2963cb7f16a2152453a52c38a7214dc54e52c1a586151496052c582fe1482961d2c31792151c54b52c38a5a14bc54e52c18a8614ac55450c38372080a846ce751242423424c90c2a57f) (q (ReplayFast.packedGroup 6 0xa1624586650d290a0e034826307c20f94142828310861fc4331809f059d4ece1988368a763062c043491d912a24729d2c7d307e132761dc8b3498f3156c24142a1854231e464e8ca8a7270054011914e993b0a8498c8c79193a13c46494d538dc61a7a63ccd5306324c6463c93931a2531e628484f118f1354e18c93191a46321c2798d52a73b214c14442a18542180c3008d2285430a849d284ff27394ebe00d80dca75b073406f53ab802a008c06d539da6324e729d4c023002a037269ac6051a694e9615093192747344c63584f51a454e2602f818901010a86150931926ea1bc42f18313062e4e8468d8c3b1a26348c6758cfd2712100465e8275108e213c426884b101e241c48082b1182200d49d28cfd1a460f941ef82f50d921b8c9d18d1ea74b01a402f885307c20f8c0808081274a4ea41ae8363162a0ed438653a980d2098c1f083e307be2c5c59393a7850a0adc42253a580d20f941ef828706ba2c129d1c7730cce1a3a622cc4509e231429d0d31927414d162ea9344a7130f841f29388a74313f42738d52a73f01a414082b2a72b1bb4330534980be021a150d39500864d24189827910921fdc034861b0c6e11341505349a72a4c649a4939d98f213c4643539b850201e41595349a72a14249a45399802a0074976534989e64d229cac27500d2186c42487f718764e5431f86c9272f047c97a53959a464c64689873719d60c4c9c9c4f518d54e463338926a71f4524348538d889633629c5c691267b4cf4482538782024bd29c2c085235219029b4c73b0c85350e3338665198e4da46a1538391ea19029c0cc3326d2310a9b8c6190c814d368a892e0a5bb064c96e522b86ba289a62cd0e52456103a034cc59053e01a25d7c043006e301a5c9cb9306c22eba9a4d3191aa54d0e095812d191b323498c8c9c9a7b028c0528cbd26d2343a69ac6e10cc101a662c829900d134c601b88a3113620443fb808706c2467a685c36106c62c5a678c5db0d4530561649343058d106e4078cd880d3106c034841f883e17dc2fa8c92883f346c3018ca280d3106c62c841f26be01a468d8cf11829209e43a882699e30a6c62c4c1599ea010c9a68d3521ca213c42f829d18460184222846f081e31fc1f083df182a35646b284f11a9a4c64192878d03fe0f4a60ac49726823122420c5db0d391ffe228919e80d3316420d935f083e34f43ff804321ca21243fb80690a12140c278829b08a24d341f183e51082184c30c829718e234c4696801100b2007496e931903060c940ff815c90831144150d349233d01a620f935f0086439442487f7269a0f8c1f29383108201a415082970ba2176c60a86c90d3d305631f86410e6e110c6784841a69a305460f829b10811ffe62c841b0ffe4dc487247ff98b24d3420d8d0b0c3221243fb87ff0c7e190439b844b19d60a8460847ff90921fdc62c934d0836342c30c83e307ca1b243ff8643089630440349377052d1ffe3ff8c58a6ff1fdc31f4d3d98b2106c9a6937f1a794cde99b88fa9a7b34f420d8d22a6f304cc3f85371806a4e1269ecc59269a4dc469e53778ba2176c34f537198b2106c9af861900864394427880f108e1fcc9b8829d18514dd61f083e326e704ec187537180c24dc29b7d2e710c6247a9afd35f19254cfe99f8c54a6db19d48b8535f89fa32a29a2c5e30d454cfe2848ca8a5ef0e0c9774c1f8086307c8724cd980c2021a420cc290e6e3032237c03f03124b6a20fc41f269a11bc6858d1b1926186414e8c11089600d487288490fee190c3ffc737053633aa237c41f269a336437a87ff08de325c69c933f269a34e49c0937926ea199c9b48cc088df1ffc4208ca7008611bc61382a119ee439439b8c1f90921fdc97b446f8086110c30c86f504ce0fec030936b26de1fcc422840f0846140c27884a308de35746a88d470ab64d12420c7ff0dea307c14e8c070c32099c1fd935f19364da4645866726e621023ffd34d0ffd336620f8cd919be4c642788d4c99b34d349b68cd9263213c4696536da7164c649b684f11aa14db698c8c1f213f13c464e4c1f80860984221861907f6439484f884f1092217c3fb840f25ee190438484d78d12211220fd34d26ee35949c3841f00d2348c69e8c29195235a401b936d21c9107e9c58d2307c20f8c1f282970bba0c3c09d9319269a135c20f8d2d09e631c226bcd5109e6320a20fc3e107c60f9414b85dd061e04ec01186130bb64c6420f8c9d09e6315220fc3fb04c2010c13c8847109e21249b687f310be1fdc9c0840f0c824dd43448485183e211425184d7083d4e2e9a68cd319b23234670804304f24db414e8c0aa70f4d349bfd37f1a16112c9c2537fa69a110c228937ea6ef4d349bb8d1b0fff34d46518d6100860a746118445270e312424c87fea70f4d3469a844500864e1c6a1848b0fff1ffc48d5389815e0b3a9c3d34d1a6a1114030804307c60f949c490e50022211c14b87f3270d4e26058934d1a6a111403080430536439467a884f101e217c0428087123604040c4849501b631fc0fe8d58a70f176c309917126fb128c211537b814603329bbd37726f64df49c2c29d18214df69be829d184d4df69c0937526d24e14333937ca70b4e049ba93790de21bec60f5375853a306260fc043269a0f8c1f2829d182a306c22190e5109e217c20784950932) (ReplayFast.packedGroup 6 0x159c0e191aea9c716245ef54e18b2a15b2a6fcab707722c927b6c45108963db2a6ec17d052d536e30c8cdaa9b3445c0c054d7806a5012a6ad0e71cbe39542458e58a9a72d8c3ba877320a5534670c8e0909263602a67cb0506c6298aa66c1c90382138aa65c03526ae112c0309152a99305fc1ab539da73a211aa63c0350076360aa62ce9f1b06112c74354c39c32428c22290b499bb33748ab4c5980863162989d3131095530687c8106a7e718849f954bfa18a3a7c24690a291ab235444654bda57e138aa5dc03b226a4deaa5cc03b226a000aa5bd4b71c0611046fd54b7889e112484354b5a25a11da0f4c39d0651079e0f3820f03d152ce3da87ad0f2152c62b785a0a95f0e741e94f7da0aa378422890389c7f3dd471f848d1ef952b60e483aea957017c8c24e918fa609047484a9b8a862a6a5e8c5450a8e2f42961c53b25853d3e7a68f4f1b4552a6245891aa94f215c4559156a94b52946d384411b515296224844f1ed9528e24984a4a94312bc03a8438a90b004ca4252e396aa0d8c59b4e919d224b8c1f64f4f888a3d3aa4fc35f14c952763d687b90caa1d12a4dc7f3084952660198da6a92f1a345a354958402037aa49c44b08a2421aa48d1a90109034e1468356819f0a349fc400381a6000c067548f8626080a8c2c0372309117e22f806b27e146160428f6fa30a246a733ce670916398a71cce391ede124c71b4e398932122c71c548d891a39baa45c0af01b952265b1948796560ed459c548580360272a41d0a7219212347515481806e114402f93db28820212a3fc24d040551b60358438a7ef4fdc20754658256514a5f4c03517d14a062fa9280a67717f499d47fb8df61fea49cc5fb127149fe051927ea84f00f4a13536f8d5e4dba60fc5f5183d48661229218a3a3188ca364aafa3a22aba9fac24728c91d361f0874ca4af186c9fa42858bf60a12911c0ed24ad06de0db9222a4830914920515f848e457a497c57b125d51ee301947aa1e305ec87853f982e64fe2986c04326194b4e1db92d2a5630f2c958520b8476482a93ac25124e951f612b91789233099448c48e784c2239a889c7e1222551ee021840ea85f17d4a1754798146199c15d54778ab6121a94bc72b252d51d631186250f8551ce3898342918f16ec46384a6823b008c00a811d03f2036aa38c073086d51be113821f040951b633886050bd951ae3158438a8d31f043dc85b502fa147c96cc06f046943c614983568513186c14442fd80d233d46638cdf07220cc417e4be9a5b202024b7c26b080a18cc8b9496d92da25bc2f64a13847609141208a12955f43c455790f10a522fa2a33c6bd0bd9519607392a123d124963ec8924a8c703a435684a6a34b09748d254618172158c243545f815e0b32a2ec7ad0f6a1e3aa2dc7db0e85516612783f8a8af0e140d3545589be17549a854538dea0c02a28c53b0a522f1aa27cbc90a462f3a1b8c371034d513627f85011a4d512e455884ea89301544375447908a44c2a22c1fb242d510e01f90e4a883214c404543f815e0b2aa1ec811115950ee01a805f25b50bb617680dca6bb09942f8935ca8731ba4350527f83ba03428cfd27f233d4a062269280a86f017c499543585ea0a6c1725433914a4f3aa18c1cd0b3d50be228891a9a631144698542d8c361902a15c677059950a609084c8a84f1234a12c44d081d5056307805528294a463fa88a727b1075694884a48197125c01e81d5020a032a68bc5b31a2d15462a8854f22d5508e2fb9144a8430e44450541f80c61884211541d89920bcc26347f98ff222d49e74cf18ba233c2a0dc60b23d550661f983d2a82f1dac2d0541588ae441aa09c3d10f2150461aa835706120a542f6525181da4942a07c1fd01bd50363eb86ad048a502e8f883f0a8131f548f491c50da947c68f88890a80f48d43bc5405a5b2022a2d9c5b50b66500e09e84dea80319d4240526b8fbe166c967522d8b26031c11c87c9077248b493553ff8ed207241d6520580ea48129fec3c723654fee3f1874a8e9b1f743a653f986ea0d5a9fbd27f0c814fd622685f526d14fce0318288a7e3189c21c5135903244d29f7c39d23414f86024805309d64f829f6c75d0acd4fae33b869ea7d31ba434f53e78cea12129f2c681090d4f8e92690e4a79b21448f34411809e012402a8053005e004c30584110c0e13ac9e64c5b8cca124c9e78c5b27bf029424980cca79b4f349ef93e189d2367a9efc5d30bde4f7c9f084e91d623c6c24290e50946211c3f993d909523c4a9f0d3e109d23cb29f0d3e109d23ac29f0c4930cca02948728847109e212c452881912024f3c0668c5b98b61a429efc4e91c5d4f761c7830ea7b7186c02f8288a79f029433293cea7b31864225806108454f5e3af8790a7ab186c94f53d38c32112c32153d1897e10e29e7c49308e923de22588f6a79b13ac2748f2aa797126420753c9817202ec1d652c58e564b129e1c5d30ba212a421c801b09094c3601d80351aed1fee09983032786439217ec7fb0b8e09d4423885b10d60bf23fdc2ff261a1fec4268272a78f156c8dd42fd85fe0bf42e6800b05794f063ec85baa7734ee49e053c58c021bd48728301278721ac42353c198d6140469153bf891631329ded20b2777200444553b989fe13f464353b7847649aa9dac11f01bd210e301804321c9)))) (q (q (ReplayFast.packedGroup 6 0x29561b18a54a4e349c45e852c78c761b52938c2f305d21eb43dc825b097e554cabe859524e24b0ca758bc995522a5e54b85410a522f22961c7b90c5654a4ac152718f821efca5e49d7a5c629aa4b1c96313ad471630194aa97a34b0c9634bcf84fe1a7a5d3c7d707e12bf62468aad8c063162542c35f06c62a124b1d59106c6258a1a0c71306812a6e45e890a950f47143684a5982760572036c12102460bcc17486710d3e09fc302806d07022964159406d85d20bcc338869f2a0a12ec25f949d00da0bbc5434a99888a3a12543cbcf25862a3a1aac23724e101b617982e90ce20d540908a870d3e0f4412687b50f5a17442eb85d904fe181419682b30f260c940a981ef2a8a0d240364a8786aa2e9c17982e90ce20e0c1c0869f07a21eb43dc85d52a0a12ec25791dd29d62a621aacbd10242048c5d382f305d20bbc338869f04fe527430282b306aa296652481aa86ab19c434f950509761a1435387b915b22bf43e98a8706aa2ab452c8891121e151c3698a9a94b31f4c1f883ef06c6569c52c4aad8fa62df43698915112a0fc41f783632b4e2972543c6850ce21a7ca8284bb15fa2a1c5564bd1974e0bcc17482ef06b60e0c1c08aad95b219c434286a70d3e541425d8afd0fa60fc4448890f0da62ab42a38a9a955b2f445564afd95b21a9c3dc8afd2b515046a088ac6ab5b186c66d5549a3da47eaa71c3b3166150461d98b2ea7830db4aa49410950f0d8c1af8a8695fb224448793c12b5a1f6436994e315f956a656c95a906b656bc1aa91c323ee47ec5f855afa60e29e29e0c8931122239448793c12b5b2fc4ad5c7d70da556a61f887d71705569e1d98a6694b329642a18a5cab4b151c54a4a879506150c5434ba785e60ba4338869f097e54125d2c405080611a256cd587048208ec52e4ad795ae0ed41dc8ad895af2e941d98afa94bf2b5c1ae8a5e95ff0c3c19549d793ae25e256dcaff076a0ee456d4aff95fe0ecc5d355978f72565a8d1c5712345568e3d685c10b2a42328bec227045a02f4879508d8cf212ac2404e75848e45f2490ce75211a248424d849721215686a479048a2fb031c2c4917cab3f018c145559d8d1a1deaacdc21f0b81408e810902b0916408a510c241046e2882038c9170eed01b63e087bf00e201b414b54c1a98216ea0a3c14709c556662ca878e949305cc0384a4382ae46da51fc14906512876022809c942f287450b836306c228fa50eca49143a0d7452148c78f96231a03bc43300ed565e2579294979f15045e75595843e0d5a290c7b50f721482ac9c44326e1295652b835f14a956464b1835f12bd275e4eb835d1399523e0de948f0755563e3eb83ec977b17842f386c6973b2b845ce83b71779563609e815cab1712347844bb98fa21f4c5dc55898bfa11ba038c0712ad5561e124823d0486295a87ad0f121e95616ac2844d08a63792ac2d063089e37aa54bca970a4e2a72554c53f0a7a149455455838c5610d2abec25b0b8154162e8957ca58354145514a99a5822a62ac0ca8f046e2b8274ece9d0c5611a2aa0c6052a8155fe3e087b50f7e1eb4a3a95412afb174c363557b8bd646ba5d1c1b303622e8aabcc5fb230955362ef954caad71f043da87bf0f5a55aaabbc679090948d611d9234aaeb02b40558234aae7013c06c55718022004c07f556f80de10e233dc67b059555b605b8234aad718b414b5557a1e6555c01646b789821adc35c87b9070254ca1aac30527fa089c1aa40e18022006c0704bcf8a7614fc5e7556980960384ab3c02302b9559600d8438aac706cc10d49c98cf60b224b1c96306c22722ab0c53b0a6e29aaaafd2232abb232444954a18c565282aadc01f087155661c081a8aaaf05440d1555581ce2c2aaa9c5dd0bc61b1aaa8cb3b167211b459f554f91060e62a88d51114f214ec5bf554d8bca1b1a438c80f10e1552e0de83c5060a0eaaaa4c26b04de0d4aa09c7b50f5a504aaa3d2e50eaa0edc4918778aa8b1f043df81ef02b603bc11a55438b224b4c1db81b1251155063118660a8cf19c434f5153806a454c9ab46c18d82519aa9fc30d0755523656483b9170941ce2928a70a0cb41cca4690649e433c842738f08aa7b0d74592553b870603c2a9cd5192a6f2d342938b54a46b163c3e7870b0d1a0ee43bf923507d954d6a9a8b550a7e29e2a9ac5410a7a29aaa99d29528da51f2a95c36d051a54aaa98c28d06ee5322a97c04b02b954b61c687ad0f725482a95c30906a554a628e851902fa10e2a93cb3706ba2c62a92c409080a1462983cd0b260d548e13784090e0a17b2a90c65f0e95547e02d8084936f26d44db85ecaa3b0c241aa551baa362dfc2958b72aa37150c2988b6eaa33149429e8b72aa2f3de42228f72aa2b146453855138b1216eaa88c5410a7229d2a87c70b0ef1543607f8234aa1708f451055098b02160c5b154eb8a3e53ac28c550781660b2aa82cbc117b715245ed48c5918a488a290c56f044e1482a81c75303661de441c81e2aa030ee456341e78296079aa4ec383293948262cc9208a9ff031c55e54fd8046007407f54fba4462d3aa7cc30522650d660bf8358a9ef165c70a54f58f5a1ee43a154f396fe0d8458f48e991d216eaa78c06125f650f404254efa94e4fca5e8cbd1179a15245f854ed86da0cb2a75c17909c553a618293fca9cf0594a3954e58ada) (ReplayFast.packedGroup 6 0x190c47a885310d60a2c0048300abfb099405187f080ab0154afe56758a1a4beab39c48b155959c60579140acdf02bcb36c1fb023e485a62cc603089e31629adc5f726b54e769ce90e48aaf15ec2ab566b8e3e1462b34c5952239070e0e381c2ac770114b1d5667816a1212b32c1752cc7092c0d25661a266051c892565f83921da41d5565d871609541fc492b925622541f7565b8e3e451ab2cc1ef02b9595e2808c808387070c0164c7d89f231f2b2ac4fd09f213a468c855b1a2949a63ed83850e8d0fb693483ecaca7011cac65651845215ba90ec1c924391d863b087650bd9559e00995668e47189439185ecac9f0bcc06f4c17a65e305a602c501180931f62808c7c916300f423988b1081d593636e87c28cdf16bc2d580a90cde11e2657cced053632bab25c7e32c931c7c3a15647803a0572b22c4590829590e33386d6ac8302c402580dcac7f02c406e44738b5e16ac239563d83fa485ab1dc0b1005958e62d785ab0cca11c2997c5af0b5a4cbab1bc2a7195511ce0528472ac6b04f401656338fe64beab18c061084106d61588d66814f216c05382bd036a1fc2b17c55f09c6137c3919294ac5b199423b562b80620212b14d359115934c630d805f113234c4429929eabdf03b4af7562787c61c843e153e581764f92b12c0752c49588e1e887968ca3194432485ecaa2f005c01280dca1c3438414b4dbf9fa63f5c2258dbe820f065410b81069edb588c7b69516ac4b18cc21c56239b56369c2218da8a9df1c9c28f529d87424a72944c50d29dd48ee0d892892475588638086fd0f85587e24b942eac3b054c0ad80f8a34f03b48d3561b8c0a1982b0cc831111a0fa2b0bc71d0e3617b2b0ac7d7112e45548b456138fce0dfc32951f9848a47e21bcc379241d58462b88924ac1f19649fd4813a7be204c9e751f9a3f20432329c3cb28b1192e3258652ac1b1ecca2d560b88fa12d2329c65322e551fe126947f0f1a0812045c51300e610ea044c71f0a3d00060458001011158263039106ac0b176c2f19604ac0f17442ea952929d65816271801d0871580e21a95832c0318bc3e148ef91de0812affc60b220d57f63079106abf71f942e0414f82aa053c1f280f9046a06ec91955f984d60b92afbd1a105c9578614d95e0abeb0914ae455f380de10da874c37521d157c612283ee90c71abc369886305b14b1e3e792c6abdf1acc92a95dd05b157b68fc810aabd705cc0d15123807e4394891814cab97572c852555b8bc2556aaf4c6ad2b9126864d089a5005921062e88840abcf014c20a55e58cfa1202af1c37b1041578614e81a290ff1954326917290cb21948c0887f11160e6c10791faabbf494492a95dd919221a2aedc26100be57069a782728d9f11b435687c90d1a15f43a986cf1226222446485592b7308542524b9d825a04ac7fd4ad795ae2e72a13c5f5284d4e260199388ab4b1b6cae055418c0656e2a98c1fd2b4949c6342927094bf1d7c52f4a21847e28825dcc7cf177153863ae94e08db31b64aa0551d8e4a5472a95c7252a55539e3909530a9930d84a7352218d664882904c75d2411513e39594c8a5530f2495445518b5615420eac5af03a93a765d28e9c978f2f1ca27546b895e51aaaecc78d06594c4601d9310978f14e45e355d78a4614ec5384a019402135450355d58cf21202a71cb3929c62afaae9c06b28d557462149296926324c48ef84ff09ce3c8aae7d1bb0b32563220cc60b083157360318c60ab97433c2798f2aa3971f548e586d2ab8b57145d350738a7e41caa08d41116815726ae291faab8f35cc2288e549af335e42218d80ab8b47b4ad5535581524d52ae1c4eb09f6432a78ec50109f213a478e52e3a5c62d0a3fdc3910ff557063059466ab7f45441394f8189ce3e02adec5ff1f0d29661968a59064956ee2fb90d8ab7317ec2fa8f84ab6f17dc2fe8603214556d637986f51b953666ada8d931b3213c46cf55b5ab6a14242798e10ab6b37f427a8df4ab4b012cac653fd83924ff25e3c527178d564602f8be88a430ecc2905469ab4a2f0a961c43528d64b0cac8855f28d156ce87981aaab63139c27e8e10ab5356a485384e9213156a627384fd21a15646a3592c3003a138aaa6c06100be391aaa2c06100be3ec20a3c705028d4c460519310aa0b00fc6c954138bfa43929dbc603297549c62fd81aca3e32a542a08bc2977b4edc59b4ad995b25512079d30714d101b603694130f5a1ee407983830e8d188e3eb91f123f903ce17482f301e649c412980970702564408f84c700da56a44e49179177a5414aa681ab035205c40ac91eb1d3a45f431180e2ab5f0d7c55b559185d20bcc07992710702025c03687b50f5a1e3c1298bbd2a9a1654ad489c9023e42340d581a902b245f29dbcabd07662ca2079c06d0f6a1eb4079878e8a4306c49db40f385d201b425f95a9139256441c0809704a603cc08f84ab095e56bc29084090f6a167c42e856eab5f02f40e3859e8a430e04290557b84d209f401645218f6a167c0d4815102b2148442e81ab0ade55ec87945218f8244242af8520ab530f1ca595591897e12ec5e85271822a49c2a4fd307293e29e252fc3c70759295652a8a5eab0f2d842a38a6cab0309041b18ba6aa8b561cac05271a4e25442a71c3b3165549c626192708f7f1f043df949da57e137a971d4e31591)) (q (ReplayFast.packedGroup 6 0x445c31080630a1a3b5c213815d115a014442886ea95d3126409a8cd7025e3fec0a484931ff21a4c1d78dcd1fee018c2868d0b045a146c41e8dc7006211248ab8ba115d22f2c45680c72a86204411b80829a173fec66b812f1b9a3fdc2869475222e3b4c76b815d2ace2f2400895772c4e342a76bc12f19ae060c8958dc7006211248ab8ed5a87a3362769c51922121c7cab384851d8b174c9ca4dcda8ea580c9f8956f02fa08d22e7c13509323e3c24d8ffd09263fe42e78dcb8ab621fe7fd84e920051bae8f38f3c8b9f098c24c813509363ff42498ff927ca3f04333887f1b961bac2639003094612a42fc8ff70c42018c2e78ffb278e1bce2ee85d50cc1173e7fb83fd0de6173a6e5c1350932124c7fc93e51f82199c24d8ffd0b3e07fc2ce908d04c604bc66b8d8d1ff610046e587c32bca400c25184a90bf21bcc7fb862100c6173e2e7850d114e109a6e5c6851b9121fe24d8499026a3ff42cf81ff0b3a1a143ed887f1b931ecc3c8487f893204d42498ff909363ff466b812f211a16743ed84070f8619f4243802510fd3636b1093c698c7126409a829f1ffd317e2b095e4907b04840b5c6ed099504d60b595e72ac605ac09a931b1db504d60b58493093658d4249956302d65a2c02a8ed32bce3a9409a8f411dad05ae769956309261184231816b1daa40346e491eb0c1e403c79f873526b505ae23184612ac6372c76d8d8d026a3b5c2748edc826b3b4c03080312ac6126c76c8c6318be0ff4269855b28924f947528ec504c2028c33394cb26d658a43f881050206029c97d816b026a20f26e5c46308c23b4c20e84930936014c6e590191b9a405c2749011027a512487f85d52d09372e029846123d6175430793c71b96404c274901c9b97118c7698dcb09d23d246e98f41ac5259d26e5cf411b964d6c39a90149da7558c249849b2d1a115c7699009200a47ac2ea900b09d24f1c803568dad165a24af38ed2ad17579c76a5689a78612a4883801100264a9421c5013a202404ab43c4a90871558e249849b2ac6005401190ff0ba65a1c280900f28ee4062b43c50109d64052b42d1af0a165a14b2e96871e855a16b428f3eaac7558c249849b0a0213ac80a90192cba403ab42d68520095a1e8049685ac524bea20dc41b109d558eab194490926126c2f185d521fe104c009850109d6115c8078461090e5a1480b855b20255a162f18485090e128cb42855b20315a167a090072c524f62b40c4a327b1558e95c9562acbb156c2715635882649e420a85d31b9a3724009841128ee372aab1c5011ba54be6074823b07ae16bc5d3940d1126558cb1a437584ae05cc1ba92f886f31c841bc56359122243c44988c910461f5c12292cb0d5a03a42f884a5021619940608695220a58b2afcc5851249209e0b28827299156f611c80c7248907960d883b703c956763f3965caadb02c48a7553f8c0e4c72a6cc2a3064d52f609284e2a93f077c98152598b6a49629d3d253061d084628b843c821f011cb1a41098212084408753a387b6059441d52ff844e0eaa945c0e92516518a8f4c7632a7d3a663e4959c950f2a1c8f44d3d844e080a691c0fd2c4252f24eac2c7016655b21b9c3730e421d2a4e9c55d09b925a64ea89d30059259e4b489670059347e14e944e9a3717dc13a4d138cea121a687c64d0caa17b2685d4d9046903cea4f80f299fb180c2fb903699d717ec2fa85ff21b1334e2fa95bc997b139c27e8e98992700ec87292ff01912aae293854115552f5695e8b8295432a845ea852915492a862938541154131ae2f285d70d3930ee59c8b6106c629b2608c5db0ba619825fdc26d2bf12c8e1f287e90d761f0a432c65b0fc620be1bb874a8f3b0c1c1a84283813606a20efc85b108e479a097d6851646324c5fd806907aa0f8c1f283df1a16334c1418b01162e1e7461d93b925fa052465e839107260b4c67e81fb1a462adc30086f5047609d40ef8847105e21ac400812f06011e765918c93007609cc69e83df07c60a0c58b83e51602342c66996851646324c1f088471096214c45289011a2600240958c6b182232f48d092390592343c68f86632d0217f49e7879d2c5a1a4492883b50ea62192608c2831a16334cb428069072233f418e828b0c36346c1588c1119d608bc11183e30356064c5324d13908e21ac1418d0b2746334a141cd0b19a601a41988ceb050633f418e93b885075a1417d82f91646324c1f083e507be0e4465e91a124724bf41648d0f1a3e30ec33183ff2d0217f48f3803b0f3a211c42883b505062c12685d6851646324c034826307c20f8c1f283df262e0a84689803b08025a1c6358313062e4dd46758cfd0de2178c69182c90c0209cc65e8847109a241c6859689274e2c12b44c3b506be1c32685c3e307be2c5c1d983b5156e1c340ab8d0b14c95a1e1f183e1262e13ac6895685ad0a0f841ef8b270f621ef4b43835b06be1d1c599568787c233ac15783831a362ccc39a8d22ad0b0f841f18b14a747514c6914b2380d20a9c68d93a319a60a8c67583310f620f8c3de8d230e8a1cdc59153a387c20f8c98b831927455a0e01c81d701a14e3e2fe938f23cd5a061f091a125fa343c2498c3aacff0d7453b567d96362ce41af8b60a93f0f9ca4f4f219e4213fc2759098943709041228a1aacf7199c34a567981624502b3bc61b0662) (q (ReplayFast.packedGroup 6 0x39cab1c24702154a8612392a10b754fb62ca93ecaa83093c1e791b0aa1b0b9c4cf53ed880e10249f641e5818e0792a7fc305064913b683a907909da418a9ebc59727ad52f6074848d0932481c8ba92ca974b197c5d25473880a1024a2fc1750a354a3694686d4a8af095cafd543d8e3e5492a18c6c5080a101c07e84b4840f089c10f8206a7af06fc9495383823e009c00c80dca6d71fa4967479981fa1e620dcc1b902a6081a999c70109b94cc632c964aa5db48bcaf382049c7f1a348e541e983d20cb271cce391c7d4a262c88aeea33f05d4a2b50138f86159457450118f0e1e043e1500d89524f9a804c5a31241401e2589570a00b18bc395932a9ff3358424c8c489e830ed43bd4f3f893212346a34eff8c5e1c7c9954d41892e12346a04edb8d72574a338c6710ce61f0a76cd5752a191c1e3d487069daf1f6c3a54ed3ab0e2d72768d5b72a823dd42f88f7286e71f9c1b9414f8496053c0d34d8d9b1a37367788dcb89fa3bfa6c6c4ff0a02419a685c1790a39335e3f093d699ab40cc274903a99a33c2c27c8f0498c713fc27e8f2c979718bc38f843c97433c1c28090a4973b029406648ed8082103a430c5f50c364fda398cf570e6a3d6a208c4150822104a340c1750ac31c7c28e44d98cee517a1cbc6f52ced0d663958358832311448cf942e826b156c0a3400f893204d4007843f0322371c1cb881110a2479c2b08f3c872f23ec09a84990322371c018800f087e136479e91e7109e203c1cb8fff08b60abc3404397893204d479e91e7108e216c0c8800f09263fe431b8469195a12a47e0947905a20e5c1ad82b323ca01448f14397a3ce211c42d94792602213c40788530bfa04d424c81911b8e00c4007843f19a233547f7829b1f1e186c02f929f286e0b5416986410c86021c0b29473020a1b34398882710ea0e5c47644d9826a126426c88fb001e10fc09a8499054e0a647ff8f8f0be21bae30d93688ac300c42b046819fee3fbc2e7c19319b1158614c82a31f1e3fbc165c05f26650646007843f093204d422e84671fee3ffc2f88619054a0ab479e8fef23ce49349b440518c660a6c8998296801f126409a849b1ffa124c7fc80510be20b2c00785bf03223fdc22381230992134425186c90ac2371c9ec87f32705158624c813509363ff4007812300a2124c7fc81911fee111c2e7824b033753fc51641918b7e12a409184c8801f04d424c84931ff2003c05a80b9003604bc66b849b1ffa08d40c88ff7095251ac34084390a2e176c24085610f8616f437784c6832304d424c86eb1f1e066c6e384931ff2003c05c80b5025e335c11a815f01763f040288cd103221cd4801419187fa017c018866704ca17c449b93d3032223d442d87f3014e51e49ec82d305aa0752375c135093201440cd8dc709263fe40418ff705320a6c79e8fef0e764d6a0cdc051026a12642498ff9001e02e405a812f19ae08d42e781750d023fdc223819b1fde1cec16585f10c8623ec42882a50dd51a0625494708b9f003c00d801325d90b2e30d86191f1e020c7fb400f826a12640078dc700a2114c1658f8f00be00c430d85f120061cd432188f911f6203c428808726ae064c79e84d985463fba007c1350932126c7fe84931ff2003c6e58482801f126409a84931ff2126c7fe805105963e3c2e78fc10146186c13184a309523fdc03184d907fa156ca3b85e323763b4401c8681115a52f40074681884e142c26e44d9826a12641658f8f09263fe42548ff700c60ff4251849b1ffa01442e78fc10146186c1318ffb054a3cf401d91e7108e1fcc3f8935d09b2109a2e7c681195a51dc7fb816b1ff60b442239288859704d424c84931ff2020c7fb828100a20a6414e8f3d1b8e479c42788ab0c320ff42f8849b093204d47fe84931ff200c403093d925f6128caf7869309063f042ad8265014621847fd84d90ff9014624c81351ffe014414f8f8e83a719f42b08486810712a4b124051826a12642498ff900a212b42e781150995014609a849900a23b4424d8ffd09263fe40418fc10d0202eca3b84eb1ff505ae05d86810595020e24c81351ffe1bb424c813509363ff47ff80511da200e40b58ff70106128c05184931ff2074c031862107fa098c3fa88a708460ac42248dc683a712ac5ce855b05622e74092812f19ae074c26885bd15d3588427141d39b8e00e408084bf2862032440a880b27120abc7f74083826a12640b58ff700c618841fe826300a23b4401c8cd109263fe43498fc10146199c2e784cb020204846e3818b0892020c404880d10b61fcc05387f1102e51e4211812701920b4c16a81d303a9173e09a84990dda3ffa0b5c13509323ffc0978cd709363ff42498ff909524fc400d80730906158c11a85bf2661014624c81351ffe124c7fc8c631f1e173c028883d02d63fdc25493f10036120a41ec0b5095a120a0b5c1350932126c7fe85cf09263fe466b812f1f1e01449f285bf222e05ac0f780b928c2072c2d2867d078e0ea20b5c49b093204d47fe85bf025e335c2498ff90b7a01448468d8d1ff614349f28fc101462ba4af28d0b039a20f46e380310892455c456881b019204040b54ae980c6188424c81350946109c456885123ce0a9c79e4051826a126424d8ffd0b7e16f40978cd709263fe42ad85610ac616542cb8ffb15d2128c25484ad1fee) (ReplayFast.packedGroup 6 0x13163eb86d4841f234c4b284c10aae31ac46d89550aae234c49d8965098231ac46d89f5041e0bdc261894513da567c3e4894913d21d4c2d685710a4e16944a884c523c213244e583b10e3223cc8cd4949929216b42038409243a4f5c4e7898907b206c43aa8527047227cc8f0928f1395252607480e72861236e20184050812236c4b98961092625ec73b48db880a10244ba895f091a3a5c2868e868aaf234c49d89650986130410782f724d64fb425b855727ea236c4a6894908da260a46dd26b018e26022abc5ad13da25144f4898913ce567c11c81b309aa149c07489f323c2272c1ed816d107e20ec87b890f11b6155c3cd8403080a4a324c1c961080e102426a84fd217d25ee2868e7292c3100c2028407081225824b9c499091625ca4bac403080a102484c850d210d25964698525134924ee49d84c112ad24ee49d89578a5214944b2493b8a5224ea4aac3d707ba54344e0494f929e262c4fb898513f5253e4ab894d129e2554236868d12bd255e4ab846d12be25cc06389910d1a26524b9c405080e1024740850d1d15255e4c78a0b1326281a49dc4c3096e00ac01080270032101c204893b12ce25ac4b9926b27da255c4b880c709aa11b4745497380420064015802712ce25d42858403081225ec63589bd0d1a0574790495193e628446358a0f0d1a12dc4af846d13f124fe293906891a726c4a1e88d32d2a27ca469c9b111a61014204851b044e101ca9287b30ade51cca1e897291a724fc4d89473080610244c1895118d6270c4ba88d312f5270ea1e8c6b080610242a08a1111a6283a4a8d47324d625444ab4983930626c24c9d2a3245a54344e2498592924a8c916950d1385254620284090a36089c20395250f6615bc4a885a49307073420494730056100c00c815d126124fe4d884050812146c11384072a4a1ecc2b79473287a24fc4b9c59d12a225cc4bcc53912f124fe260943d127e150429f89e2927f51cca1e89790a7a2592491c46d240d0d0e2f485d70bca177c29d85390a6e25b450189dd01362e92107c20f068626c2469c68d2b5121fe83b84e720cd21de291852912e50d0e43f8877041e0d0c4b1477781d247ca1a1c403080e1024294834324d64fb44ab8989131e149429384d5130a264c26184c1096e567449f89911316267c23687d7211652f474543438806101c2048343132a4f5c2928a0b13ea279426a84c118d612dc4fd846d21163a2c24c895e8687149c2948343139a27cc4c484c984ae0e140ab8d3d238d1316201840902ae477a1a1c529080610241a1899312f2055c4984343868614a42b88407081213144ab85a52b3a48744cf83b513051316201840708124f5c4de89c70ea6274426284bd0a4a13544b284c91d16154c845959d11a6126427e899f12461f343bb49d1937a31ac20184090a4a25944e889e0938f14944ef49bda7ae100c20484c1096e31ac4de89c712e2281c4e8c68d02ae3c824e3c403081211b44fb84d50d1a3a5c2469098937b100c203840912be1a345008e8b0932422a4afc405080e102485e850d215521de4de8527138d0d0e1a18877091a257a4e3c20f136126f610789b11cca21fc4e3906f1ff6267c4de83b90766073420384091aa6274490e85a49aa71f942eb85e52aee1d243d98d530f214fd62018409202b32f473b84e91cfd3fee9628313202a13f47fd52c588061024498506f90420dfc1be90698a5225e24e3c87f12be10244e34e65841e28264b189b0938f139c27e907692c717a42eb85e50bbe148c4db4961a1161434841495f88061014204905f0a1a416a43bc405081239942868e6890e74cd4af84559818e4fd21a1c405080e1024834850d20dd083e43f840508124b14a92851b287a51cc3d5821f12c62584a1e84050812146c11684072a4a1ee425a89f9044e1ecc2b78a090e1e057c4af834310e6222c43b88c9111215c4b498a1113e6488c3a9846d138e1564a86820f0f9a0fc24b0c87f12c156862a0897292c35494387840508124b14a1e94730f56146c10f896302be257c1a18877111208b420387b9096a089c3d9856f0ae25a4cb4a85a50a8225c44bd896b036e1c2c23695a112c15a56a398541139b00ac01080270032259a488c46d1221257e202840928e650f4962895f0a8227324b1c35b12c55a4e20284090a3608b420395250f7212d411387b30ade057ca39943d258a00ac0108027003225444b8895f12f225ac1ed85390a7a25cc4b284c124d6130c4ba895712ce24ec35681b308da08e407481d492a31014204851b045a101ca9287b9096a089c3d9856f28e650f401580190a8214ec29f8a0913f228344f1926b098605744c989f312a2052c063846d1c515a4611d81b303c51de63a987cd0ef140562028409202a14348055261818e49827fdc403080a10247fd850d1fed21fe43f84fd09ce100c2048931062e405243fc403081224c418b8403081221fab47c72106a55a36099886d87220c0c43688a0ad1706f41d35685825a448a4b1c3f912c5511e13085fd0cca511a9c5c03513b717f49c544c993b6132423693d713bd59de332848b0d214bfe182835306a21ecc97f56358dd22f3aadbcd31285d21963908864a95317eca54559f8d5e1ab4a18c9c12862279a89bc5fb0d2244dc48d4f6f9ede021aac3c7b30f521d1aabbc7db0e8d55c6310959eaadf))))) (q (q (q (ReplayFast.packedGroup 6 0xec48fb88950fb216a41ca83dd125a143c8ab88a9116a15cc9944167a4aa488492891a708924ca445d88b31022229c66c852f22ad03664dc888d0ca625842f38025090a009400b80d9072a0f744a0897d1352039c4cf89b302ce2642329c88d05e2194c4dd83d312d62442329c88d05e20cfe4dd83d312d60e5407383dd0bb2179c4d9897d137e26b44ce85ab0ea606cc11c920b0d661f34329888b02be23ac387833f1a7a266249ec4411d0924461ca8943127a251c4a9894b118b2314488488da0de25044d489ad133a223493589be911b0e544dd83b10f9a4864af88893111a232448b922324aa26cc249849112d6280c4cd506f879626ea834d5d714ea14a45b74ffb80e64b627edc0c722dd3d060e4876925ae13841d54f21a0e2123c83c4f159d0e0812782c24b237e080a781c0fb00590bb605792ad05da4faa662c043198a210a2bec75d0f2100ae2be86ad00553a5e13095c09c7f161c71f4e93847e01fc8dc92c68c8f529cab846458c8e170c3224e9180664ec2315c62b2c01053e14f82e4803300640a7410f8032043a687c0191a1d3a2e00c963a8ec300643b0472380321c8a0e1c01903853a1e00c92628c9700643254e818032585a73bc0192c39194600c86509ccb0064ad94d53803245f269ec0192781335600c957a99a7006487a4c6b8032555a360c0190d812fee00c91d081df00640774bef803248ca5d2c01922b51b0e00c86c29647006488c4a558032462a50dc01922e5284600c90f28d4b0064352402d803200b22f6c0190bd9283e38f8746941b0f344df4a0b8b165022504c6590e3e4fea503c7c924c9281612283f092e713e44b949118afa2442501c7cd1e81131635784c480a301d402848b1891a22c2108c62f0421274e38089d29403180c66949ff8bee510a4fec24914351e762d88b2282ef05dc3ce49fb88ae5a2207cc01905a20e5407c48e98c564b0a11ec23d11d127e61f38a5493ef0f14a4749f5889653c24f9c5012b8527b638d953a93d30d7474849e7a002003c72649e585e626e24b0c5d90bce4fa21b7c7d512c10d661c1832482cf1534137826b02be27944cc835906a226bc0b3836f12b527960af85eb005205b44d784c109c612f4aad851a93c71f7c92449e18d5e57224efc23d2329277606389a893a30e544e2c2d105e90e6e44983e8867f222c8c0889307ba039c122891f067e086a15bc399056e0e6a4ddc9c507020e0c4ad85411375273e01a95da939b123c6fb49cb9126232492a49c7807a4c124e2c26904de0c924e1c35306a21eac10f83f89007232491042b7856e200a4cbc25523610e564cb82e9072926560ba80889327243c87b826904d61ab489c86d500f218dc1594395932e264c4ca82eb09990ce61ca8339067645aa4e0c0e923f126f6074877e936309145d34995932e26a41758994934b0914af4499585d2179c4c98025090a1764a8b869f132a26e44cf926b128225f44c980c7047226b44d986ad01d211b4921499f8bb2005c2ca90ff124126564dc8995132625044d689bf01d21f249658913122a232444a920708da26cc4b5899b133e0b9c4ce499f876a57c24cac68d137d264e07e86c517f526462d581b3047249824c7c75d0f2526362c4923092d707244b5498b84de09b41e391d28f371afc172477f8fa647e23bec77f0f361df24c4c3ab074e19fca1f4107847e041a4c2c6ad12c9260e0fe89818162485a4bdc50509e6412a4bcc61b0bee190a1f5c7cd280e0faa4bad5b51ba61bec708497389fa13a484a44e589f213dc272909a92e315ec2c8858517dd25b611e823b0472291a4b5c26f04da1da41d74967847a162406394c08ad315bc2b4875d0b4d25963eb940a92c7258c6f2844b20c5258e22284431bd52586123924492bf112c81749578b0224924aac7e3268d253e6ec84431bbd24fe2228451207924ee91091ad112d248e44b9227123d21e643c884891e71ed43c948db88a23f6a43bc7e52a41194e1eb81b3277917a639083568bcb00dc7b745df87860bd22ebd0eb1cb513263d987928813520c7499093092639fa203c241174d101688893d28687208c44b420f81d2248a038c7eb0ca500ae464888908da56e49004027876e475a010c07111c10066010801928e650f449d4021880a102400c851b043e083ca9287ab0b82236a00cc20f00420064a2b8a0880330d0c0158021041e009c00c84070812257c26482570b82470426184c1096e1ea406d8c6b0ace253c29389f28993175c26483428baf148c1a1c02b131a0084107840708120d0c4ff91a504ae17044cf95fb0f8a1ea43ef823b1406159c50289fd0772164438595c32a05100e86d8f0509d64252015c02102ae4b12010c20f0bd2175c2f285df11e600844b689ff00564b544aa402b804226342f285df0bae17a44b6820f0056100c00c840902ba052c26ad0db1e0a13947814021841e00ac00c8961127e21dc4ab815d0fca12dc2e0821d252614a40158021004e00644b8896b09aa259a4b0c93f041e4b5443b495f8a4a149c4f144d5880e102426a846d12c213fc78a420fa706083a4aac5411405254666a84fd09ce41324a6c6fb2d1925261258203128b089c0d3493b8a7625e2479c5b90bd2175c2f285df10ee14ec4b648dba87a51ccad08a0c91a70e3414145578f9a47e2107c8d3041e258a264c5271419) (ReplayFast.packedGroup 6 0x114454c543f8bba46baa1ec7db138950c67398e7b089635daa14c50509a9506692c87270bd924f649e8e73088e39ea49ec44d1279502e2168634a80f510404353f7809a522a121c243143110162f9873708094fd63b385eca7db4f6c73d53d7832606346ce4e799cf206346b653c19cbe39642478e5aa77b26a48d7478b8f161f0a87dce791ae53c6639a8e5c972b43ec5ca4e29ab163c62713ce271c5a122c7144b9586c22e529d8c4ff0a0213ec85047298c5610e2392c7290e4a17b29d7c2d1072a0f9415f839f142208d29d3c2cd0bc60c3a33ec67d0f854e1639687c2a70719dc2f65349804606029a3c39f04691eee3dd8baca61f1e0c3c487c2a5e3088411690db03454b9e6b98e55088a395a88cc07322314b666ea844f20414afe95f873b0e72420282dd2d920c6111c82d52d9888211348354dc1825e303c2288d049b7f530ca498dfb0886380a46dcdbf25b2236c6e052d9888611146e252618d461d642f6496392c6498482d52c5ab8e3972961c15301dd4afe816873520510e5e39b85f3072d4ad639a8deea52719c450686a2a51f1cb4506528da4ca1ecc76b52778ebe49924c4c0af13120b1a4dbc28100d226dc1a586710bd915a62b4859ea4cb1f6c3c85263809e522a930d06b08a2379a4cfce81133d494e25a84cca493182c34f52458bea4fda921c05f0c364e12919c9eb01b9219632d87e3233a21943168296a44f3a1c11a5225827600b2900c11b022208d28f9ca1b0f1d47863568622a277284489d4a279456289c1af8a3aa3af52bc194456b838615aa8e8c0bd005932c66588272a26b00ec89a8b9c8d4b1a9428d4b9d80762e728e3c71f2a5146e6332938ea3371994a5a5195817202d44df518b8eea17128bfcb7516ae14ac5c0517d8ec215b28b9c0a50b69456ea8d8bc6a25707140e0c1c10059446628b9276a17b012c0cb819d13d642f406d81eb1341445e05c8486a1f70d741b18b9aa1eb088491250f387c605cc11a50e1a7fe051a86dc15102b203e223dc47b0eca594425a50bd802e27ac0258bef01b542ae3ef85950b814266288855d0abe42563e1822528d5266e2c8899a8efb1c2c2c8877ca0df095c809c175034d40461e0925a9ff71b0c76cc0f905c939d616d816a9aaf12a48f14d3d8be624ca693c04d10dd345e030844b1a2d348e2f990fa9a2f0624019808699e7473c677d44f09c1334e05b823499132d4c5a48c6f8d1a2d5a634c36d19a52eae38f874a974b2e940c9818b1d4d2e966d1818d1b0d2bb62fe8274844b08947fd462b844a18aa2f0c2250bc12ba61128ed88ce308943384aa3844a404a52ac22515d1283611290108033089400c49d5844a2752501c225274d27be112949c93d70894aba49dd844a58824ecc2252c05274611290e0938b0894b1349bf844a44aa4dcc22528e91d36112874c936f089492949b3844a4ad24d6c225174926a611292be934308948bf46b5844a1ad2316c2250c591cfe112873e933f089452a499d844a445a3e1c2250f8508d6112823493371f1ca8743ed84760ecc1f691d89333092ca3781a693270e1caa049478f1a1a823d7ce810e8d16de1128ffb087100160058005019916ce3f296488b63055c0d342258b6608942d885b708c650a22dad1e700764c3a118c621108908963d7835b046208940d585b4928721243fb93708df71bec18147af8f5e0e0c4a345b3a89a250c6938c8909ce16cc6ab4943a89a13f42748d1718dd1eee5d5852f15111ebe1128231132605240d185b58f5e16c42da87bb1285264e63485b319e608c43d785b10b6a08943dd81ab155e1d2ca9f84e719dd264632785ec931712645564987806a4d224b5c3312ae125a6286915692b70f3417a495390a2210a4a5c18b126d251e1c085b10b6a2aba4a1c747155d25062c2857315d924462f185d50d3d229e00893ae911b105420980110ba210e2373c587124917ae36285b707ca348a2f3c5370a7e2a8a2f0c6e72c99101620292fa81b323d49e94017928226ec45383d112fa005c453888d1316266c0d889bb079a0e5406c82d105ea26ec1d885eb0bb2179c2f084bd136e1f6473a89a8914f005c4df488d937628344ce4559870200a604d801f82ae06a200bc0d9002e12e425b894113760e544dc86af136a22344e882471c7e0f2c4c3401781b200a400f8025002e250445384bd05e21bb4488896913b227ac2ac854313dd24464ce89bb07621c3c4da48a7937226ec446897d07962742446c395254626a2440c65b0e911c3e2c392308ca71f2434692e68bbf003cb2191e68ab3091c1ca80e713760ec4014801f04d20094135801723ee224c411810d00f20acc1c689a10a8a256a2a7d17b0e3e4bc2287c7d50da90cfe1f982f4867b1a34ae241e58472164c0f241678b12156206cc0d902ce26ec1e5897c81b30e5406c86c91389059e4a0833f01b2059c4d689bf0f9216bc4cd8755036208e41ca80e7039a1abc1ee89bb04de09aca0c8993110220fc3d392d302be0cf41a88998867f036419f899d079a26ea19fc39501ce26ec1d889dd2429059e1ca80d902ce1b244dd82d10bbe26fa0b3c9410ed607344dd83c1067d036606c82f11371036606c8941133a26d44d6839513760ec43ec921923ee224c41188970062222c8c088c924621acc92a922124a2469c248850f0a9e059a287c4491376)) (q (ReplayFast.packedGroup 6 0x5bae8d296e9823e52521abd62506ad5b9674e96e4adcf114c6f856e5ad8e11a2b71c45113155436a8684688fd709543f583f8adc3446425a56df844608bc0d556dd8cce4e3aa41c3f729061f0a8c1c22123052dd62958b74adb7189ca2056d98ba247aab6bd1eb03510b0e16182e4abef1b143cc80fd2bed5b565e293fa886b5b04770850120750d5ea27843528e218bc1ab56d3a7d6519c17256d18d8a5b32b67c35322320d42b66c0fd05c92ede1608bb6ad97147455756c9a362087452f56c78f8618ac39656478022591ab62c72506a55b0e08f9262ad8313f427f8eeead7f047c2684cef99de4c5ab5ed52f2ace04e409b9201242d5aee93290fb8f6655da60ac22905c90b8e1fb83f5290630544e482e30f860d3c9a3411b82860c3a088c1fb009643ec0ae811102362672b5cc0532c115ab608f948aa2eb4b2c8ba94629e333c647304e29a3c611a2668c429099919ee16e867a978b1c7c8344bbf889e11046ec43ab8fce51621d4c2590fce0fe20e0c3a907560afc0e04bb997722fc22b9c9710b0615ca5cfce29173e0edc5df4bb397663342573cbc517520ee457356998a1a191a867d699219e13ac795569989d2140478f4bb781f21e6a548cbb70a4e14a45484bb7976e15045464b2f958e06c459754298c024362780cf011eed43aeae0853b20bf2e04adc8b409ee339648334f0189d23dc272cc4fd09d2417a591c143164538a656d8ae28aab06cc2aa4507844e5a6226ac1c30add050e09f81428807100c26a85072851175e87585d72d5a122472c4e279c4e38a424984991e015ade33c8480ad6b178c240565da8ee178cb2e44878cf2121a33ed155259519e633c867cad67156c26f53e38bee4f8ab58d45b0d415abe61b849919ed5ab68758e54a07b5ab481b844120795ab6223844d205d48de3d19236a8db567c59b52a589524a94a3656ab8fca1d0ab54c7db0f254ff618293fcad4f53ac55756a580da2832b51d1af12615a8653b852916e15a7e3d987a90e855a769f2965f26cd452e3b9914aad3748c45bf5699843e080a2e7c4490b9d5a5e1c28a0ea26f126489b560d8bfa59ea0a7c6c5029d1d8e325960c8d7b1f3c3b1447b8d7a11eab4ac463083108460398210ad27156c2e9848700461754271562f812a024404c8017005918b6140862c90e708e443951378cce44da413c3db104d029e13280a6828b0514b17523b876e48ea477c24b11dd5a36af48b4496eb2dd459e54ef81fe08d29d8cb6116ba14b45ad4bb389ee2eca668d3b119a12ece27e94ee95bf2ecc2c58adea85313bca14909aa5d71124817511793ba14724cfd2eb133d357688b82348287050c11a4c47988e125424b8c4c988f357424c8c46ad1326ec07756519bae12646f050438926410ab26c151034d590e5478533176945ce249917295cb2b946bd848b1b052b9624c848d1c1516062c08ae4ac7716e429b8bc695e326a452a4ae58b06161457845878b0e162457240218f9600842dd562796aa2cdc1af8b1888bf26540ba845f0355588653a8b7f06c62d02a0cd4190f855706ae08a68ac3b29ac5aa854716a11e563ee8794aa0354045a0561786520f1c18740d78172120a06ac0d501ae00b2ad0d5a114d1580e94b958aabaf15742ce558ba8a2562caeb8a74a58726ec961832caac3558453a853f16a1580611d83f0abe357c45a8853d16fd57c629b853916a957a656583b9170d32761d98c9cabb71d7c5c955d7ab16571e2998b6eab8729ec2c38a6cab8329ec1da8a66aa0354045c055b9876a2cba5bacac307722dd2adac15302b600b2ad9c7d30f9a2e1aad0ca7b0772294aacfcb5707722af2ac5d4510a5615145384b7396e62dfc2938b6e96e714e42918b72aaf705640a8802caaeb37ac2238de6a8a351445355565a2f2456aaabc7c716c54176743905caa772d442918b4c8c5b01a431655258c565102a23c3ff288d4b0e0ad92c2aa43138449851178386445aa8bc02327cd2f5e19592b7061d2bbe4ce815c928325045eb857b15dd25062c089408c6b1c9c31a550f8bda502e393940aa8e707eca3945738ae62bdaa86c07302ea10f2a81c04310c151ce18b9472a0bb44ac1e94a11942200b44ce81a68cff19fc1645009abca4022733ce6709264172a22d02b1ca61264810510785920b1c2e9910697832f045e28ae70b162f049188ba88b6f05d4396439fa90631ac1f0862b18d60e7c2db53538ba6104a6bcc6250e5931ae16482c70bb655925c9c7dd0f212a0e5c98a9d15060d7c5444bb18e060c925ccc6990d36286c6bc4b958e3e06025c9cb9306ba0d8c5cc426984d20e0413e8c6a950b4d4c5ca8a8515152e565ca8bb09b1706340c98d8aa1f7559ca224e799cf243eaa78c0532bfd527619081a8a8d314443e153f5a93a0f4a938c6050d3d2fcea348bc08ec71f443e38bf28bff17fc30192711f110ebe1d7876327e953be9d88f26a20f004c88354c38e3e55daa60c7b90f5a1d1a3b3c7630ece343aa5ac62729dd52be3de822f0a3d52b63b183aea94f40e46f08445207d4d1e9a389d49aa719d46a9549d86220eba3a2c7371fad18a631487450e420a5aa41c67f2905524e3b494aca91f1f9c5d5534980364d22a41c3a1059151d64ee91aea8e70ebc1e9544d87a2037aa20c225087550c631689d08f171e143c54d798e4a1f0a54cd4311af2) (q (ReplayFast.packedGroup 6 0x80aa5ac6f5263f4c7c13a549b81ce1dfa040c0350101170e03089332c56170ca4d8808a93b13f427f8f1b091a38baa38c2210b8151a6a5a80892c3501be03780fe8f471e8c8e54e598f9e1b4a43fce5910fd426e4ee909aa6e30c4cb2f42b987220ae27b8ccbd1ee1361e01b80411b0d4cce39a870ca58b07dcb234adfa40a44949a545878b0e2b7a8bed1b5280617748be5289845208841014f03883a518a714cf670e6a3daa5fac4b71c51273e0968401139d23c635788f08f971af43e587d517e91b1e36387c28d8303dc78144318d8210c2479c7ad11e542fe0a18a0289931eac2644635899655f42634431886218d2731c4dd235e545ca7249d3a8c25c124b1ce630a39157e4e989632a4a157c4f74cbd997a139c27e848d217d47b6807848d1ca107de0fb81ef04691b1e31686c6939f028c4e746258c4a283284dd1bb0aba51a44b9494d8c024c7c87247fb8ff647b484d9093200625347ec51ed89d2425c8eac7352b5947462668fa7885612c425491d095f703dc05e47fb9f1e3e6c7d387fb1f152bd657d8af4a1c31cd468250cb94361e4a850c75d266541f60eb8e9aa0c3280430085f721492bde7b58aad20cd25ce4ee91b489cb13944b945778b1a163c2bb8af69ff743845d34afb89ee13e4833497392e6428427390ca95eb41f427e9060928325042bb858f15e915e657d857915e90c2e1858ffaa22f031c08450e1a3da1b42862c7a90b8141ee712848d1de940b639a8e3c9edf123478d4e638f661ee43de94189abb438498b4bc18cea12b46ae4ae795ce2f0272fc48d09324312596cb6d16760ed45964ae983f207c4574485590aa37ec24d8d769787203c0434b93ab96475478f84f11e0d1d863b0856e8afb15f43a4865b0af9253e9b886410c3636d22bec94f0afa055cb8d4ad7806e017c7b7457d8dd215f24b1c229046654922bece6312c6253c5c986ed15ae0bc42be89630fba593c179970d2b0a1e443af8a27238659f406395af15752b5e3768bc30afb1bb456b86e912c6253c2be8b93a41e1ecc5c9457d8afa0bc4b138e5e8afb1ba42be8e638dda2b5e159949d129d15f637682b312c6253c56b89630fba13042be859e9cbf258cb2786ed129e060c17986c90566398c0cd84b90dd2397ca6a87dd03520c84af24e5f8dda0bccb27896305e20acc364894f0306398c0cd84c10dd2397c59c892516b9398e72e8e551ae6390c2fa803700be186c88b4e5f8ae22b5eb8e81a892c71ba4b2786ed129e0bcc72f8ad7205a095c25e82f112c65c3415981a90642398a4b1c43f16c62afcb3e8b390772473caf58357062e258a816cad7201310fcaf84f97946e031c5634e63ae0606a4ac28f970632473a56bce5f0dda253c56b84c104ae0bc41599627239e0c64af54ad79cbe0bcc17882eb15ae066ca368b07145a2cdcad9921895af1bb4159894f293a40b4376964f129e0bcc42e84b90b4e24840b5900915ae40b473192bf2e062dfc3878b86a05b59f4a2793b09cc7398c2d3907aa0471ce439d8ea09f2f57a41af94de9efb0ee49184e5fac9e1bb44a782f30d920acc8168ba91f2e397ca3e84c104ae066c25e893f1efa51c421b81a300220c84a6990229cbf1bb48168bc30dda593c5d486c91cbe16049448bdca05b1bb415982f1129e169c26081a906422f0ca36902c9f2f4b147cb571d86421e5ab8dc1a9129d5c665a08b7f06be2c7ab8bc041006e3642b8aca1b0f215c4e392920eaa0f2d842938b5aa9270f4c18b94929e0b055c7824cd38166334a978d2f105c945262e2914915d94d1ea839346ae2327ac90b419b83362d22b87c01528e95c36b868d81089a35dab86c44f08a639eab85d44f1791585e5e5874a92bf2cdc59483b516ad253e37687492c2d24fe4af893f129d585eb0b84c12a695c2629f853d15495c1e6f1844f20755c162568234aa7b29eca9e8b46adff294c1ae8ab6a45748ac50a56fb96720d7458d5651aca229d2aaad1392aaa0432b28cb4106ba2c7a915d22b1455549ea938a6aa0470bcc3649023205240846ea84512dfd01de0be80769bef303c6148773184d2ec65d892ea95c7199c4ed40fb893237da03bc0fb00ed2b4eb288d7293f327e45698a5706c22b8a7cbcf971cb9257e81b895f1bad49165158a3b06c628527cbcd731caa00dc721861b1cba491472a4e5fa06a413c6ee96fb1f2d2ea65d48e5f092e12648284e5f9cbe125472d55e5972615f4af257039576031c5155701a5664ffcaf25009a7fe40241d652cdaac64b34aaa56ffa05237548108f932df700dc43056f9806e010c6d156d5a06a2ab47aa5643a7f62a3638f958a8f771eecb2185450a562a32b0bd6172daa5be41788aaf289e03cab7cd6f92c2e2f0cb7d93fb2dfb1c7ca2856fb97a25be6b0b96d5155e2824a885023a04658fca2256178cb619745e851abac2e0cb288bd1ab0c8140b681684fd2041342e18793171a152f0e5e1903708a6375a5e1c44d089e377a06dc9eb01b52ea681c9035093639525cbca95172e2ea44f48bc28e4752d42f68723222d5bde87f801514a94dce4ee84dc95af2b5c29c8adaa5d70c949b9832c977f2efc9758dd6a6274c4c8724b9f81fe267256dcadb173d5bd6af381a8ade7411439a9048969b29ac2948b4caddf5bbc410487986d621e487256f1a4d61a82b77d1a50dd2251ab76c5152779) (ReplayFast.packedGroup 6 0x4faa4dac0b909091b1e3c48783261e0b8436349af86be2cea1d1c9af0a4626d205bc0b702860e8c9d34ceb99d650ac85285f9214550ae2f885f3214d50a65de91b328d92ed63028bb48ac7144421d40d78ac6035a72fce5f0926423a832d20505ca5b44ac14e679cce419296bd2d71cf63a7c24a8e9aa5af4b5c851849721a54b5e24d84992139432eb6d8da9a40a0aca6a9cbf11f0a17e47c34bf18bee17cc2f88f888acf4b5c8d082cd0eca159a5f3c6a126ee432a5dac69f27d6354a5c7c453088e36a25c5d0e5282650a2575cb5b16c214c45a449fd95d627f2579d57508a611248354aeb95e62bac2988bbb15f22f345c84aeb95d62e2c5e68bac95e72ed45798b8f179b1abc31149fd979a2f9c2988bf0848727f41214a4793fa50ac11f8a46a85727f41218a8ea8033ca424c8e2a939b37ec4e68df2a7db37ec6f984931aed48ce06f81f924654e164288276a05b50e4374838303820c743c68bb29c8340b47204243848e090a9c1d5090b1a2e029a8c4c10d414cde36284cca5c72d7429c8b60a563039c0768a30a5571e340e052a58982251c8d24a139426295a277c4ef20654a0642e91830179491e92395ea97c716a42d685af17c54896116951c8c5b18b414b49718e764a022b9c9710ae5036e0cf804b0332055c06d50db844208b486d81a6a23b1f943a54d13aace563488e8d12a3a317dc99b8642a0f741ec77851898cbe1d225cfd567173e057252cc05314b12e661f18b98a2fb1a4cb8050c382725962813c45d2549335e30091908f9716e43e542c38fca2eaa07ac0f505850f0e1e18cd6829f03f40a749e584de4892136c26d27051e864f28016856f1e8415b433987b20ce27e9d56517a13e0611c91888bbf17f42ef4b998fba2e62417c721105d26de13789b68af30bcca2645738ae615e2355c6a90d5621125e7cbcf14f53dc6b8d8aae9d0f45f42ea91b49ca72a840ee81db1c450c2e186830a9afb357433b9522996300ec6584cd19d0e082265ec0d3045a4aba5fdc28d1db12f3e5c3854717012bfe14d96d105e919ee33d87c295433b7c81381d91ca507060e086a126ee244400b8381013606a4a0d8aff0702026c0d4815701be506c0a8815923062174550860d179e519c9f586752dae474257fc09b0fbe47041ba878127092a861c0809b0352506c8c186a122264ddc48880172e5a0e0404d81a902ae037c0a881592e0a430c15982db2c35166e5b0854114d907060e095e3002e1a849bb8aff03821f84a0d83df12220dec8d8821f0b36183418c82a7054a0a6450d83512e51166e0e086a106f60b9c57f859b2ace4aacb6484cd12225c74975459b8d424ac40e0c1c1054e1a8457f81c1002e24445fd91650b364ddc3028a1b08b6118466884cd0fbe263c3c991bb0ae2037c30293eb22ca18dc350868505ea0abc14f8d7d05a22964114822d005e297c28d8aa11ee232f49718f010da209cc4898847117e3f4c24e4d7dae560bd2668c45b14031e6417a459b802e49ac0ad8153099a1b04b6b41c195fe4ddc48886a1002e33443ef898f096e506c0e0860d063209f418f8a1b0f2646ec2cd85bf2c8e559c0ae8139026e254407983e32e4e53ba0e0d3510d4233444c784b728022bfca0d8911087e0bd4a66835b06260db4156829b2c8e559c8dd81c08ff713f47c041c18d4213943c080df0ed6070458d8b39157e2d7c5178a6d16b2059497c41c194023dc465e8f0103824c34a1587fa83830b4400b838f038200bc8728847109a214c44383bd2a1a031c6be93ed1c89543651d854114295336a66804714b1533617a90c305664bac16d8a5f299a53960798950a6a31a849358cd195fe1334a0d8cd10c1a519c9f5950c99a32bfc6689721008e0ab452c4cd1899a2bfc0a98cd108d258bc17a829d0f321b1405d96cca1870db4b9245178a2e08d25ebd0c317ad2bfeb9782a30d424d443ef972f06da4ddc488832b2e3e182c34f93eb1aba43fc57f83e114be19c411394e50e595c7e9a886a10656263cb985351ae5e0a8cb8f972f06da0cac305869f0cea4faca3389110d4241841148a5f26a15c7e266972f055e0ab4b8f8468ae5f1a84196860d064e09f4b97898f21fe5cc60a38930ae5f0cb4a24832d04fa4ddc00b86a10c1a286c9f5832712225cbc1ef95410fc246c406f82a7054a0874b94830723a15cbe196860d27d6519c266950d85ea0a64b665385aa1a51f4b6f8bfb27095cb65fd91652dad5cae302829f2da55ca623484cd095e10a4b635727851a0d4411696d2ae4b0accb91c28d05e9263e3ef8595131d5c862348cd199a22abab8fc429155d5c76ae88aaeae370a34a27570590ba4742b6bc4cd08b612d2a85c2472a1535f66bb8d7d09e236128e8c01723a211a2b0dc29f2bd7479414b559b8f56566aaf4c469096e10f250bd0530e6a413a4fcca17018e27e2af2c29f289d543612b84b72a1a06aaae5c4632dad56be23082b2aa2f193c14a82b2982b30549254aff802a014c57f54e588ae146aa6fc1bb01794d469a8830ea9a73f6c4495061a0c2134283bc4eb0a0241daa35c7350be64f4a929c25703492f6622b92968af715ec5ec517da80606fc8be506188ae494a0fac1f503da2682500d06114023ddc2f98f729fa7216c42989191fa64fcc7c5476183861d82960c06b08ba51aa552d2c10a861514552420384a2)))) (q (q (ReplayFast.packedGroup 6 0x2af438f899502ea596c20e8ac101d2154c56694cd118e1ab456483852c1d154e0158a530e3e49a21bbc767105d00ae015968681b3039c3578e92805700ac2948ac2805700ac1738553159214fc55e897d0a822b2c35b87e50e3e00ac1f287c30ec62b342618a1f096e2b0411f81831576539cb7f807d867a2afa015c55315921504565853f157a130c50f84b715821ab407485af047e1c7c4bf8ab507ba00ac55d87d710ee0d6c1bb8a05254e2704a0695c5156e224c03d807d0be2199c0b288c90436518c05380d880571adc25b8ac10986287c38f87e512fa0f7c8d287c3157e1d8c566868d0f92194c8ba8913083a00ac28c855d15891d3e1ab92968aa71504565871f0fca0bcc50f823f09822af403f84bd158219242a985c1043e022420e9139103a230c781464985e6287c35b87c30f3a0f7ca578ab51576107449d4553897a130438f84d32a521924b5544d38e9e15c41798a1f097a2b0455f84d30aba2b1423685530eee235a781d22105d62ad219ec6ad06792596357965892ab201c55a46b792aa2af49428acb0d6e152452946b7a50a2b2c4aa8abd0a8614c45638ac312ca1adc5644965a50a2b2c4aa8abd0d4e1ee496389131192259450f94bd14a6565c2988f0328c552f64b28a1f250a2b2c3538955157a4b1c489882300fe08fc749913901ce59fa4b2d2851596255455e863b0d4e025c52982ef157609041b18964a50b4a1456394bd0f720e3407854bd94a6255429f8abca50b255429b8abc9e072b0c20e929492ab1ee47818ac9250a255456552859e062b242608539158d3c0eac080970f5a5b245638abf04ae46f4a7a87cf250a2b0450f87b92d9a5a242ca95a3252a2b1420e845b08ae11b48ba8f030d0a52f472f873521253c0eac096cd012e287c781824522262aeab66d581157e53d43e792851582025c50f87b9159a5a243469295083a45d2781d581250a2b0404b8a1f01d21ee4085881d2d12230c7819294ad9314e4a7a5689a9ea149c561558194a61504a7a555f81d208fc1b195812947571444988231192528c085552daabe2812a7acacb0cbe53d2942c7b9250a54b2a7ad4f515955a1e29d8ac6aa5b2b0c25184b7158e5a1c565852f2a5a294ab43c5472b2f2b043dc8a532b2e5a1c5635597896e565c55e853115855a1e2a18abd250a14b4561567f956a1b145604a9b8d1a1f243698a9b09391dee1d8877b07822ae2b2cc2e715694a7604b8bc909862aba92fc45b27e103b6357916901da497a33dd29d0cf5593633382bc898b552426253bfac9a2d0a9dbcf3f277e310a98fc601263d32e60978c37191e4edc65c564d812e0bccb3f8b20a9e753cc53a50ef87c604bc07996aea09743bc81a84e7209536a69798da8ac93189c22d9686ac77165c967561ba35e46d40a081a6abbb023442e52db806a4b6aab2c2990af94dc618e9370a54b1ba497a40ff80ca03fa220c44f0881380693584d094031f3c92e437f87021ba41bf4441888238021bfc37b2bba40b41bf84cd249219d422b8a0086ff5774ab2837f254a0702ab2d5dd205a492435087df0cee5694b0d89472aca1702b0dc383038157ae1c18bd0abbb0e0ca9a557d81be55d6b7884d0aacb0884a1a55398472031c0f04f01aa72111c2298e04971f2e3c7808daaaa7342dc2248e1aaa4335fc74d844b1d05546691095dd24a11c1e3d58706a707025cb5e4961849a08240a9815b12c14b8e9c192e2978b2f14a8854919b56062c756548d897e130c4464bc5978a516aa14d6492b154f461c193c8939711ac4e553c9a5be025ca885321812e2f4296fc4c3251f025ca9a51e1812e2f2288ec58f1591432e26193d09ef3112485a4f0188923de2713c71f28b53746a468b42928316244a04befa6422d1a5e6cae50316389a5e3cd71001e37425dac5110c5e1bf43964b75a922190a129cbef034d025e04b825313fb055caac496183fe5a240fb463192224ddc94744c787020a0a1d1c16f2c990daea90832884a70484129836b045e0e040d5436b8242047c1c081a90c624c24129917910ba0a9c1b5845b21950dae780863107020a9c177863704a606ac0b9917903520bcc0ac8961074626ec1928e6509c20dac25f84c713fa5464b5d89ed28ae561c97585a5279248724fecbbd28da267e3af87df0f210dae129917905de0bcc1b5899f296e3f4cb5d8b75230d267e5e396bb28d90dae0d6825322f20daca9d43a385e6094c1c081ab0c6206a40ac89611e020a9c17782e90c6e0ec41d184bf098d25864b08bb4898f0bbc0d684c706d7529498690e5109a21ec12982e922f2060c1799519177e1cbc1b58525161a2dc45e68ac2898f0bcc5a58abd16a6478459b43a383520c5c1d881590c6e45e442e9183098e0e8c732899f2c7627f24cfc64d0caa530425a816b08fe0ebc4cf83d29e0318c41c084c30cbe094c8bc8b728c634b7c1c082ef04a60ba40d5817322f22174780942905662744318911d2a7150a60d4917910ba0c6419087492a321d24a1492bf16a93c061c0825322f23c0296fc38104a645e42618f018e922dca3fdc7fb1e01051696f814528bd54763ef957ca7db18ac21d4df589d237d2572cae527d9543602f8dd4aa130294b1654ef89c20ca2a66c581299917fe02a8324835b17fc0d654cd97021644563544d806a4d5c5c5542ba06a25ec77453a78c1a) (q (ReplayFast.packedGroup 6 0x1834302812127a20acc140806905d2048c04b80570dd21744a1c81ef0fbe17044a395d92d4a0c94b23834b052d07be9e886050e924c820f6d1af09c9054e0ee802a80af1ba402b86a081df1d245e8406d840a0c74104405781de01b42f5824d012e182c30686050bb249ac0a9812100ae3c549e88749056647945e8415380da17ac30685d90baa054c0dd81bd03da13249e8815b18d24baa0a9c0ef00da17ac12683d1041103be08f85ea80db17ac08f86e90d4217ac0f7947f02a617640ad80ef0c0a025c93585990baa46ec1a389470c1a1744090806c868f1ef411792f72d9501b6350806d28fe1e043c3824d2d4a25841a394e913ee1d2431882e929ba0aca1a3c34727a20c921a3c34d217d07be37486a1128e17ac126860d0baa08ac0f796a52bb20cac1a38bd68bd71ba430585eb205a55d2328c7492a2117ae37485eb2a821a822f5c6050e921ba4305860d0baa50e493584d1099a07043c187890bd60acc23492f505ea0a3c2148649851a5b922f5d4390c0a1d24374926b09a207041e484cd09a60a742b2d5f705e91586a278aae8abb0a6408f82f527523b622a9c2af0f39134e22e84d089631b84938417d938a2e5203ec07d276a12c4269843f2a6a55843f290730c6a132c2df817d0ac2154c044855d11d11586a9f85b28aa71c7c3f2843f0c6a16fc3e087b5044e425428c81790996154c271855d85d2554a2a9c5bf2156156c350812108ab52dc5728449089e420c2498e7282fb41cc21f95352ac2134c25887e50c6a16fc38f8553045a08bc3e1845502fa146222ac55d15e105f60be87e524be11522a9d073087e54d4ab0807d09a612c43f286350b7e0224446855301122234aad85610e3e42642d28a0d0c9112c6269807d087e54d4ab090730d920bcc3d080df0aca1f942f585950dbe1c7c25880890a3252bc0bc8a5489631c7cb03841309621924370945a896312c42b046498e3e581c2899605090219249db812e8c931c7c3e187232d3d17ae3f2871f0b82087c11185610d6a1b7c4ee86510b65159603e82f301be1b243d084d3087e54d4ab087e520e61c7c2f585c1043e088c0448561111a192436f85648c932234b0396b72c0a1a8c49045658fca170411187c313ba0bcc2b28765124219441bf87488bd741cc21f95352ac201f426987e50e3e16942f585610a3212c68e3817d096117ae3f2871f087e157436f87c3295e22342a9c40d025d134e03e802b087e558425f853f142a134c25e8a7b018e08e453b922d140e29a41738a6289a710fca9a956120e61f9438f945b055e283a03ec53f00f912c631384558706585a03ec43f2ac254d43f2963b25aa49ac839871f14f629cc206875300fa12c425e84bf14ee1a8450a868d0f92115426992f50f85134e53985ab0d8a12bc3698a6329d6146494b890907ba4dbc2ea870514ca23ac209833b200112c6539857114de581c2368413025e1f0c3538a9b0dbe29da03ec40d087e5584a9a87e52c7629cc9358a7b25aa41cc38f87b50f6e12c4537960718be11b42099293212201f43468df314ee196c15682c2896310fca9a907309a608b4258808889a741cc21f95352ac21f94128963b24d629ec25e8a770d1a1a843db87b515e216cc98d95a888ab1a9c35787c307ca298a107c5c10fd2132a03ec46d08a61b3c847865b14ed00ae0158a53012e287c35b8553158e01f456484c10fd22af41078acb28ae12f4560852515860bc438f86811576192412284d2841f154c563807d1592130422a407d80fa2b2c10784558a7a2af2107c02b14a61b24107407d8056294c04b8a1f00fa2aec1228abf0aa62b1c12b86b708aa1a3456690ab158a17ac55e84b7158244e4236881d118647d22f5c02b14a6154c5638257157e11543468acd21561f9403e8abb0d921adc04b8a1f087e132c3b39615156a17ac34086528ecf00ac52986370ec70e343a444558aa62b1c0158a5300fa2aec3eb845525961b445608637096e2af41c6876288ab154c563802b14a6515c2b88097143e01f455d8245157e1adc4868913122a22bc41188bf112a44e44aa89b115820d6c25b8abd081a12742358799083a1154292863705862b0a03ec9650056294c03e9113159901f60158a530aa62b1c03e8acb071656743a4863728ae15c41d88abf0d1a1b4448589171d32404455c407d8d9200ac529807d0c762af4107c09b041e1dda03ec7cf0056294c2a98ac70d921fb455f82570d6e025c50f86d51226242c41188c9122e042429e8abd096e46f4560857123ea11b42498ac521562b3403e877b07f11d8e16186528d6f01e435b87670eee2af43b18777157a154c563802b14a60e34a3e86528eef00ac5298553158e01f4a3e8ac30a4e4624565407d959a2b242a98ac70056294c04b8a1f06b60e1c55d8245096e01f4560476780f21adc564820f8aa62b1c0158a5304ae025c50f877706b60e341c38acb1576149c4d88ac311261d9c46490ab096e2afc562820f15811dde2a98ac70056294ca3e8ac3105e149c565865f0eed20be2a98ac70056294ca3e8ac30a4e1d2456546b780f21ada3cec29f0af91dde2928abc8ecf00ac5298abd0aa61d9c56346b78056294c2a98ac709822af435b8767a8fa0e343b1c53d15951ade2a98ac709822af4329c5251585154e0158a53012e287c12385b90a72148c29b8acb1586) (ReplayFast.packedGroup 6 0x258480f85fd18b6403c4fd900b121a40749848edd10a604447c893f307fa017c007885b26024c14a5d95fd05a60b544ad81b10472049c0ea4961922a5a546e989432419256e0888f910fe61124a0f494382523d2422b84612016243480e4915a006245480e894302223e440948f49122a40741588dd300862364427880f12ab113c165491591b221243fb884f101e04447c881291e92245430d8451130e15043ff48d982523d2446c8e51007609ca46cc8d9203a04a47a491db1086400a4a1c2af1fe124566e982ad24ae3fc246cc1291a363d2244ac007273921de26c80df25521a8242bc04529150446088829f2039044608882db1f8a0b440948f4919ce338c2fb829d1ba60a6c7f888951ca221dc8a288471092216c3fb885712320aec80785c90cda19a448a86410c861f3c399925c912b044414e8dd305363fc417488d91dba04a444a832491b306249d688d8922b1144225900313f6402a486d357108e1fcc9ad86910a6a4bea457c5f726ae112c4a146918bee112c1ccc06125b504461cc812905360c940888e5110ee3d2414f901d0bee07341e5829d1926374c080869105e90e66457829f203a04a47a49357109e203c14d8ff1064a1a441cc81012996402c0289205087e064c000439987320bd2348c29f203a04a47a49357109624040888e510bee1b2434886e9203d1a460078691228644fc331900f24fa3f121ccc3b1053e40740948f4926ae212c480884710b60444728887700760a0467283c1079a0bc401582e31f8a1a8480f800f0cce58344ed964d0b6a463436581b10eaa0e64943891e822304a4088829b064923a63908ed691b304a47a4803f0bee4d5c891884f0012203c043843f08a248bc80148d7812e037a088c111118f07ec9da411182220a6c14e81a882230a6c7f8829f203a04a47a4829d1ba6044476e89ff0312213c426880f10f6345c805934b065e1cec1b4411199ca0442457c29d1ba522560fd80df03f633949c1485785a20b6c42b4877814a028c8078e751f89215ea3c8fc4905f0a943d04129854e40741518ff1054a374c094901f105e394400782991f2256dca249002905f047c14c879d01be0a8c417832707960bd476e8ff1054a4fdc6e9803303123e4402f82d12da20a9c80e93db0996215c21f8bc2905f037c094901f0642055c0fe8ff520321e5c3ba882f05463fc453d8b4706ba0d8c5928b8705325a3a417c321025207f43cb90190546584c41092e28f430a8cab2479d85460a9414c8505a89215f2094c1291ca220bc3d081291ca20a8c282832710ee0134b1f900f112a0a647c88ff12b6e1e7244ac489281e406243bc129023e3942282c1291ca21414417d27b2005141646c81291ca220bc2829018905f52543c692728f3b0a9c80e4129817e18341518ff10dd209f409482a5054e0a646e9901d1f2200c402f879d200620bc46c818910ee0bd416893db10ae203c043843f2bfd21de1e686a0905f0a8c7f8860d017e1ba41528dd3054e407414c8f910f3a400ca0d83268f3b56dc8b191ec8253040413e86e90f3a3f1405182a31fe2339c67182a5054e0a6417782e91ba640747c8803100be04a4193882f01922054a24880b20061144b15482f9fea025c05f81cd03ba4064a0d90c320060e9cab384512b6e47b45de84bb27cd04a602f8031012e04040518265076223640c4938912ba29dc5348a631012203416987f1102e049c09480c904764eec8fe47a1854a374a3cec6e9274d1e0e21f80548ef7479c9c788490b924dfa3bbc0a321fa205c480930101a20edcb3d47678ece386c2268dfc8ecf113c22990a48ecb50649f6473dacc22aba398c4a908d11c8e4dd87db0c9a1954b8a46d3805a0a4c18746cf8f563722363c7d30e791ade7a8848b1eb11ad62fe93128d4f0a3c17a46a385ea0b7e16f82b28bd71e3c2f586308cb746ec3ac878e8ca7350462246498dc24ddc69a4137826e4802318d19d0f1d17ae3ad87591a1d176615295648adb00ec65991448ad70bd41c495408a2b1ab4aaf442b8b321d743f083cf0f250d3611696e083df14745e4405780ae07bc1bf4347870e0bd202bc6e90d420d341a380570fbe170412b86050e9254d21a6c6e903de0d1cb7782f525ea015c30287490c1a17544a385bf0d42132c4c78325065a1e043628a0d069a0acc146863128fa54d21a6c4cb01fa10ac023806b200a2c8a1a3c6e900ae07bc2684209808e069a02bc20926a218143a481ef0dd24aac02b860b068e0d3423480950c161f7c8de84e50c1a56340a38328869b082425b85d326a21f7c302874903de1ba495585c104460704305860d08ba0acc5fa86c70a2213921a3c20926a21f7c302874903de1ba495585c1044608740e084b70c1a174c2e8966929c24f9c00d834708ba10f415985110d8d0d1e10493510fbe18143a481ef0dd24aac2e0821d0382015c30685d5096e4d44a7093e70046004cb3487830fbe46f47318d13252e46aa104c6050e9207bc02b86e90c1618342ea834707ca50e495584cd03821e0c3c4834d08d210ac04d8091012a08241fa825e88571e649f2829d2da10d3626683e509a610ac214864905650d2e398873b0e723e1a1a3c6e90d4218143a481ef0dd2256c0e042098f0617642ea81c30ad615b425684ab17824ef428a930e83df1ba4302809703de130c5e286a083df))) (q (ReplayFast.packedGroup 6 0x4e3c33386651d9a05ac78d45d9959238bc22e87650bb248bc7854ac988ba0a9475886c90eca176478589fb2d2a3c6c8dc8f2c8bb30ac479586c9089a0a9475882b10bb23caa3b2d2791e160ac479582a51d6217dc2058c931e26113476d82a51d6201ac1798017159238bc4c58f2d0dca1d92564c2a51d62010c1588f2b00d60bcc3648c87008a28745648f2704f221243fb86410c2610ec0ba923299270a947588f0b00860ac479585f70d924f8cac94765990e125c2468f271e364f0c33a84a918be1d92634c9fb1e353186030803525b643949ad88470a6a58ca622c19325b530466cf82b11e551766a81829d1d85116621f85d91e1611647898c1111ea1fcc42982ad053a3bbc761915712d255c42858bc11e4530461588f2b0bb23c2c22c8f130c320a94758843f0bee190c39d82ad1ddd176614e82b11e563b0c1528eb1081602642ec8f2d205a3bbc021843f0e7656b22ecc099087e0a947588aad1316122c71785d91e352f0e24c848b1c5e58fc78d4bc189c22ef619881108bb30114b1f455d9a622e52176c04d28724ed430682ed05461764a3395410ab92b2e52a8eb115963b0a5cac2a31ddd2c9652a8ae9a8923ac2565c8fb05461bac777478394aa1e0c7584a559d862b2c52a8e2f15b604a47854adb806a09e442487f70bee186c22887ff0a8250ea52acec3159600d413c884b1202213c40c8847114a17dc52a8f2d159a5b8c7854acd88ae27ec62d8f1a9597186c02f803504f2211c3f980791e261b4c225935b0a6a109252acec30bee2952564c49509123cb478d84a926d92b0e56191890dd207044a38bb28e7f11842338d9f0e7e3bbc561d3d120591cfe21f846108b63c4c03082a71e16064c6628eb08ce71b846438ac322020154ad29249264a244400a8673182250f439f91aa95873c2c22782af1dde064c14f82a71d863ac402f8cc494ab00d402f90e5109e212440787f714aa3c2c2278abd12aa4b6c0808eef1586150481689791e561b84abe4ac7aaea066a562c60b26392b0e6438a55176624c47858841089e52745564a5580be182c209843f08ae118496d8f131e5615049ad48418cea156ca3b908d0046138c52a85d50f0e1b9498a46d980c2318497d466184661f0425a46258c0a1b64330862510812b060638a2693875c0c06383b31451262689989b7289d1ea6105802a8e0f4814b6895f320c91a0e41084d084cf099c9bc4431a3c60d4a18fc0df06320c7c1908017064e012c0f581f302ae2b0413f8ac313120a9c14c82a51a4e15f417a945913861ea43d680dd015602c44f593490d062b1428987070bda502c21884ca958b11a425a84ca95870bac14c81f303fa2b0c3d686c50b821332561c0171cee4fdc1724ac1a4f60c7c19082a7054a0a643a4857d038255f20bdc17b06a12afe22785fb0bc91d0e333809f057519760fe93b4864f4e5c0348281064e197415782b12d7215f2193c0bf157e0c9c93d82a0864f1d0c55f806905022b0497e87b704560f7c193832495830a9493d857c957f0bcc3a1806905022afc56082a51a4e15f2560c069050202fc159832526ea0a842ea9322957f4bf43db87b104560f7ca3994950f1d1d0e36482a3055a4d040348381063a1d0c6488d05181e2afc01a84532b591d0e3d887b70f221ef43a192fd07c2088c1ef8ac115b607f42e09510958301a45608df71586186c5f8873508a632a4320924d28992b0e6b287731ac12b0656087351946308c55a8d61006a1ad2560cca91ad2333461480350cce1ad255fd0e11a112af6301844f286d2aee158855325e92ae608b8ab7a282037c0ab9484956b350c6b04a9b85e64efa2e3c4530b96171c9b443bb8f921f5c1dd4857852a5c4a369cd9f0d223c4a28bc09710ad0fe616d82b28693145c3e142598fc209620a1d50d1f25046e0a1811b0da60d244f5425984b20fe2529c1c309c5287e33a9248940f08dc11d8a6893ff0f6c1eb8b1693ef17b436180f492fb4d246694965914e2ba406f495bae1e43fa438c67324c117fe110822d034d0c9e2bc94728637002403d9122857f008c00982bf1db102064b2831b01023cdc193831f063221c421f85ff1faa11444be487181023cdc4ad8f8d064e0c7c7e683191f863f8c1cb897c864f0c9c9e88fcc864f3f8c764835b06360c9c4fb832f10e127de27a8d5d1fbd21c64ad8f8d02024e24404885301023cdc9ea897c8637256c7c680811e6e040418d831506423f347f18fc31d920cc49c4887128c925f61538fe092c31264abc495b81020a6479b408192b6020414d8f8c92b73f344b08fe112b625f46e1497f80a248124bec0350bee04042298193280925960908dc292c3020414f8f8c922b27fc0c4891492b7020414e8f8c810304841408dc327a202047f14943807625342e691fe810304047e68cd7109e203c7c6805f0326020248ad1510001243617a83f305652366035845901390446088891483ab128c265411183aa3944088900b0253115c917411182223e440ea8e5123b6407430d81291e92258480f85fd11b221243fb884f101e211c3f9841d25723c046e98cdd130d07560ea92b91ba507564a181291e9200ec4b0901f0bfa23644258901109e206442388a510a604447c88c5b201e27ec80593f305a207540b58fc483ab338c0948f4911b2211c45289430076213c40c884b1202) (q (ReplayFast.packedGroup 6 0x2b34247860f0916427443690d52572384c01a8bc30326413c18e8f210ee60c4c80b86f50a8225325e1cacd091e122c84e860f09263a6c2fe8bc302520e648594bc3887e48ba436cacd091e3c9428090d48c1f2b34245848f0c1e4274a248f828c1f2b34249848b0c1e3dcc73d886d1e0e2e5608f831e90db2b3424584931cf65ba48318b9505464fdc7eb90a50ee621b47ff8bc3054a37e25e1c0df206e052403c818909ea425c5e181a914f52f0e2cc814690db04ac37a886c972b122c249811f1cf5183e56684931646013c3078b25864e04da307cacd0c1e5124756460f964a183c2808f86964b124c86e8b23a89238f2566c685159a3a3c72f8b2328923dea591cb23159a3a3c3428e5f0bfa3a3c01d90c721ca213c40790451d1e00ec95c8e090b9e42a422b95e70a023c5a591cacd1d1e126c86086851cbe2c94591805323d6512495c831d218e17547bd8e0920e21dcc8c9884d110e13a485d958d2376573c0e6859726e20efc1f390ea964b2b3474786851cbe4ae40c18acd1d1e1a1472f8e091646579c8f59449087e115c2f78f7b073242a2591cf170a02431a574c2a50351057636f84d0826f07f4574815d027204dc9d54ae983fa235a566d0c7159a13e48604acd823e1404a078f1693ef025c17992ba804b00944fb42678802099a2bfc5fd0afd2b2e2fd967692ab00dc4aa4877956221da564c65f0ec51e0e10f878295870c9c85e49ad864e26b239fc7df0e7d0bb693d82ec91b3012446c45538562154a1a6c7b90699291e07b960a8487291c2dc82428d7f2ac4a4540f58d7e03d2558c2f30da50e4e12485b915b2025ca85433987ca2c8a185c393067109be137830a95434fc4b0b4a5587be520a50cc9bb19a1264630094b4926f1b8ca3448638be64cca3e3c3272e211e9e4dd97148f0708b4b7647659c662ab472a473f8eba56621edc3db0f8e1c4c3d347318cae2642375c237047208ec50c46d380ae4faa339ce531542396c0eb8ee88bb319dc91c93468abb460c25a450fa2b23b4a22cc09709a10d2608691550a1d07e6196957b253507c608b963e83d30ca40f49316823b4cb42ad85e3107a138c08e89a883a717640e98f2d03f23c2c2ae8eb103e211640e98f2d03f23c2c3398f2b0692367c08b8045055a0a747778ec30c362f0c4b843498ce63cac2ae8eb10bb201e41a48eef0e9206a439d8193153a1b4c9ac88a28da701e42ec81d31e5a07e478594a91e3624c45d980b10e6231e2339c55d1d6217640fc8f0b05620a7c1578d9f1d863bbc02f8193198917660fc8f0b089e1134608455d88b207e478581d31e5a17ec1528d9f05323b0c1538f2b0bb22e5222cc1f91e16010c01b8eb1054a367a135c04d2ad9074e0fc826b03a60bb471741d384d61d940e981f91e1609ac1528d9f285e157414c8ec283a709ac30681f91e16074c246869f0cea3c6a135c459023e38bc0908d9f1d6207e4785826b1e56114402b81f91e16074c34f8aad0cea3dba135c26b08b204843398d9e84d71cfc22c81211b3e3cac375826a88b307e40e984591c5e2b0cabe445988b2367c75881f91e16180c02181d30f0618149f58ecd21ca211c3f988a50e7e07e478581d309960a7c25186d31d863c4c222941e8f073cac0e981f91e1611646cf845115862b1a22cc1d308b255f471787831e26134c22c82b11e5607e478581d30d421e86935844d03351e0e0fc8f0b05623cac2218eb103f23c2c0e98aad06fe0cb424b89471e4d1b4e0fc8f0b094612a478d848d26a907e60fc8461263607e60fc92b91b3d15fe24980a523ce466c33284930ada15fc8ff41f99e56114c08d8f2d03a607e450f8f1a83f3046c796860b03a61e0c02c806100b63c4c3698f2b15963ac452a9357108e216c48c82d1269618cc140811b1e5a09ac1ad860b08ae528421d89890f8a218c0fc47839e562b2c75885f7188a09aa375c35b00f23cac0d487490e76064c53c46d3a7d63b3208dcf2b023609ae1a48eee82373cac08d8e2f0be200c41358eb105323b0c2ecc4530dd646a4165426b8be200c49ab8847109e212c452881912022b34789824f8e76064c49b411b9e56349c7588a5504d6013c0e98c87023e58fc93180dd01be3c6c76680ab26ae211c42d88a112320e3c168829b05ea3bbc12785d90baa046c19445d980f2448422b81930da50d26151829b14aa3ac20fcc0791e56074c77781a90e921cec0c98ab083a71ba479685d91b3e1e0c78585531e5611443d08eb103a607c64c58e2e83a71e0c2ec85531e56367c3d08eb11e16114417586e91e5a074c766816b2ce63c6a0e9c7830bb2154c7958d9f0f423ac452a82eb1e161ba479682f30d92321c333938b115e122c24a8bc31e261b7c37780df1e363c9c009900703e207e40e983491aad1e0e2ec8d9f159238bc3c18ecd0dd23cb436482eb02d63c6c2498665271e3ac41538acb85322c947954ac98f063b3417992628f071bb479586e91e5a199c2ec8d9f0d922b2471787831d624e2c457849318d23c4a3c1c5d91b3e00c43748f2d0dda3cac2f8829905463b0c3c18eef159620441654ac985d61bb47958ae905e6013cb1f8f1b114e1ba479686670bb2367c3648c8714aa4e2c457848f1e263c9c319934b08ae10ec0bf92328ecb0a9c79545d988b217647898c932d2a3cb43b282a51d621b24175922f1c5e) (ReplayFast.packedGroup 6 0x114402f915302020dfa17ec005031e020415c806900be04bc9af93b9064e312462884511a7a1ba49c342b9831e48e417e82b907230af460642ffa7720c9c61b42bd82424a9215cc005031e48e417e82ff01021a14097806907c20f541f182ad175e303c6038bf7181209e4423884d10b6221c9dc832706262ffc60580a307220ae458a82bd05aa1ba419d866d16620eec92e42ff98460ab467a42fd8102001420f812f098a3414651804321ca211c43582fd274204ba17eccc706b601a466f82fd06620e442e682fe898b131408092a5031d13160408005025e0d6c26285530bb20d6c3d887bd0e961cec226809b14951766002939e8aa70f8c1ef922a898b0d6c034828102420aca206c09707c60f7c0794081831e001409782a5054620bc97a8101012e0202163c05f006e17d430d845116e9020630683e307be0b1c206808119e91036034805f006e0fec13183e307be17d430d8451010a2024408869f11f6198c32188450e5e1c240798cf8858f0f8c1ef84c4831f00141f183df031e0b1c15282a3105e4bd404b840d098b0204606440d812e0404034861b025e17d41ef803700be11448c28085102223ec321872f023e43ba163c069031e186c09783fb058e0a849af93b9008609e419388471096314461c8c35189a24043b986f5050a4d749c042c7825e063c2fa800507c20f9401e82c71a0e324424c82791316212c6e0890102424bd4364913f228632ec9b38d00858f04bc0c782c7194e1134097818f0bea01a430d83fb04c600f413c884710a621243fb840d108a190c3848d68881b2ff4034818f0c3604bc2fa83e107aa0f9433182c9199619a4336840d184e11449ea87ff0c821c4c500440d825e063c03482ad24ae33da163c18f025e0f841f282c70cc6199c1648c8b06b311344c542c7825e126401e818f0bea0b1c481885f28490b1e097818f0bea12641f083df290e1a520c7c005025e34146b08ab50bf6063c651804321ca212c48082c7231e3592163c12f1a263fe20c7c00507c60f7c151882f19ea4bd404b8081a5de03ca002c2a7055e0204097806907c60f7c64782b1180e0014b6f8955089e202454187f310a6116c64b957112d20cc46464005810200140978ca906b24c6484f4081856200141578081025e09c461484f118364c641924081825e3164034812f0c0610346509436800b344c31b812f07c20f941d893b902920a9c18b88130086180c15782b1010243943428847109e214c43588191576040404b85530932262ca5d80cd013e0b1c65c818f000a3022180c2390989063e24c8603008643944278819196e063c4e3823926f50016034805f07c60f7c198929f050e17242e586b1271e0c040058005196201fc3118a808aa704bc27e8c50898b126489f94792602271cb3d85910f92009c9649168831f180c02190e5109e126440c884710b632dc2ef93012a86271a040c12f1a264ee440985530ca6180c02190e5108e216c18b83b10c6e01a4117822307c60f941ef89f90c0a176455d81011822251c0408bff186a30cc61b8c432b220cc454d8919031e131458b40818202180c02190e5109e20646a094bb173a02024fcc44f184d194e556865305620abc4fc46538456459435089110f1a47bc8dd865293f3180c18b806907c60f7c6268ce1184e311cb57943b286e07fc19881830202031c4fc865f15a9204e15882a7025e344c6188c6b102632860808aba98d7125c24c8ca1194e1bb44a3481380d20a9c603805f007a0f841f28d2724724d9c6538c9b2af2204c21f8445094631ac64b4d27854e00f40348c0719164dec1578815191e202c4aa4d17889e471265cc12f2d5e32e2689c327277134264dc874a99cf0b94b6895d299cb1f5cb004ce3a6f6033405082d699bb1cdc9e94cd19c2a114c8694cb380be333439a8cb2999b114c7484cb3a352348a649ccad0811321e249914298f3156c9f2486188a221820edcc7903b607647364c79a0fa41e2634c23b2749304633a93e897874f94b2f91a084630ff41184a558b1200aa4e4c9c914a919fe0b589d50cfe27241a687c2951b2a345e84b258d5e0b62591d3c500120a2a566c3830e91253630c84470c8521b61de813713f604dc24d894d0a0221b485991eb2d2613a4857494d93f642da436c9fb1e1d0ef61de8b2288475a4c87f8013002a59721dec137077a38ac4fd8e850bfa4ae421180611b01108e4fd8e85084611ac95c91eb2bce36042e9843f006a4394423885b0fe610848ab84250946172434984851c96027caf782ba8847142c2868e95236a17548f543bd8bfa04dc4fd8e8525723604030844903164b6a1ccc0610892108a09bcacd0916124c0548e7b0c1e17f408d8e2b2bce4ae421f84571d423604742803500c2311472e83131c9e1bd418e8e6d0ee625342a092da8237140475040a982362b3424580a900962e8208dcacd091602a48528acd091602a408d85011e0d046e566848b015204bc09b886c815321b430785fd0152359495c8e1b023648bc21f8457073242da08dc1830316046c0fe96bc81531404094886d164a02a495c8d9a8153183c4368b251e1e013c5668061077a049401a826107fe047ca458ecb01524d3c8c943bd90da44a43078b2504e24ed40e682011df6464c3b9884d110e13a41de8f1f071e46bc94b931706552c960278b2490db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfe0908d91049e3bc422781cf1dfa047c7128ea9049e262c778424f8202073c77e8121023e3644712803105fe10fc23084571df63bcc2f88061049e3b7c15191531d510bfe08f8e250242364401882ef012e04040e78efd05fe29b402a8b391d5209048fd91e711160ba44279181161220643578ce285ff0bcc5af423385323ad402f8960839f08cc6c896950466364415c81cf20f60b3e02b8c10839f08cc6c882cf1c4a073c77d82ff08323bc437481210603113456342ff846636441528ea9087e02548878aad1de10b3e1198d910573045c37486a101be55f4b38926b055a0a74402845d099a55042b242338466389493d8d8c8467073c77d82b91de208cc754860d017e304483d82a305323b7cadb8eb4857308cca248ea8846700c40e78efb0bee3734a118847109e21243f9880f0fee182c1158ef308ae104a117c497155908ae97d938d0a6a4f4a111c9fb08463bccb3a8ef6839f2b14371860518220ac414f82a7039e047cabe865f0381073e778907b1b223ad42278ea90c06364402f85e5055e064c76f41a38336025c535418f811a068a096c3dd11e102160548f8480d30234049912a805f1aec99b400580d20a04193802f010a0acc00282b924f1021615c8055000900be151802f05721054002402f845e02140e78085045e00140298049009e00bc3648327000a01a413186e9189a35846138c831ad22fc402f88e7108e21243fb942d089634e44fd8d4707fe02943f8812b025a338498c8d50810b08bc364800500a60124027802f002a004c15c83e107c61a1411184bd059e17f48728847109e212c452881912020bfc1158667227e0c041878085072208cc0c78c2c87230ae40029353090908ce09585fd21ca212c480913f108e1a1419382b9000a04dc1c8888d04650e4603483fd00c622bcafe8bfe86030014027801300220ae403482630bba1bc42f184390462121411942ff80264d92167c685064e0ae4002806907c20f946188c0718aa354c9a1805f059e0bfc8838c8a85ff23fc40a88b305720014034826301461fd462d83fd193627ec64b42cf864e328c034805f10163332111c327000a014c024804f005e0ae4034826307c20f94a0e84a3044630c46038c5519464d0c02f82ff19364d9c4fd8c8b192e028c1fe929084470ae4117941d0d920014024804f005e004c1f083e50bfa088c87282cf10921dac3fb85a7039a0e44180910704550e46193806918a20eec6244301800a012401785fd21ca212c480913f109e206442388a500260b3c029804f0572316c05180c907220c042118c18872317f487288490fee211c3f984a3064e00141ea86610722108c1ef8d6509ea35321efc069285a22bc03f96851a590f562fe8327000a01a420e89fb10da35241ddc61b0e1618fa115c5fd21ca212c480884f1032211c4528327057200146198cc71812316c11542cf8bfa1a14193800507c20f94872884b12021a3c3318ab50cca199c1678c090457330c45789fb1981088e34287b10f6e1e3c002804f0446014c1158205057200541f083e307be104c2ea830f07a60caa1c8c06900be0c9c63f88f718e108be1c08391000a0ae420985d100220c9c11787bd25ee2f2428f90cb25e90e46002805300920c9c15c822f0446069497b8bd0864f001415c931a860300149f08c1a85ff0ffc05287f885fb17f4a1d42c7a8920aca15cc00528920014231846100d20a04159838305721ef40028457045e147c94e8aaf09824bd215ec52917d50ae6002846307025b7a150c6eb1442284a119cd291a72124c61f418f98b631d2097c08d012600b2042cc35001e3382040c603007a439442784991096240440c884710b652ec18089c6800b0014040808527720c9c6244085800a02140408c23054a328c09780bf055a33d40c78ff91ac22ad499d86c925ea4bbc206418f800a021404082bd1845020611982ad010202140c7812e810308cc18e808084670a8417f82330542323c09782b906b233da15cc2a1010a0e42150c2330bb20af411982a1025e01a41f083e5058e0bf424c8f3f26ce332c15c827685fb00f403482d38c3625c2163c03d00d2186c653849912e10a86034861b025e0a849af93b9008609e4193884718a230d4429833116450ae642487f724ad08ce0428081025e0a94190818f980614246144085810200140978069006e017c0c782a3105e4bd408082b908a20b1c042880910a64f5418a823285730c8463f85091ac908ce034832104662ef467c42338a121cdc633418f825e02040028069031e0a849dc83271892314461a8451072e0c7461b418f800a107c034805f025e01e40408281031e1144119810105660c74499933e846704bc002841f0102063c119807900d20a041f2890c846701a4228861b006e1b244308641093223ec4289357039f1ba4653418f9946063c08081ce831f063c0e7c0bf25ea4a943648ff91ac22ad49c7418f80d20bcc68b80bf1ff2125c4a38d5881030014034828101020ae403c82b3000a063c0409239057201a409787c104660f7c0e78ca30dd250d40808abc839f063c342808124720bf400282b900d2017c0978037083e0fec3e0823307aa0f7c22883bb17f2324464580a30dd250d40808097010a520416392431012203416982d510a657f440b8e5927aa05a40648913140e073c10d43bb80d2) (ReplayFast.packedGroup 6 0x34fc6b39629265d11c630188b0831316a40c484b716ba0d646b5860d1822352c1768c53091a11c2437c5ab0b522dda0c4c5af0b562d941ac8d6b0c1a30441768c5310de4d446a582a5185616bc4c7859506420a8c6af91c103a633ec2488189153d21be2d785a916cd0d6643788ed1a9627ec6928359195609ac6298499095216bc5ac48ed93920d646558a211a4a17ec458848b12a6314c45a889d11da047c18f81d2944321bc1ac9415195527261ac8cab054e359c21f83591956272461584511441292e9e79105159521be1ac8cab1a7e21bc21f8a4b1ace110c5104a4b86b258da510c0551a4927f601e842690df21bc61589c986b226661528caa90df0d6465585af0b5a018421088a9116a2664629886f12a609ac6a5486f86b232ac4cc8c53009a21bc69249998b5e16b403084210fe622641ac8cab0062109c238d4491a49109e2fd93ca86b311c462984271a4a262c1ac8427089e3492238c4271a4a0d6422784271a4a11c4423811f114a254c6a5884f10be51ec24a8d5f023a260c49844458b5e16b403084450841254e245963888e30d6401a9412884f0d6401a85fd084e314c89891db1ace16bc3f993d9025234fa213c4272a7e359a213c3590b5e4d5c42387f3114a4f649e78d3f13f6352a1accc2b036a30ac2388c53084e0d64692442788e2314c01d85fd25d2359c4a98d4b13f634fc213829d1969109e30c85af0b5a018c872944b084d254e2388c530b5e1ffe9e793cd117511c623892b91a4911c623896791a9511c62d785ab0cca122c2388953117516de16489c90ffe176c2f181730b6d1efe350891107a24baa307c60f297d1c967a684991eb11c1e08f957c8d7741dc0e745e18e4a178226fd45509b912ce3e189a10966132c35d87bf29fa137a2d8c6e30c49094e4d8955d28c508262048493093213a48454155848a57b207bc157098e27f4156824b01ee08b42d840f793fa03dc1048a4b02aa288412585970f8624c2104c097002e004400d817103ee44ea07bc9fd011a27f41258097041e2a2c07b85c10f5a4dac8d28017041205540d3899902de0114745802d096a02bc3834155812e005c0aa819707c903de1258097002e08b403280f704a52a2e15689fc9503025c00b8093011a0f92525d27913f92916aa28086888329142268440948b291422484471bf12916b7390849443055c8374a1386b61d22508c389075508260ba824b07ca08248bc4a0d844a4fc2406c7c9242105e638f86c5228e10a43cc8179101a59aa36bc5fd0dae4392503c01705ea1b0ca1a4a0385c20bd24f9c9f31e3a074a13cc27917152806190831d056527e69ab8f348e0f1c1c17a49f5805608ec11c8a2a88374d5c01a841a93df46f4a424005800a342233fc0050cfd0476002811c9083001442049eb800a2bba4bec00512f91896002862493bb00148ca41f5800a07d24adc00512b52596002896493b3001466942e3800a0b8a33dc0050cf5275600296f693a700149f640db800a036a05bc005016d27460028b9e8abf00142af4973800a25ca4e3c005258926fe002909a83ef00140fb49b9800a42fa4d4c00513a5268600293728f0700143c1499d800a5b1a4b8c00528e9258600296da890f00142434679800a19e24aac0052d49240e00296b691ff001457848f7800a4c3a478c00528312236002952490cb0014508478b800a1e2a42cc00528811ca60028728905f0014a184817800a2192409c0052525089600282248c57001431545e1800a1782338c0050ce120360028aa29013001450647ff800a27523fcc00514051fd600292588f8700144f747c1800a27aa3dec00513b91ede00289d88f6300144e8475d800a4422384c005137d1bae00289b88d6300144d4468f800a2682336c005133919a600287c2846b001411a4661a8a2571c2928aa68cb71664b5481c083d700140f595b503e60892329d02109ce40922efc32124dd176653c863b14ed0de614f83788aa7092caf04535848a1ab407494a31361147e9ff89e324ea13160158c9d17dd107e17b822287db13e41f64419847208ec54580971489103632f8baa87f700146698a1087cb0014125922687c700140d4809314210f8612b885887bf2a945f943d58f1e1d7432d43bb89fa0e4627f81d2865704ac0eb814c864f2ac406f4233a69644948f14223a9b20caa0e7cdcb1de2073ca9f8efa839f0c9c7548dcb1de208cc0e78efd072236441118ef907be38948f3857f108e0f5477a87f313f60eec77986c903aa4f621efc2231df20c9c75483911b2200d40e78efd0bfa372c7788279108e212c1ea87f3120244842e981d30ee2447c77a89fb22e25a047794223864e3aa41c88d91006a372c77882231c4a09e41ea922e8447372c77883271d520e446c88035039e3bf42fe91e7108e213c42587f3114a206448083d518b6088c77a43d590921fdc427880f108e1fcc1938ea90722364401a81cf1dfa17f46e58ef108ae08ac77943bb872236441938ea91b963bc44fd88af1de50e466e592b91de10c9e6e594491de10bfe39a81d2849f50cc4234233846604040e78efd0242047c6c88e25093200c4249849b1de23bd477c89fb08463bcc77b824f1df614344fa424f839e3bf4119811f1c4a1264a9f8ef08467093c77881211b220bfc193811f1c4a073c77e810104650c9e22882a71df5)) (q (ReplayFast.packedGroup 6 0x16ae033929a87cb05cc1f245a987064a322cec2e72925152e2a38a1489a72d5c51e807f14f511e622e806b143911ce04b8ac288e33e5c5ae43a58dde19a213bc5192b36146a10cc2f32a3a1a820c4c4a900d609da08ec597037e0944102409f98be16f4334404d8312086408e804d0a0230ba026c09f043204740268c010557118caf3404d8432047404f9309189606240268c4f0bf2579c21f84570e6a31044a6911108e1047604f8189009e476c08e92b9082a512421f8457180a595c39a850118ae31cc01a94da823b047c08e84e90311047604f92b923b604743f995e7087e115c1558c1718490aae04f811d0fe60aacaf38457087e0c7c8ed804d031211c469d83a51a6d11c62d785ad2c610e962d685a9265e326439a9193109e23442a584f9030654c469942ab813e4ae48ed85ad183a353c97d8d2f0427115caf3411d813e0c7c95c91db108e047460e8d4f26ae327a08ec8f5119a211c04f92b923b6013c02681892bce43fc21f84570bde084c08e91931ac6093c69d411d813e013c87f85ef2bce115c18f814923b6062408e8c99049f1cd44a642138b5a16a461287350a9613e40c195311841027e0c4809f04250476640831f1949027e0c48471074a11cc269804d08e2348415581890b5e16aca98809715860c7c08e921718263254688809f0cca093c23c447388e6062226cc11f1305134e0c48471055607f41d2c50118d90c9e254964901ae50742df822486370464a0742ab843211c461e424fa25a335a10cc21903120c9c12784fd18fa579c68c424f863608640268189074a13f412795e7027a134c688855b278e0aacb59908d0bc61bf438087f528ee4a542de801317a256342ce83d124c9134e2d7866509264f3c45288fd0ffe3254190918f19fd093e27e85010b5e31b402a953f0846315c93c965718ee30141279356874b11ccaf385010749119e39b8942874b104463d432789f2062218dc04d08e2348410c804d03121404af38c84843311c421f804d03120864690845708c234ec6b1932f0be61cd4154c7f311ea253210cc471087e06242d785ad04320c6c154846108c634dc6128061084222a445a93cf1a8a595c27484f923d6353cb498d5a85530c6c21f85af0b5a343468e8467182600c40308421115a204442882a91826173c67642a98bf20aa48a28c948637115c22d8d1c843311c421f81890b5e16b42d487350432115c22e8c130a0213a427c8c6d1a2a34641558d11279e22dc45988cf0fee152c6918193195d0aae25496552d6a4f1a10cc18908e21cd431b82191a1a06242d4850109d213e46398d2f1a6604f421191eb1a56175424991af16ba16cc5b042198e6a17e421f932f0c324432026c189009a13f410c404d8c1601340c4831b18220aaa18dc46108ae10fc18d8501283631ca18dc60b264616bc2d6831b265e10840308c24863722a43f988b511ea19bc18d844519910c6e30c85f30c161cd431e85010d92506c9f58c5c85571404a0d8c768433013421f85af0b5a015c10c846708b6304c6868061084222a445a86e127d6459465f866f1a21086602681890b5e347439a8219098612dc816874916d5086602685a9043240b43a48b7e843301342d785a905e612ec3508be31c4e2f92026d20d03120134109c4fd09f23462026c189009a4834193805704320b3c1ce83a506b2204c26984fd187a31b410984e91a2a1ef48da87830e4e24dc1368d1d063632fa109c4470892347460986e105561b4c1098c9489a713f468643a5873a015c1ac8219241a06241d289bf08e711c42748d1488e313f40c443a589fa31b21cec6e50f0e1a821acc6db28cd0c9e90682cf031213f468842198a020622109c03b197e344447688dc836b1f94507404d823e1ba402680bf0d0a4ed435087a50b56084c10c879f0b5249ac9048bed22c22942026c6e9036a4db48b396412c7e005402686a11222037c21582f52da20a3414d91aa836b4ab417581b509b22ac406f847110ee1a84437839d074a196a0dac1b505d64ab20dad6f1064d06261ac8d6b031206d42378c5288e32ac4abe446f8dd21c1a13bd41d18be16f439441b5836a32ac13b8d4b06b235ac3068c10836b06d466783591ad6111637486d2836b09dc6a581b5185611bc69284711a7e11149c288ac88e306d4615818906b235ac041900d095232d400d93f115b6359a237c18906b248346b5427783120d646b58277241a349213bc1b518560d646b5848d08e622ec45286e910a22264a178d670c0a0a9c9f58cab04ee333a0dac1b508de314a0dac3591ad606240da806b02321afc37484d288df0d646b582b11ace11bc6a596951a4a0a94655844d08e11afe08c8a1d01ee037a0dac999036a34fc1ac8d6b2d2a3494221932f115222d42378d4b08e219bc6299671199d11be1ac8d6b2d2a34941ac8d6b09ee139c237418986b235ac0c482cf1a9511be6aa88411abd06261ac8d6b12a634940c48d6708ce116c30286e1185634fc22288a9116a4fac3378cce831322c4629843f031230ac22e96711a7e333c18dd32f221619ba0c4c18919560c6c667866f26b222ea18dc1891956254c69286031162314c21f83591ad62ac419386bf205a07340258cfb03a611bc18d891492a722c4629835924f635aa476d12d0cdd22c60c48cab087e0d646b584711a4a5a5422b84611856) (q (ReplayFast.packedGroup 6 0x9dc26686a10836015c1ce869f0ffe1c7c1ac8675231240b4213906101fa15aa213c69f0cea0d641ce902d20c2256c114856884ef13042fd82770986154441082f5053a166421345fb84ee0ab42fd878d26a117ee26196ef04ee130417a829d084f130402b93512da61f7ca3842778986109c02b86e90da64d441ac8c1126ee244434f87df0ce217ec3c691a50b820bd410e822129c2281c95787490e5a19ac22b82768cd71d242348bb509c917ee9a887df0986015c37480170aa216645f3427793aa09da2ccc4c3084e1d2420d455189860dfa21ec09b10b9109e3718605084e130c9f59271087a46942e0822105ea0a7c3cd443d89861b8c32f841a884f1b8c3ef86a08467478c288823288374aac350441193421ef4a874363a3d2492c398434fa7561a5c76c4349848e0d22180c0e7021a46b492a42898512102217dc5fd0ad90a2639a81371d1908be117843f08c2118c22b90571bc60a24a248f5a8513032c0c5841b208108be11792b91bc508bea9f905700f2483482c80cb08a6062c0d48749152a2a74208904d084648bcb7984931cc1032e06596c11dc208bc77686e9128e5124196422fad823b84383822f019609c41448e23023e525419642899dd617c406596c11dc24ae401d8d8f26ae0d3c423884f1096229440c890118b63b9421184111dcd08beb60953f1dc10756224896883231134556418988ba0622065c22f01963bb439e8e2305f63b8401e81d503223bac2cc842711361fdc2fd83b105323acc30d86430e6a446a0c8c2a703a9032e0ea836303aa18346088ee50602363c342873d1c460bec7708ee918ca166421e80a52c3e228c40d80cb1132229442985f5007a125c30d805f10c252ac9ea8289032217943e7810302ca1c4c35786db0aa219ac23b42fba8920752117c73d0ce5075677487bf0e7a388c7538ee9100a3bb42bf8ee513f63b8c0ea86c90dda3bac95c88af1b1d07564028eed1d4e1cf47118ee9045e15fc77289fb1dc6479c42387f305f63bac95c8d8f29964f6408081d485f720147768ea70e7a388c774822f0afe3b944fd8ee307fa479c42388530fe617f4130829f2c124ba475980151b1e4fcc310957105f6577c1cc42fb865e216c3339301108a0e3c17d86f1061e3b3a402d20d045f3a9c4028d8f045e3b842308eeb0bee0d3a117c43f1d4e1cf4711822f1dd10d3e21f846108ae0d3a402c43f0e7a388c753830108c63bb44c58ee08ce719cc3d4459988a2166239ecee90e7a1efe27b8ee08e7b48bc0588ee523b63bac774846308ae363c0d48ee30f7e074c3a487350e7a4bec285927b1dda123c3b88aaf0e7e2f823dfd1db1dd6115c77184631b1e1cf4b3a92fb1dce142c26f473da3b63bac2318d8f115a21449ab8707a8923a9a058c0b10e03013c8a74599854a363a21ec2991d650d8e1538eea86030a941588eeb2d2a3b841b181210dd21c1c1808e228863025c00b85d10bb6215a1b1cea7087e015c15c8c111c462bf4772434f9dc6318477542a9855259d2162c3c724ed0a4e01e8037008635ba0e2c4c5038a47a42f682c5249509b65b58a6f06c62cea116c245047e29a2103d133087a18bc21841b982b61bb40dc415b87a2056a0dcca1301a5056e069835b0e92034c3ed835b0c9a195415387230e8e24441368721100a1efa069c3d101a5035623195ae81a749ac1ad815b06b6550446880d501a60bd4374962281a7132487888f301a632f410f822d21da26b4103415b8b32234206ac8d106b60f4439e870101aa25541a7829281ab0f444dd824d0372132487880d50416056c50c470191a20d6ca2787008e7b23441ad926b2c4616662cc873c85270a64a7692c303ed05ee149817a91a30d6caa080f2885b1bb421648cf824224fa45bc38d012e462426548b58782208222fc25502ea0e2cb2d845f291d1f0610e894486e309540b9837080cf019403389c68a0b1f0425f85048f83025cab0450585d20bcc15794c12afd10b628282b283d71f4c0aa418185e6037c3e081eb0982117445a88b7085a233c0c090e9155d233eb318aae83030bcc9d488a70702060245bc2f3114e07ac26084b908ba22d421e96652a211f0622e81eb0352130445a951083d712e422b845d05e6012c0f5857d01ba0bcc06f91e303e61f0428982eb046507ae22b88b705e607cc0fe801703d602c43e084e50a263a1a45bc2f301b655a245ac6ed0fc6233c45a88cf08b612e45e588b6919f0bcc45348cd919a113c2268e18919b428c2298dfa917714dc5c048b5916a22de1c193fa916b1ecc38f89d2916722a4458c6ed159922a621f8bd090ef5c248f8409d8026006c4ee809c90df06741fd4841a24a342a35bc6b71e9920fe51d854b146d20ee01a9504904f0ca41e287f89023163c01544ad895a03fa400c25721e51ffe33892712d611fd60a791a10f311e9625795828f3f0bd476c809305651e0e248849b1c151c069358aae8dfb57445e846c38dbe19a2219c09713260bd2217caaf086610bca0e412d85a20e54361404d809a04b21edc04d07b50c2e026830a8dcb01348b546db809a497235fc04d104d19be02691148cb701349d1463d809a551a305c04d25c917e6026883e8437013410d45ef809a20022f5c04d107516ce026892c8b5f0134475440daac2103483445ad8fb617aa102d46f0496069410282291501) (ReplayFast.packedGroup 6 0x9c9698149083d0d7e1ad94f916420d7ca618b828f8f075c5af47bf87ea0bd22efcbd516c10a2612e87ed0bbe2ba412e87ed0bbe0a223dec441044a16c234dc3cd10410a26a2482a5054e09743f685c110425bacb7782f107960f343a485a50d3624c42ad87bd14da0a245ea47bd979a15045b047078472031c38347bb90ba460c400419fa41623549014199812e067c0cc87c68e47055c469471d82ae092c809470381ee2d02102c157040903ee42a80fa81bb0a6c06e46eb8e6a4c7a06ec37b02ae0e0ca88811f03fa07cc02585c126d61eb417a847901b919e6ad886ea81f735fc07d8e148be75b642f1c7b12bba0a5a256c5e31af219e217dc54d2a110b8e27294f113e503665af8a2f16922c2406c8b6084670bcc119418f89260bea089c113095905c60b8818e84c717cc66e40058e3a0012118c2630461050616d82e281170504045447980261c8a1e4c3c92bb5056e179815a8833010c41d4119823211e21d3c237083102de11480b6837b4acc0de8703074d1e7e0e689c28db3591c4e8463187fa1b620bec17d0cd1144e3ed8630843b1f9455040db812e036a05bc21d016d0d46182835083eb07d4b23408b8a2650fc045478783ae28ea3c0ce9f077a4b5a2c6c68d0b1a1dee91b95c88af700ac2c8857a8ef3244c8814761870606d23a2c4471005084e0c580ca80931cf402482131da50126a2482130dda0bac02486c90e7a19ac1ef809b050610f421691eb097217442e985d50e8a2d841a593b11d1a4a5ca2f9295052e46ec3d9801b090a486c3b591488e8b092c87487b08427084c26083dfa5725bd2109c73d098221da024c04904261cf422b9625097a0f7a109c29d042606a2024c42d0092591239ed53f0e911ca698d87488e47008c0578ed8844b12a4a0e80d718be16fc2de82250e511c1e346880c8dd737d46fe46e38d5e2074411918112262c9414082b30c6e1b52370c3ef23f62ee236ec59124751b4e53d8b570a922e1a34fc7e50caa1eba34dcc631e12140485346998332067c11a429385264c346d380311c6d1a5e4ee957a8b57065c2d54685acca456a330c6e9099609dc266462b827e0152312c2e91609183e5a182f3145518365af82f3145d16a639185a88c0b1f4c3e78b428bc31f3449587788b632b94229860e8a2317f43bd4505887e579a22cc7b9176a12d2219c08d10c910c641087eb08b10de639d94da868f114c659430788a6348a13ec1cd0ad9096639b94da83f31d147ec419d812e0d1a033c067033a0064077878d0dd21344410874901e5075e063802a833b03bc14f81d680cf1e344dd878100ce1a6c34c85e080cf03bc3c682590382189418380672e4a183414c93a704fa519c17a81771db1019e0ce80ef0f1a09640e089bb290a0a940fc806706590c1e077878d04b2070434142598f0e1e04a6089c4833b1e344dd8431086606741bc88e8833b067412c878d132e03bc9f582f52e465b44265419d84b216c43c6899701de1a6c306972305660234b91920f0f72473c0b989bb03f20cb4183819d13b21e7a12cc43101de1e344dd8259038210ce36e8b9884b3197c47440ef8f0e10cc50794c10f1a025c077878104b200644e29527012e41ca219d28f01df0bcc06940198a0a14443a48019086603bc0cd80df1e322d52077c78d012e10cc28287490dd24ddc4888787241a03bc5e4898f00ae519c4c489511afa46ec11144338dd2034a00cc5050e921ba43c689bb01a649ac5e8915b049610cc8bc8175011a0062282c6e301a614122a8c39312da2b82282c7870f021bac3028511272a1b8c34284d10a0a025cb7e88088a231e1c3c0843f0cc2144430285508a23198421f87870f021a5c90685bf00ae40f41ac862b1012446428881ab2a69144681e843f265614444a846978dd210fc2688097115219863a4843f0f1a15c4370868509a2141404b825910121c7c3dd89250cc11416282815c8d0b1d24906878d131e06d4371891109ba2542339c2b1177d075e22286e901a6132c26896d12dde0bd2005c1d72d06002c8914671830211a2335c6e9027e48322fdc5fd207113bea15897b09dd027e25b809e8bb710fc9798bbe815302a479445998086361a020c041007e52622b5c5db1d89159ea3791b68aa31bac9ca442fa99e2c42213c03f269a021a0a6c039084e05340608e96884f20a442692e0883702ec2b393e4873b4f44159437f8d3e133433a879884671a84119845b04ee025c5e24233813204fc234865f012e09dca88413fa89204fc117d3d106fd04fe9bb86a12b4a5a5450f846104ee04fc11790610d4608848d8422f88c21d24b4a95af00ae09dc04b82e9248e2f64557413f88c21a843a496952b5e24449bb84572b4a015ca0d83c711ee1e2419489b723564c5c396813f0a350456375862b08d1034e20d93d108362ac44a380d304ee167c9ff80570d3e19d41ac839d137624449bb86a1012e462408a9647046609f41174233ab9e1d82117c09725d6262455741158836034c4a386a1022a015c34f867526ee08bc15395d8845f02648c4839d04ee015c1ac8813097611a4117822304661444270423384fa167c4dd8057012e10bc3b0422f85660ba41194115a8365124aec40d38836025c126842700ae251c1ce86a106b247748c480d3022a23fc117941b12a108be06589310a0208ba213d3d10837)))) (q (q (ReplayFast.packedGroup 6 0x96eadc8b80849b14ec08fc11f05de025c077815b049a001404b82f302ea29a453a82e90492298c35789e123960ec48d195c081df001404b956105de047c17482f302ea03bc0028097046612ec12d8a6d14d229d4b0882ce84b714ec5a08b0f16ce2d7420389cb29a9089e4be867a843313ec27c81d283db19343a441018a023e22077c73d279103b62498e0681130224a8840d795be1464892851b0e4e089c3d840058242130c17493d101da0404002948d00aa0acc94b9363052e17442094005a7a2035c9e880ed02020b0c0778005023e130c17784bf02421104b128357056609c43de837d0431040607681ed104903be076800527a2130c25f812101de1f9439482c30bf503be00280972e1103b600280970ce65c2426186730ad612fc12d80ed141a26d492f805927a212c4a9f82a7035a001408f8121020203bc71c8ae503262fa2076c2f3098619cc2b584b12a7e18dc00293d105d2047c17784bf0242025c2da80ef08aa11ac0ba842f04da03b4302c7d70c0a2d122dac4c30ce615ac258953f054e06b400293d105d2047c25f812102021c847a792e7294e16d4a5d8b0916b20294aef4721898619cc1778097150a1fac57546738fca54fc00293d109860bbc25f80970e4229b40719587036a1edcb7d86728e43001404b807c8bf711048ce87b683db4f443a440efaa7e17ea002c4c316924f4400280d7a4e603bca8e4005a5be00149e884c305de035c071c72101e1035e04b9526800b1f9440993d105d2047c12d84bf02420bcc080873d17525354569871d18be035c0f6800501c650dc4e2882f0c691cf69e8873c9027204c9e882a70e91204e261805505de0ba49e8811f097e025c4148a8329aa11ac5838b3716aa204c535482989864f4425f8357252e4782412c4c323c1204e12093a51126232492a8b4a901b04dca5f4209a02a0824ad4480583f6037441048038c86172c386480182ae06e237dc1330df51ffe38594da8edf1dbc3b6866e8113022483447ef8dda19c23e3c3bb1d5614047bb47c1812e27dc5364761991218ec2ef469d89263dfa339c673207918d67218f9909323e52091c1230b7e13422ebc5d7059d17ee2fd8e55089e35ca2fdc2cf0bae10fc16785fb21cd175e00c9324859f2ea416785d68433086425f8ba90bae18d43b082ef04662cdc4ab8b5084332ea41198219283918d611982f30cea12a49e18635283a1f7c34e476185e6175c5d49165119d1c96196832907824c5a1fdc097002e03f41fd96d08d071bbc3f743a987120ea432f86ed0d051c763928e328e27208455743498d5e039c1a446c7806a56fc4c3457b8e261b1a2bbc5770af51b963f491bc87373f6c1cd46c78d8e24749d246b1848a092451b468f9212440a277c4ef01951a063569177240d01060208eaa8cfb1abc3e786d48bf708945df41ed8c0617ea09ec1ed09ca04f45d946178cfa44e22ffd3db10a623d4183c735060d17e603589d2801b21aca2986f5001a21122f0c157129116464588e008b07055c477452182ae5992059c0b3017612d21d2d32b10ba21620aec4d102ba0e92232ca69142a2694537445f88923b544b4441f8e66185c66d43e381be229c07b8a1c878b043487b85f887232c744d78b6a86e3475c19641a782ae598a05ec25506e21fb414482f105ce404404b8283099606a43e0868f002e17fc1f181a702de19fc05e84ab0ff20ca206cc0d914d9045e0d887550dc9026611a86b114a5010e95c8099214e010c08b8ab70721010e158841f1d460a947c490a70086436422683c5092e435c0c490b90c320ab47468cda878b429c22682a51f12010c0d683c5081d107e75190a721920ac486c9427078b226c3fb829d1f7e495c1e2409981320a947c443c5855a416204cc09b01320ac486c40998132429c156863708ba3a3460f90b881330ab482c8099087e23642328e8d217243641de894d11ea1fcc429829d1f7e455c4b495710a162f0486843bd8bfa56ea1c2c6271a690df604b80f286ef0ef474f435f878a0c14aa590e306ed05d61af81752d410d7e0ba8b7106be00ac07b838486bf107c0e68b5f223a025c51c845f0a420d7c04b8a3916be073488e845f0a421f1c1be84b716d203a47c081b120222cc2290cb85039a2d0c6e894d32415117e0e6809714721f1c5af823902ea2dc422f8b7906fa12dc5b480e908da042c412892e86fb05d41be8b7088bf095c855441f82ea2dc41c2c52316f90df62928b5286bf0ec492d41a58b263f6a0bac45f16fa1d8453b8175234a15c43f68097147203dc015823922260df4808925b170a41bc59883b12d2e05243aa8027170620e44cd41758ec229dc12b81751706515c34087e5132a0e148cf947d258226fa0bac76114ee2d0c30281a501ee00ac5c2920b112620dc445887d083e025c51c82390b22374438585e116f214f45a9809b02ea494c9b8947c834b1d8453b80f70056095c04b8a3902ea42ac8e08b7916be1f1c2b881b30a422cc41af8c69112620dc41195390212052403c81a488bf117c2c187ff0ec249a453b45838e3e1ffa22fcb850b0620043ff871d0ec229dc22f8b431ba248c2400c53716a51c763b08a770e3a0d6c4928b4307161ffe29c8b828e3b1d8438e8a768fd70abcaf247618ffe1d843f547ff8a822e0a3f5c53b16f9107e0158b850b222d0c11d8b3107a6) (q (ReplayFast.packedGroup 6 0x78c09f907e83c74ae46f5845720d6018421f8133039e5624a248f668267078c6f58133091a41fc14c8f9f00be001418f8e6d092e418c24c8193157d125ea248132891b04cc374862b20c613f4840413389120204a0d81328913197483c84f9210108ceac2823283c7078c15293b5091104ce099906283c74ae48318047000a055c246831f03fa046483c905b03c608ca246c2a509134ae4831813301011086156807087330ab48144233955a3d9a0f8c6e9045e08cc2648ed7038104ce09984f720f104ce11781330649078e95c9063092e122473681f120e104ce18c813b026607f446b952e826739b40408f670076420430090e5108e2294a0d906309e241d409a814720e215342469329088a3f42040ce6d02923d9c83f91e7108e212c3f9890103c602047e880bb0266418c4c5958520b626ec0c4806b021e13b2099d2b913f61a4c6f5906b0946018457984210732420428685c9124e41d421190788103479c4258901109e203c423803b0292020483192b913f637ac83583fd00c2173c84095fd20524e4483c842320ea0c4c0998ff283c7479c4258901109e206442388a50bfa00ec83881370afe029433293df264e4f3c64386952c5a08e40d986ad03c64b24881454b854640a210ec0170b560872217c2f305d627d4015854b085e2d242a9c54316c110be179842f14762d1458887d901ce259a217c58905e61f442dd88e321ee445c217454b946e5c645a08b0f29362dfa217c54314590486376842f017257c2038c0b90b0e01c409084c7013657c2263c0b916fe2d043e982f300f203fcb1084b90aa504862c382f3024228ec2a581570b0e02e426395f08243161c05c95f1097215642c3829d017215842c3807100f203cc2da8121048e49b489c4121824229a22dacb6b0a8e29ba2c3c0b90fc6161c32c8bab0ab241a22c3c0b901fe055c125919f2a7614dc2928b6e8a6309542db442f9dfe4fea07fc0b917a21bb407f421d808e21ba07fd64301734ae437682eb0172087426082f101fe1d240ae40ff80f20bc425e84c1043a0bcc1f187490dd20bcc07f880d0e76111c5888b6b168a24ec51d40ffacfa2d841ab92970a622d6a05cc6ed0e920bcc3f484c10bea12f423583e305d60a94376821d05e2005c0ae893d017203fc241963b13ea10cc217826d0b024912219c09304ae10ca05cc0b50172521412b80f721e600ac560967c843b130425e82f10fd20bcc03c86ed054a0bac1f185b5207a01ac10e85870beb08944f790268b6b1ba42da94d5169116d6179846b166e28b45a58b07048a16022c5c7d30efe27040738b888b0f1ba436494d516b22ce430689bd16c1049e02e81270fe11606180939b2bdd159e3078b470212091c87c923c8aa72d0451b89c116cd146e06e8199833255a228cc0c724cd14263aa899a895f0c141e3832282f7335418c817a872b0e5425744fb84fe0c64b62439585a20e521f0ccd5062a05ea1cac3952c4e0d6c1f0971b17910f86146817702e6033c12b87b907c2004c4ec8bfa87c3033c3dc828d02e60d448e78177025e0f849788319059a15ac15944afac4e0d6cb8d915a82bb0a540ae915a852b12bc14a82eb160d12be1798a2c852b1ba425e89d705e62cdc5a58b550fa62cdc07b84bf1692066c9339219103a0ec4a3688c313c653ea0aec15d052a12f45e84295ac4e0d6c3a7415dac4e0d6ca2782950e56057425e953282bb142427d835b2c4e0bcc0bf872b289e1bb437490df252e44943a784af0952579c3ce86ef02ba26fc4908ae70c2225ba284c35b2c4e05fcb2744fb86b6347cb13417fa89e05fc0ab85528987055c2b344bf8472091456e44bb81ce03a45c444b1908609cc68d803b1cf51156175934a80a301448f1413f8dd204fa203c111080e3d1456284fd1e79101e37486a1080e11bc71880050dd2134433587a11e79101e203843f0cd63cf42fa84551c6200f4207889b0fee227c48386e90d4208bc79d876b02221cdc4014407880e38c42378455800a1ba41178f3b0d4204fc06f8f3d022220042848ea4880f1ba41178407027e3cf424b8f43128e0c92203c407089b00143748ac6880f113479e969508a636821dec601077908361c687490cbe1d24303820d03524ba43a4416182c2058c3fe439d8362086a1bec2ef1e1a140485842ef89d613a40e942e987760a5e6fe85011b25096e1dd8ba0849b513c2709299235d00863d1802082b7416481d848b209104862a38b44823f29b40a5802a81df27f448d8d72812f55243684005823e03bc9e483832aee025c0028a8c823f047c32f93c8823f048414d811e824304841ce82a3023f1d249e440ef85de0014077815b2a02047c04b8ad916820ba414b415b81de047c0ad824d012e001456c825b06fa2d8c2c491cb0d5e0ba4589437d81de025c0028ad9023e056c126825b0b02472c35782e915a1096e015858b07721dea126c097000a2b642c391cb0d5e18920adc2f302e9047e179817501de00ac08f815b0d1a162c7be8b3882b71f04077802b023e025c5a38b630a8e162495e898d124a0e0c1d884c52a7a53fc14c92fe823f0014179918681df4f4408f809701de056c3e0811f012e03bc0ad800505e614ec8c3411f849a0ba400282ef023e2d04177809701de056c0028241052e0ec412d89bb2c420d7cb284297800a0bcc0ba89e1161d) (ReplayFast.packedGroup 6 0x285c39d873921a91b063608b608e4f24d410a92a08e431b14ab545eb815a3d722ccd4d108c6203223cc3dd01ce17aa20cc6e90d9240e47e48f4d2dba39521f9c255070e026c8bc43ed8a020fb21e4c245079101062cc8419008108069da820101ba2ecc390833f05360fcc9da8201009e1c04b5684790c261eb496783988e430e049da820126d61c3e458951084d704dc7bc8e18800b001413544fb800a20fa10ec0050439005e00b84fa8867005c21946b1800a1ac2232c00508c901be002806e825f005c09743e3800a0f8a2c8c0050b210d7e00b835e8133005c04c46d9800a1efa19fc005067d036600280d88cc300143304697802e1a5a360c0050f0d1a7e00b869e8aa300142a846a7802e1eba208c01708210d3e002834e86c7005c1b1437f800a0dfa352c00526150276002809c838b005c0e244d3800a134a2d5c0050b551a8e00289f48d33001450144b3800a12ca1f2c01707c911c600284708b5b005c2d642a1800a0a82017c005005d1a1600b95b480d3005c034467b802e1cc2339c0052e451966002929a8c9b00143cf464b800a2432107c005041d190600286a28c7f005cabd4639802e21c2315c0050d4d159600285648c4b0014a1a4613800a2bfa307c01723e5090e00282428c1b00149584607800a1b62300c0172d89135600b84d4838300140e045fb802e1b022fac01712c517b600b8fa6833700140cd45b7800a3e5a2dac0052e05162e0029244875f005c1d74587800a229a2bcc005144d158600b86a48ab3005c478454f802e41722a6c00512d9043e00b810e8a97005c687450d800a58f20e1c017038513b600b864a89d7005c74044df802e39da268c0171cc9133e00b8a1a85eb001417a425f800a097a016c017005913360028a3c8997001451b44c9800a285225fc005145512ee0028a3a892f0014514448d802e17b2245c005144912260028a3088ef00145164475800a2902237c005149911860028a34880b001451943c9800a288a1cec00509950e6600284cc868f0014517431f800a293a00bc005002d0bb699e960c857b2aac15e8ab285a70f641ce42a9a782126c8214285a0e62d32135c43720de133a0f8c3471bca034c3358dec81a709ac1a38de501a6579c0f840d3868e379422b8de71b4a034c6ba839905520202135c347063d06460529327039a199444c889d114a240423b82850a9a505a069c0d307320b4c0c88081000a1b2409488a705f609ac57986130c7210e45c38b61097a0bc45bf870f168909ae364839904d602046d285f704ea21243fb92b50c7d0b4e1cc808104d636942fb843f01a61b240c08de70c32190447d80df90a2346a069c00501be034c0fe81f1839e14046f740d381a637b40c88399010237bc3cb87350bbd034e1cc86e908de1a8406981f084d70bb4135944905a509ae1358de909160c7ea248de485a73794002831f2e2e0a8c6ea839901020a641698db083230f241518da5080a073c00283c901ba26046f4822f1bda0e6404081911bca0834ab4419189160642202c39908c20e6404083c90e5e369401f95ad0809118621f922f2b09101614d8db087930e643a442ed85da37b21ccc3472a7e37921a3c4fd1bdd0bee036817485e71c149e342a9807617f487288490fee093c6f741a3a87201b40d18c891cdd04a6b2782f305521ba43ee820105f6108437688b122da49ac338812922521b3cb5342f387020bca17dc421055222c493581fd0d0a49ac5e842f388420aa4458926b03fa0bcc0d48bd085e71084154842d05e64ea437483c90fba0bac10088b103fa12e44b282fb02ba29243fc822285f749aca8842a98dd215e43cb41e38dda11020b9c1371c3105760b98071148501b6154876b1162078c1f3815d05e628b45aa8245274a224c03682fb2b3e00ac0d28b4885f703dcaf8406d91622d540f183e702ba0bcc5168245274a222c8c087cd14d6151c5a884bd05d62d2c5a48b07068e162ca9691a7017e075c03c8b4f050209440df859700da10b2154c8b103c60f9c0ae82f3055212f417582fb03360d1e5168b55097607aa17dd26b16ad0aa645895f08467091c11f84bf175a03dc54441e385e22cda0edc7e70a9d04fe00284d0826729641964127a672463a06dc32f269502b6056866b1ed102b605695e72a7e036a056c46108ae3d7c05688f901024ae46d2946b1ed502b609392b908c2115c7af80ad1c6a02046d288ab11724becb3a850b1ec6108c7b084df09260bea056c461010217c422b8f5f015a049e0938f64815b38a404092b91b4a02b40e78033129502b68948e291ed6001404092b91b4a07f4b1e9569015a02ac34c8f4b080a0aa428591b51ec5049e27c8f6a81b73dac04092b91b4a073c196834705363cc2040c13f01b604cc814822f20fe049c0409063093208ca093c1330a95020609380db017e04cc814822f05460202093c0db257237ac0188133205208bc83f8d03039e076c838813707fe029433282a31ece098484088e722e6276c8ff8847109e041408188a5024e2064b168475264e06cc356821b0ef1076e0ed81cf084613ac83a41db839e036c05f81da81b7036c736413f82660e6206dc1332052001409f906303c6073c06e957301b6559a0f1c501210104fe24481e2826704fc831813303c713fc0e741db83b61ea209fc13f00aa04cc1ad832c827f))) (q (ReplayFast.packedGroup 6 0x2ec7ca838f273a1bec02c810f2065065e00c81d9207102960d08fef027a068c7a68cfd2062029472a96711f9209d40d08e55108e4ed40d0813d00e2216c48c942105a240841e582f4814b068409e81a3003240e4818866507fe3fbc7a68cfd206e0984674803b21ce02940ec8847109e212c452881912024f3c0cb80d127be450c34a80e90ea608e408686cd0d964a2c40e85af0c321bdc42241d9a3ce3d320d7d035031240bc1fe87fd00c606ba0e3c4012b9a25a20e1c61b035d037e8109039206a1dd47a69031223e037c48240a1834204f40d1801920721dd47a6803b19fa40dc8a294b9109e21344258819110e2404068918b01421b348fc83be835706ac1ce41af853a3e5200ccf4d206e0ae42228fc91caa06bc374817500760704a11884f103250e43308019096e40d4167844d24fe18ec81086c1079a00720d7c6fd287106ae05c941c83470a9409e41a1a57204f609e8dd7034219ac6f041a1827a375c0d094491b4506860d08ddd09f2378a0d0c13d1bae06846b981a31bbe378c39a96e903e21dcc98f85cb245e10fc8e841a1834606846ef4039893600e20d1c13d2a7e375a0d0c5fd0076479c42388a50342376c332857f092615b40cb86d7229a37720d0c13d1bae27ec6ec91e710921fdc2fe824f1bc5065e24995088073076401c9304827b13f46f14139a79e37ca076c0ed1afe35ec2478d8281db1e0c0768cd0825f51844d49667046902ce3eb8872813b0e04045409987922032045c1592bce0264a3e8257230606ac3dd84d1013a515c37291bd041e46943d680b320961f0c0458a468167589c059844101161392059c6f30279027612b809902b2134407b85a92bce51f404e80b3097a0bc421b812f03c60a52097c5db00d902ce04c825702b2134404e87bb10ba06acaf3947d01ee16f41ce80b3025e444c855940302721104b13895082731e9444684a922321e2c404875f17622e5410494e30a6904be1ce80b30b7a026412b815909a203dc2d4885d0356579ca3e81830b4a11f41a6812f0f4a481442c841719e20acc1388289172a0c8426285130b62068a097c47d0f76291c3cc872105660a2417a40b38132095c0ac84d1013a03dc2d4947d0de64bccb0d80b30b4a291c23e87b509a902ce07b85a928fa4bcc12b815909a2444c05986c505e902ce059814e813b460ca3e82570fca13cc3a494c101e21c6c376839d096a11fc2a5409984ae068402380b901321c241d185fb073902660d0808d013202e41ce8197008e095c14e83fb05e902660d08099237a08a407b8433038e444c2d24099827208a40d087ad0aaa026425a809d025d0266023806b0386095c0cb81a10aaa01a425485bd0fda1f7c3d587c5045206bc239814901ee579c2bb8099124200ac59c94e3074e4cd41f7409999e24d141d280990a39155605c839c8a6b21fcaf386ba8a27538c2af838107be0f4c43f44f3874a189c317874a86ab165c7a042c58a7e29b211dc0490af9085629d8a6c83cf12dc26088b683c30ab4234419b86b6079c10a81830336078210ac1e707ce08bc0e684c9020e0ee41d984cd092e0b1425d85410991079e1c0835b03ce08542608174842b07340eb858f0a6a1f5c4d88155112612dc10a883706aa29ba0f3c35b12ae07341f38a75020e0ec4a8081ed2a21078611d858f0992079c260817519ca224c41b8889117e144c25b91bd09120cf4266859508c206cc23681e1093e13cc2aa45138fbe1f9426692350975079eafc84ca833707340eb83810991041e015814b0b1e0d6c0cd85b503ce14ec4198835168220b487b84bf0a32041c59d807f096e2cda0cdc02b0b1e0a841ad819b2c32079a0cdc51302ea14ec03e85b70982066a289c02b0296163c150835b0cea144cac7889300fa14ec41b81e7033616dc25b855c8ceb0a8433a8529167a1c7c2a08b448e3f007438f945b0cbe2cda33ac02b0296163c117835b2b1e224c29d883703ce5a440eb85b70e7e11822aec02b0296163c150835b0a26563c449883703ce075c244833d0999144e9da822f0b6a525c737831d1c59007656683830dda0ac40f6843f0b22144c1e387db2b0e1d1c50794c1138a1c6c33a839d054e1bb48d5801d0ab919d6158843f064216a42ae839c8b53004400d964704ae13422aec43f1b521fd417a4513887e1bb409f44ed8fb61e3c276851283db07b411785a883db1f6cb5d90fb0dd207043508793036a019c45b82570e9253040f689ed0a960ac41d286750ab91c5e38b85ba84d30a94134478785d6205a302cd8b1b79048604d81208a3308e428c4509876e14221c5c6c90c090c9e22d83268467091411941db8716076a3bdc22f0e7d044e05a81128ef31ba43ca474fadde0702203c4071e8d1cf60218e1c803308bc00c46fda4d60702361c8270659176e2ed84408a3f0ec428f41c58762071234fc53525f1192637e8aae8c73250401545518dde1b0a1e4c45315c903fe15680fe872715341c983c90aa1019e117806684ef1ba413b829f0c720bd4158864904ee08bc34f86770f3608848c195fb00ce4c92352c6390381053e0a786a48d4309dc0e04639845e5bba0fac1f50cb10dfeb23865886b313848da822283831ba435086e9045e04fc2228057231207043c483cd0dd204fc9bb863906b224441cc82f506fe03f4957842913391cc68118f188e53) (q (ReplayFast.packedGroup 6 0x22603086e90dda3e14038843f0316109a01cc07d00e210fc00986ed0dd2130401c92d708c627ec1518583216a3e1414d86ef0dbe3eec055946f011102ae1de9145108e1fcc4b49157219a142c4b940858996132429785c2807301c4376807d0982028c0e6843f0dd2021426580391c3200c40648815101614ec00040858146099400982ad018a1bb437480710972317c2b8846b087e004c70c810502060a6c17585511f76021420589fb0846127485a90cd1182071c09896990cb6117a042d0a308d2011410884ff03ee500203ec07d00e213045ae802b00260d6c17895f9167101f60098085055a01f2042c071087e004c37686e9026e16644068e9f0546115c0eb8f85216a01841de893280fb01c40158013033601c425c86930056130403e82f10b6901f637686e91d3e36041bb8e4b1cf6199c01b86ed0dd23a7c03884b900261b2415182f11c7a12fc59d8b41247e1ad203ac3812bd501c600983810d920bec16280130702018e364807d05f500e615680138d9200e417d8071085a1bb437480131c32233422490b500ea589422a8787097a579c0d48648802700e4038842d0dda021409b80830d9201bc00980390825004e04286ed026e00e400984150dda021409b803900e210b404186c900dd004e2e9803900e210b43768013090a0bac25e86ef002218a4af84039807213043768650807312e4038842d010a00e49da80630a42478a01cc039010a1bb4374837709720a0405581d70ec61b04746849305d6122caf78488815701c400f4039807202140c080628073021437486ed101a4b5c038857d0dda11a401c845480e30214376807101724ed4055809b08c602bc73d84ff09ce38acb298e94815f075c23884c90a8e14bc25d8a09080902ae05c86c905f60bc4440807100f20a74217944f2a3502163768085010e01b404d8a6d01722d742a380a98e922d82043c0b91102154c5ae4085809208ec042879d05e20bac59c8b09010e0d1c21f82810dda1ba4364962516b236fc7b695ef0d6619949c58922810f021404384bd0bcd021e1788b3905d61e740428087014b1ae437684bd00921ba43648dbf1eda02940ab804121ea12d4571816b11b5029601593b51532479c4258b5d1202487c2e240878dda1e74042843f0476012422a808300ea18cc21d817f0e56593c2a886e9010e028630884ce810f12f425186e90d92169ca6690d3213a43045258e9a810b1e7404280490dda02840438e3d155a39ea050c6ed0dd2428c5568f84810f0bc459c82eb00da130404284b900921bb436480871ee64e3c5848b59068e1ac43328580810f0a4c37486ed1da21b244c5840f1b56227489b89011e7205ac5658f7a810b01b402487ee80df11a422082fa80c74ed403886ed0dd21b2403182fb04d602c422040638f3a1bb49da80710dd210fc23480b1026e021485a90551c32018496e90d8806702fc37684690dd20804040879d0162018c0b986ed0402020423484c1087e1ba401980b1101621240318085006a09ca031c201276a0bc438081bb2d8622c409484c1291206f41d693ff0f6653ac9d840338dda1ba403188b101620e0414d803280c71bb437483771d0a1824030808703060e0c769403380c6062c0198a6d026e2912031ced306ee4ed405880dd015101661c9801f0485011605a806e807312a46ab912508b6479409a820680331ba40e086a50cee0bd413b82db2c6a0aca006d53f0bae0b3ca6a83271cae00341588019053e18d200cc13d1c663954301806323224b6c42387f30a52455a006c2b125cd001600282b1027900160d081a31e9a04f481b8cfd003240e4002800d206200e472a81c3053a3e5402c80cb008a00fca2182d1108e4e7442d8063123240bc7e485170231016618b831b01bd011681b81c30cca0ffc67e82610196510c423885b108a1bc49da807105ea4504022801b004602ac0578fc911420e3c187944f07ca0dcc1e587128073003409e81a1034600648739039206219940028f4d19fa40dc14e9145031e4e3c89a8f95108e08e430d8853114a4f3c945913900b248a49f9400d800a068409e81a3003240e47a68cfd206e59e472a803b001a3f2433380390226028414e91451f2a1064423884b0c360bd442d877700b23b1c810902f071e0fdc36c92c108ba12a41ab89b88143006481c86672cf239547a68cfd206e0b3c0c4902f0c3201661fe803b053a45147ca884700c608c442d88532bfa0a2c3788ec7024a0cbc9ee4039803240e433396791caa028c7a682d103be0aea006c1a103463d3409e96791caa00ec0028cfd206e39d40b593ef1f2a0b44810861b273a018c817845d044a40d416781dd014100160d0813d0346006481c8f4d19fa40dc05296791caa00ec00280470196479c423884f10a620640068fc91cea05ac7ca82d10c364e749f98007205e11741129035059e44ba006cf4d2cf2395400c90391fde001402380cb23ce213c40c812b0076098401c4005acf239547f7801920723d3467e9037032e211c427884b1202070c40c88532cf2395401d8261001a032c09580051f9200e60518039035d0016b3c8e55007639d40b580bb1f2a0b449ce93f300b240bc016845d09524e641758004801b21ac42d96791caa00ec130810f05a205ac7e480a30cce3b1c81d8927001a0be40d7410f807646347e48e752342) (ReplayFast.packedGroup 6 0x1bb417880390d9200dc17d84c100f2026c210802b008a090c15682eb2aaa43dc471874904863b4c26387d92a25011659d84bf16822ce407489670fa22b345a2403780720bac1788013087e011403c82ad006e108407f8121072600ac0368b3b160a01245a0406d887e01b4aaa90f71122482c804801d132a45fa036c4cb0a5610144ca85430975011601c82eb00260114245848900da10b414091a70e8a21a2036c04500da0e3429e84ba80db011429f84c880c7152425d4045808a00e417582f100c62c2c074806d06b60e04531854900fe2c442ab801d162501b6009806d08a604f2036c43f007210b4b1282eb00c60114376806d00de298c299835d161a2c04161960280df10fc01c842d2c4a1bb41ef844080db0bac03180130e762c42031c04500720bc4009860d00c601b403788b10e762daa037c5570efe2db400e8b6a80db114c00940638026114c35980390c1a011412282eb05e21ba4aaa8301124643dc1408891085a0d6c502877f07d20ec4031806d116256ca036c01d13c62d842368b7a80c710fc03a404585e2011459c4049897e091c02484532271012640e88c3088e4882022c2f1097e0bac5828039167610fc374941d0b7201142da8703045a29a403f830109261244a7b9550808b10fc01c941d0b720bc425f82eb160a2cec00986e9008a1c0c128822d14d2499c03f881d0602230c2359551244206fc2cb844325da2732022c2f1008a2d1c21f8039283a12fc1758b051676004c37686e9276a1a8c0159267118a207440f8b3f2302230c41891a724a248840f28281056a10742258b27085a147ca6280d30ed207249fa4045887e00e4a0e82f1097e0bac5828b3b24d61a8c0eb9267103a460446191a724aa0a04aa8877b085900e617884b9097a01b401c8537168100e601c84bd00c62e0403880630092011425c806d097a0bac1788013003a01bc56781d715f2039c39d81ea80df12e403682f1003a12f4210806f17a101c603184bd099501be09482eb0dde0e040ab824b02ba3c14261842d02e21e143164063809212e403686ed00c61514295854300de12ec2c88e270ec6296a037c0390999018e02484b900da0bac009802b00c60ec48fb9231112615c422985451046042444b80bf040a298a031c0490056108401c84b900da12f445d81290b222f441c08f048093011401c84b900da12f4175879d0dbe0bc400981cd0a9a01243ec8589131a24942dd83b107660d6c47088e3117a43dc03180c72482558c88b85450e4e2c4c5318b0301ca01e42288149003a1d7c3a6849f237e12bc3bc846b08b215a2031c4cd092e07b43af85790ef24ff42cf4049897a132c01c84bd170212f425c806d05e2007402487d316fd012625c806d05e2007425e81cd08e20bac02483b128222c3c3af80e70ef205542cf93fd2e31012625e81cd08e20bc42a6804507de224c2c7916e808b12f45ae82f1097212f4036803900c6012418f8045071a150c237404985e22ce43ec8249007212e403682eb00262d8c022801d06b60fc42a1889308a60d0c5c6404585e20bac25c86ed097a01b401c8063008a2ce43ce86e9085a0124052920508aa18cc39580a10aa1018e536854517ba00745ed4039897201b425e80390bce0e0401c804505e22ce425c806d097a0bac3ce842d014a11540ae802b243e2d72022c4b900da0ab40434039897201b437684bd05e200e40228063055a108409093b500fa24f2031c045007212e403686ed0dd21b24031806f035212a40ab93b50131018e1c080458972018a01cc039084212e4af3955909721bb425e958b2c962f4201cc07100721dac25c806d0dda12f4178802b07a601f42c98045010a49e4a904085897a169a022c4bd097212a404285a3008a4872042c4a9097201b437684bd00261ba422988b301da0e04090407180721dac25c806d097a1e7417880130d9201c4015859300fa02140448e6b077254042298566811312a43b584b900da12f43ce82f10026579c2d18045065a48741568453098a07c2042c76b0b4e00ac3b58e831cd638ec45783b90ace540203ec02b08e2487c2da40718972579c210803909721bb425e86ef0a0e069ca148bd0808b104c20a95d70ba200442b18550807312e49174037855a02e2019c1070b35004e01c803700e2004c0c08463006500e601b86ed00260ab43388070806f00dc03e807100260d6c17882ad167213045ae89250ae2160c10a403780e2004c37686e900723a7c3c08377026e39ec26082ad1b021bb43748e9f00e212e43498e4b0cce01f436484ff006e38ac0ff815701020bc48be80450f3a38f2022c6b50ed643aa01cc07d00e212e400986ed0dd200e43498137011100e603e80710dda1ba401c81370932021422b92d71fae01148f3879d1ee5011603884b918be115c376845d1bf210fc0098847109e216c407947905a2011414d85511f56084402f81f71d223c1a042c0710dd21bb401c84c10926126424d807d087e004c05783fd01564b5c7f384630546199c2c18e131f06021401880610bfa479c96d81050206211c0c3885b0fe6029c14d947908f23ee416a88cb094a507a057c86d210902ae3768039026e01c400981e100e2130403e86ed0156108c867403980fa01c400986ed0dd23fa401c80898b32203415184c108ae42d40448f290157055ca88933120d1))))) (q (q (q (ReplayFast.packedGroup 6 0x17542e89449257254fc15995e7231216fc3ef8375022a45e42f187850e5a0b84334401d806600542ca85bf0fbe007441e80230f0a029404e8ac906ea10f400884b701361d7424084ad006d029600e8023002a1e143ef80a50b7e165441e80330cda05c493595672c8e120c0e584b7046a05f4a9a402380ce00cc00a85950fbe49ac01186cf013a559c243401d8d36019c01980150b2a16fc935801d2ace02745648375013645e48c187c30cba0824b3e8950813f2ec43c8401d82e21a6c0338033002a16542df85710fbe49ac286815d013e06d43a4865f0966082400e409f813e5354059417180ce0f1c4cf409f987603cc04f820882bb004431f411580ce1f7c95c9449133e04543c8406780660054350809d00cd04c68dd87590f21047e9ed805f280d04563dd8bb081ab35b46cb84931b39015e97d91571f75015609b8f8480670154117926b0fbe00542ca80330d9e088c4cf81470f221d6442081ed06f61aec8e185410a4e0e0454895a714b500ce2b883b1079a0f1c1c1838101660a841ad802b006629a41cd84c880ab00542df87df0d36015402b81a920de0a941b540578fbe00542df869b00aa165402b8931013f051c89987c3244a137202bc7df002a16fc34d80550b2a24c421a80f3036a27b426e4055a5725124a9f832d06520f1c15981070232043c4dc40378fbe0454af44023802a0294367809e802b00543cb801503da47043509534802b00543508057082605c4935827700462ecc1bf8a008047005411782770e92015c60887df0b82088435091a5021e046447b866108b20b8a00ac015053600543ef877b05460c748e4878f0eb20abc011803708ae53ac85089f2806f1e3c3ad945d0c2210444f94023802a0e041c181310fbe4724a2e878f0eb21d6c1e3877b0fbe170410f822105ca0b3401184e303dd00563ef91bd002a015406a8037002a1f7c1e685ad01e6513c0cb40d5806e00541e6831723920d4c2d680f2806f00543ef926b006e4ed41678055aa7e4ae41634037823e032c1ea832120960354af340158fbe49ac3b581a3002a12dc8de84ed079a4ed407991c90e7e240c01b802b14da15040ae401583461f7c3c78759002a0f3414f819b034d005602a84152bce00548d541a78fbe183c14c861083470a348d280b4833b228c44e885112020674b3d905526ae3d620cec9f91f9d066e14880b4832f1e3c850840281574e945d380aa829700ac0eb85b508c212242648497036e052c90991d8803b49ac0598383231200745a440b3816629b20aecb39015611bc5368a851736059434f8877096e2f4a059c02b02962ce4a718541015611bc5d180b282b71abc5054095854a00fc23187c6807f001401f84630e76096a01fc463007e074c35082a50c220ca48ef836b012a0a740ae8cef0e4a07a413780b4807f10fc01f846304b656b414e8fb6811f102c38e86b7092a13647aa400580f2001420582a50d4210fc02284fd09ee41644a88f5b20a6065c0478079000a102c34b815b1559065e03c80052a62262c730418981961ce40e941879242538c57a4181aa5609320bfd14b04f505d6592891f2a3d05ce79490d909ea43320b8c1c10f1a47020b7d2d3004e0bdc51f408d871a02320b4c1a902b21342046c04900370ac43a440118022006c04684d082bb0db4a27412385a202d2009c013024505560098760827f004c2ef413580261b62098c013067d036600980d88253004c0ba412580261b82090c0130339046600986988227004c2ec410f802619ca084c0130c95041e009864081ff004c31540ed80261592072c0130c49037e00996be81a7004c30940c980261bca062c0130f95030600986bc8173004c5ea40b580260bd2058c013073902be009813e8157004c5ef40a780264f9430995d50c49029600984ab211a16541cc40a180be3332044c2610c3217c49ab88af09ae211a043c773010102163b889270b9a4c7a03ec0e7047e1afa03ac68d03ae1332038c013073101be9d783d280db555c5b04049811606a201bc03705524142022d6c1000900e62668497076a12fa01bc57105524f04248904680270bc4364803705f613040098b41007214ec534403985e2004c364803705f613045a0803905d60114024842d071a14e45a24049897e091c59c8b0516760a0456495ef234e2d1443487d111ca208c2dd84912599004e02286c9006e0bec260803905d61e7436f86ef00261ac4036807100de0d6c21682810092055c521815d02de1b0a024c6b1005601d42458489234e219c024407580561ac402490f710ce4b340eb8b59234e2c22037c3d722ba2494449888b104623240378ac900e901be8ae8893119224942458489068e01bc52a4075a30215c4aaa92cd017e040c01882050056075c36081d101822d644d38b090a5a17bc91091a70c8e05a4318407180da1b2401b82fb0982011401c8b6709962d7403a80711126208c28c802b0e4614845b940758d9200dc17d84c116ba0bac58784cb00722d9c02282f106b610b414091a710d2208c28c802b0e460574b8c40718d620fc49d283e90f9a2dfc1d881ed170101be92a846b2446118490486e7099901b6364803705f61304387404991c61f642c285ba808b1b2401b82fb098200e417886ed00f2026c210802b008a012426583470992263490f8547076213340f684ba8093) (ReplayFast.packedGroup 6 0xab403c8023005e0054035c4b7187604a42c5826d02f60e2c116868d0c2d011600982ad2311004e017829d055a00fc32c8ab90b5601ac022801303ea2082032c1af012e05b406c4013853a0ab405a8877035602f40b18799059e004c09740458cb201ac03285ab00360dfc12889b301da06aa017c2ad005e0114a88402f815e024414e803f016a1174038802f01fa03b415f962f0d0a097c336403f855a00fa0b8cec127e63c42022c7e7081900fe02282b1007d058e07682c12da1011693c8044817b03cc1a880ec808b02bc022816307c602f20b1c0af008a03dc00a8271016a0a7405883712da1011604b82b104e202bc00a8163008a208417383cb035e21dc0b6c12900561b4c951806308ed011613882b1015e058c03c816d01e601120b6c163053a5c2a0b1c29d07c60054a1c801b0fca0b0c30880b529de038c0b18251256e0cb405896d101da3bfc1134163803602d414e809707c60054a1c80b102c65b4420d81a309dd058e05882c30fca00542d2919d0e9617e423d84ea82bf0b0460a410d87ba039c1e2407ba14605c473d404d81ce1abc1ee87c9076e0134086881d103e460443e860b0bde245c16c816302bd01361db80e70d5e0f743e4807b004e21a44418929009a0b640afd127056d009e41b821b030a009a092c1a91cf2025a090c2e7035d04262659113168207b45bf81290502042405a810f163e5c644d8888f10ea0d041a282f702be0a6c14e82db1486474ca0841098502132c8898b41048a07b45bf8129038204944478875016a043c14d82db05a22c7cb8c82991f8e0d148158f4b231a085c90a406d816a008604b8ac9003a0fcc5b9401d803a008412e838707e60dd404d882105060a2403681090be62fd2036c06d070e20841d8809b04ba004414181af0fda12dc30691bd0ae203dc9da802b0252006c31b819b01e21f3c33e846b12261a047ed848880db0484410801b037614c200ec01b002a06bc1ee8a6d01ee12dc015860d02522d8c1a38b6100da0fcc1ba86af16b62c6c388816d003a06ec59541af835e02d40db81bb8782578a0dcc18b004506be05a8b0f035e06e45648b0703b614ac58641b9961e14ec04b41af961e14e40d78b90836f06dc53181b90036076c5868523161d06e658181b714c606e40d78b0f02522c4c24580f700561c1c58441b9a226298a0dbc1b70a762c3a0dbc01b0a822c420d7c5391621069e0c98212818b1cf47518f891fda43444e78fbe80e7197c153829f05621fac2f480731b51030606095b3018a2eea0d2d361155a42220c8d0d926c242e2077c5f10bc9027604e80ae807b070482c903b1cc2412407788a3103600f40c841a392425bea093c6d50da21aa4093419faab210fc04e419b81ee00548088b33025212ec5c3802b032f1c1c5b0417d970e2d140cf8b7a82f704a42668b47170e14545b64179821e03ca0b8d18d1fad00b601684db0ac1047e11c8237099100c6018811e802f05dc00b80f502f5059ea248e9c82bb008c0a5c0cb0316025a0a0c381012d04c60bb83e101ea180208bc015015d045605a83c1028103c6940863e80cf0704033943881bb4ed406e83cb07562014059c1572a21025e536802182520084059809714ea29a400d8a78812f025c26480f1002a0452078c02114e902ce01080b3002a29d2059c0f10166025c2648115805648b453d40f180421a3453a801514f502ce3e784c9012e008408a80b314ba56f407840b3802a1f3c2648097022e2984ade80b2822f0054a1c84c9012e075c9da870b1d45045604b84c90042295c5478015152656840d289290ef903c61738a7c812f00842648a75002a29ec3e4868d012e29e400d8a69045a0f5c2c683b12b820e0c1af81b514ca29c41aa871914e61d4c36d86ad14de12dc2928a6a812f0454397802114ea005453d868d0992578c534822d012e5704078833d1ff6045c53740f186b603c40794097899208b45348465012e045e25b814a822b008453a801514f613241d883cb14d208b42c64021822e1324123811514f6570c3468021150e0b9c31b8a7b14d21b9c39b8acd14f1045608a81b90262255c534414b822629aa098c2e7022f13244ac895d022a091c3ea8a630d5e38fc53d80b5079e10ac53985750eae1c5c53341158b72132403880af022a1a3453d802b02ce298ca8885b90fb605e483441158b7213240eb80af00e20dbc0158a630b12277c47088bd094211ac3cc842920d103c608792fe81d303745ca81fb064902ce1738a7e814b03a435687d7048a0f5c449888b1122208c464890f2272129c965807b0c321a2c34392830c861d4447a85af0fe61c5421240378eaa06c41ec8033066e0cd410d954e80671d541ec85b3003a221419992d28047001409e401d8472045a00dc38905120e243a4838901c606d4078871b003646d4392401ba34a0e243f6865f0162006c32a86a7104254fc0da893103fe00542d485a51b5211ea00dc3890035005603387df002a00740198037063a1b3c2ca813103da05c4935865d0ae2578c059802b0046470c32690152bce115c29385412a29008e9358015003a00cc01b831d03da16542b881712bc602cc03387df0cba008c0988e672bce12dc0a58e7109d239a201bc381003b00cc00a85bf24d60074af392b9289254fc02984b7006e27ac16f8606806f0054019801d23d6)) (q (ReplayFast.packedGroup 6 0x22637a813710a64fcc11882d10cce05ac2808eca80db0314a9f822f063a004c1388e1f04f221243fb884f101e211c3f983bd05360dec03684930112074c0508fb5045627ec7d940898032003c24986f5011202dc064850113f63aea064c5011d7101b618e829b01920c7414d806c819b211c05bc853016d02261fe8088818b54fc117831d018a0334067cf290a024362027c04f1f7e02840e9404f8a02013a062d53f045e0c7400982711c3e09e4427880f077a0a6c1c083830032033406281111f7a3a840e9805f031604ac748853d2b2225dc0a640c5819a54fc117831d002609c470f8279077a0a6c1c0837b06b60314280884b1202211c45287f32a7e3afc27c8f25167229b412080cf1e2e321c4c293ce819f54fc21189fb1e3e075478740cd863a0e0406681d3031629b2066c31d002609c470f85012a7e08bc13c88490fee213c40788470fe60ef418e83b105360db41c0838306f6114c11583071d72115c5cb40c983a60284724406d8a0201b2062c11b1c5502de09193da81233f24a3c903880e7004c4bc894d1b6901b61838e20809f0c1c76040379d1a1cf49ad90b8803300dc00c827100da013c0398091016a02dc14d836d018a0944b5693930b0e437476c80f90baa1ed419c40c580fa02de1388019006e01b40398091016a013ca9f80130566007c083828d01fe0cb40f981fd159a43fc2ea8339218a5442048c37b01ba0cb2039d3b500db00dc00c953f002609c4036822f06260a6c1c1838106da0dec70f80b504f20b444238853025201cc94485072a220054101811d04a202dc04b814717ae034c072879b0baa1eb42fa84132a0e10fc22b817b0d1a05c40b9837d0ffe0312039c0192a7e00dc036822f05360dec05a82d1002609c41898e1f04f2211c42983810706024400a80b3039e01cc2808fa0816756842a0968c812301b403ec38307025442039c1f127b60202036c271003254fc00982b3006e0cb4029806d0bc22b3403983f905be0a3c4f294df2a2254d493a91eb0ba612dc2404073959a178405a95e32a2101b601b8271065a0064a9f8013056600ac099820d10ba01cc03682e707f20a3c078846b23d617549758a5f27fe05f42d285770e5101b60c1806d016901ce8ac810e807f039c07580cc806f006433580192a7e0c440098317077a09d4426887b035200dc0a581a0806f004c0d4953f0e9209c41598129076205e41f383f507820f2c1e682e7005606bc08f86af007e0cbc392807300420d8425d8b33170e039c3e4803680e709c4a9f80130566035c5e4403f86ca0d9c0c68188804b1abc0ba401981220abc01f809104e20cb409d863700fa004c173829f004a01cc0c1815902ae1a8c00c80b30192033c1868bb70cf5033e0488271007e01f4173802500e60cb40ab80130276056400c92eb262e1bfc8cc887f098a00545b940c980262d541ca8b37163204f42bd86c709fa3e52059c013087e02ca00cc85d053e0b9c0f694c12b0e4bc406487f9069e468400c93170fca52c40c34073804a024414f807d05ce00fc17b801300e603cc06780df0cae038c186867b025a057a071d31712a1033e079813d087e4b64b838bbf089e2f441c29039002a1dcc3694073804a024414f807d05ce00fc0f694c10cbe032498b80732a4e257c32940c9861a057c2a54073807e07b4012807d05ce09c4975931713da21fcae0854520bd0096048829f00fa0b9c01f8271065a04ec0098305004a033c0ac81570f661ee4679834f17f6468442e87bb0032061c2b786cf0b41009604887eb06120a7c03e803f04e20cb4009807315522a5c35095170cae06b40128275109e203c126867909ca56a44a880350a1a40544c5845b03260612039c30500e6197c07187f5283902461388091045e3b4414d835b00fa0b9c168803f05ee004c189838106da0e0c308804121ca211c42980c901da1c142708d5d262e04b4160848d2816037a076cebd17264f6c6cc40df82520e2c23b8b19166e2d54535822d249e5322064c22f087e2f4400a86d32b0a1d9c3b988cc812301f4138801305660a34147829107f20b9c01f8d5d01da04ec04880c902b218fc0ab8acd10ba21fc4a883950d4211a430893b5038a17b400a8070819309c400982b3051a0322048c0ed04e2004c03e83f9007e0acc1468d5d051e0b9c21f80c90c7e2174048819f01bd032656694e48167067caf8407d80fa0dec05a407d81da00fc05a882100fa2844059407d82c6042c01f80b50e9e01f40c1806d80da10c203ec821075218dc0d782f701920f0c03e82b510420ea431b812909f61abc8cb91811212440c5e7407da7fe04a401584fb0ae61abca048b1f16fe29d45bb81b300f9032641083a90c6e06bc17b827125d617742ea80c901fa0084094802b09f62f3c0ad8b1f16fe2cbc03e418599b250ec7d14163821609c400982b3269600fc05a88210e92110423484312c39042e08587eb007e004c05a83a910424564557412fa3621b3caca410b807e02d400991591042194207ec7e10f4d03b601f8271065900fe18b803e817b06d45fa40918882020c57d9624808f039c022c10b0f9e1b8a01fc3110776004c0d4803f0e82025a01fc01305d100be8dc9463279d004e009809b007e0274009c03f055600bc156803f008e004c02282e704ba20841e584b70c0d011602280970026) (q (ReplayFast.packedGroup 6 0x75c744406d8016015caf384572a7e000c3a483b104e2004c1598129050200d4a09884f101e231c1a38b610e62040c082806d035e02d403183dd004a0f041e583cd004215c44348b2b00562d8c013c1b1004d01b6138800300260acc5b08281006a504c423885b05a20a341fc82e728f22c6cb3e8b3913d21a447e54063816a469401081831da50186398849b0e51015e282800a809f03a49da404b80fe018a016c3f9035d003e0ff802a8017000c00981a9034e025a001c22f0016000c00784fd0e79003e001800b045e0abc14d84fd1f7e2b6c86c4003845e000c009800b1bf600d41bd8271055e0a6c76890a31f5a0334872400b801e006402780e9009600b4009800b07025634ad8404f855e00b40058013009e126427e8d84809f00b40098aed109e217c001947b09fa1d9a016c00f063a004c00581f1000637f400c8dc70dea1dcc15786eb1bf1002e00783810032002c157829b005a013c24c84fd1d422b6c724404f805a00d4a09884f10be113ca3d402d855e00b2020c0af002a134a016c00f07020064005829b002608bc001802d008200644f3800f063a013c04090a51f561dcc17e85411321013e1178019000600b44f3800f063a17f402790671cfe4d848448c93293e3f62027c22f000600b400c89e7006a504c42487f7109a241c007831d0dea013c3b98862809f0c1c7cd4041887e02c422084a9013100b614d837b16720d6c007838114da0e0c12080ab00ae2244487831d04e2000c01a941310921fdc4258901108e229442985fd005a0104852913d0fae049a020c0570bfa00640278041022239fc0d2949f195a3f6202bc07f0a9211ba027c5fd003201040888faf1cfe4d84849949f01424f6a020c77300c2463a016c0811f360c1c57b400f80060abc14d83bb00260a5c13880130082504c42487f7001e062c12d85fd08a650ec7db400f9e0e074c1838eb6801703a4ab44003800601b400c80e90331000e027829b2a7e0e04117835b0032004c00581f1005a36dc6e78e191b0217f457688470fe6015c0298e1b0ee6264400184e90a4e14f4707915708465634436827d1c11000e0098e1b0ee62bb44258901109a221c4278819007617f400c8dcf293e384c24d81dd124e003c00180d1077e1724953889480af004c005953f005a08bc70c804f03e2360400c8dcf293e37148e6818f17863822016c013045e002c14d802d298e36e4036873d0a0a4752016c013045e013c0058d1b10921fdc4258901108e17dc14d836d07020e0c1bd835b003200b4036814900ee015c24995e7087e115c4a7868900e61cd46dd8e0d1c0a108c4ba823080af2ce402b8ed3002a56ca03bc01303e2006403b8bc70936033c70b4077802607c401d800f0d9a015a030c5cd0dd5015e59c8a6d048202ac447882d032a085c0b291f908e900b6009804f001607c400c8d71019e3612007c01302fe462c70b400b809e0a6ca9f822f003200d4044808104e6211c42787f31056002c80d8e9f1f76032479491eb2bce175422b90b5087e25a402b90cd0a160d62005c0352a7e013c0448273108e216c04080190bfa002c0168077026e21b4007842300c24c0c11195e7087e24cc061826717863f9203bc3810706166a016c03504e6212c480953f045e0ddc750918f09d2199474a84231d1d002e01a953f009e022413988470fe6216c040829b003202dc005800f093604dc43693031f723f9c3498061089218849be400baa7e02240278081006a08bc13980b70bfa212c480829b07020e0c00c80130eee002c0298797005a3fac5e180a4805b54fc8c787730cca13e486082bd1fce02ec4fd869327ca01dc016400baa7e013c0448081006a09cc2fe884f016e206410580c50316002a062d53f02a63c9205bce9b09f23a82052d0d50afe431a044c035053654fc11785f726ae211c42788490fe6203c3fb806d0112579c21f822b08ae06448ea8fb0811301b4052935710921fdc427880f108e214c3f9885b0bee00d4027829b0032579c21f80c5001e124c22b822b01124c0c05b8fb3019f1dcc06740b7860e4f6c85680b71fb9033e37a86ea818b1fcc2fb803508ae08ac06240c983160caa052d35710921fdc42387f30bee0a6ca9f8381045e029403695e714da115c0c8852925f60c1c7d840a5a6ae21243fb88470fe60a6c1c0838306f60d6c130806d2bce2ce4536843f08ae0904055852925f603147698541002a12dc28889f108de2f4c0528be0818b3a241838e46816f0b44b4e40a1aa324f3a044d06d23aa3e72036c0190446013e100822f2a7e0c7400982711c3e09e442487f7009e02dc04480a1002654fc05b83bd00da126c24980c51c2e383421182ef1c21031628080d513f61cd44a68d94816f004c39e85011b390226027953f063a004c04480a19b36140470d4089809e54fc117831d002609c470f8279108e214c1d8829b06f60d6c00c806d011204446dd861b04322ce405085cd0df20fac8ff40a18026511c0918e0d27e627ec7024089863a004c1388e1f009e0a6c1c083830a02004c6c4970923a901b60098d850a0235b2027d53f045e0c7400982711c3e09e442487f7109e203c03680cf063a0a6c117804e80db0314a9f822f063a004c1388e1f04f2213c40783bd05360064036837710da003c20e80610112074c7808e908113211c04485011d7d) (ReplayFast.packedGroup 6 0x4c000813d0032098419181a91c3e09cc423884f10b604a404b8009024a4f5c302918d01464c0416880b5079a0f2c015811f036201d44d5834702c20432005c0030026000409e8e1906f2380a004c00304e2004c15983f90229001e13b81c08003019c0058019009e0004019800f000e002422d80b1095213f42044009800609c4019800d000200d40d690e5109a21ec00c829f00110006001800d006600d413881ad21ca213c01788490fee203c00c83250762004c4668e8d004a13f40c990d9000221e43228cdb0c2a57d2012c033000609c40098019001a3a344668035035a4394427802f10921fdc407832507620094851400f801e00340098033296e00d40018271035a4394427880f005e0a7c0c98a44805f40e427e9058801f00d4006800f006609c476890e5109e203c01788490fee000c01f84fd006d00fe85190a704c6421a019c00d000654fc746874900ae00cc22b8b548067015c00680032a7e3a3401a827910921fdc427880f003209c419283b1077a003c01780258c8a336c30a8193000257d443c4007800e002c00c804e800f003401a8003003209c40128007053e06b4872884f109a217c43d800928f6003400c8003006a09c40d690e5109a21ec2278009a07240047d6806d214d001e00680350006006400982711da223348728aad108e213c4249039200239f48518193188a1cec435880f10321fdc00080070012016c02e864519b621e42e3810501a20c0c1698615122656aa017c5cf2169003e01a800304e621243fb884f101e211c3f9800d20aa17dc0074025800654fc0068e8d0151003e82a822b207d003600781290d1a00cc012800b000600640098271064a231c017898b202a02848c4800d05ce0f2c1e681af004200ac26680b9046e011a006c0030142462424a898b003209c419283b1016a00fc14f800d08b655346628181260d00fe09487490e624af45a280152d3500be00c800304e20c9400781290d1a002c009802f231200fc0d780b500420f2c1e681830056133405c811f01ce031c022403f8016003c094868d005e00640018271064a231c01289e7006a504c427880f108e214c42d82d1007e0a7c025845b016d00fe1688003002609c41fc807b007e51e40488fd90e76264201fc0031cfe1cc44c84033887e003c00581290d1a00be04e8040801f003c012800b006618dc14f803f05a20b9c00c8003006a504c4238853155a213c407804b016e09c419283b1109a21ec42d802f00ee59bcb368743013100be0948aad006a504c427880f108e2294001845b08ee2cdc11991fb11262324a31802f169612a47d282cb2061012e9f985cf1f2900fe00c800304e20c941d88aad006a504c426887b109e20640d780b501ba0f0403b803f014a022409482c90d5e198c16b86d723021a3a019c2710006004c159804b05a20fe4173828d0016006419288c7000604a43a4838b001e2ab40128035282621243fb884d10f6213c40c884710d6216c2fe801900f61b2c02f947901223f640fc8fc1188a064c20f85c70af2119c1b480070012016c06880330605017e00182712cfa1d92025c2710006004c1598019016a012c4bf934b00a212dc1b9850e8097004c007802508d22d22007c025001602ec02586270c6e10fc001801904e20a7c1928061001e03a4070966f2da210e2007c003003210fcb67806105ce27fc168844f025210fc01a9413109a21ec42388530bfa000c130807700fe064c00780ab1f5e1ce427c86f510f226441b48fa90fae1db419a82250cde3e941ff86aa801f064c0948019000609c419283b1006a504c42589010bfa04447c7873900be4e7443c80850c3a188c0078ffc80ff00d4a09884710a617f4001801900263fbcb838f9500be0a1c9ce833b0b9218743b786d680c300640018271064a10fc0d780b5026a03741fb83c100fe19fc1cf404b887e02ec138800300260acc012806105a20b9c16d828f010600d4a09884710b6002c00c87490096013cb8680f128f205e40898fce8177009401a9413108e214c00180190026110405d82d1053e113c22480b6817706bc0128013088210fc0058003003209c414f80b5064a03741fa83f7078202ec03fc019000609c419283b100fe113c05240bb8cfe0b24a0e801b0ad502de7d1902f1fee02ae02f8331050d028608b80a0814b00d4a09884d10f6000c00982710566026431b8088814331bc17d409980323f647c58fc100da3f22044c0352826213c40c803f07ba212c480884710a6216c2fe9301260a44fc17693110eaa06c435791030f920414484866f230221f459292d10616187c94f407f806a504c426887b0006113c03bc0191cfe391472a8e4d00db1ce40c993b280c310fc0018019002609c4159897f08810096001801904e20c94030805704e2000c009953f056600d4a09884f101e211c42d800b00321d24027802505a20a341fc82e700da21b41bb8cd928f24c1c7e7406d8e922d84b3e873128f23f3a012c74902520a04427880f035e02d403680250796460436089090cf901ce05a8135079600840c1860680db213443d884f101e397439885cf03263a1406d836880c309c40018019064a000ca9f800b00ae17f401a87492bce115c03688c700e6018439881ff03ae1504a6b407382521a34a09884d120e17f4a6d8cdb097602e42e583d10e1a)))) (q (q (ReplayFast.packedGroup 6 0xe040008257002203dc00a812300b60a740498013002e1c242a78069028a1314a9b807120b5005e02d832d01ee095c00a806f00ae02c2009c065043a01bc1964007800600040f3808c8003000c1c08123038202bc04d8009087a0a0c007800105320c6400c800723661e5c8d0800307020a0c5ca801704fe572c2b8800307020a0c0a48029013610fc0e0818319d6009409e94d5002613f401e402582520e2c012802a8033003c0608003070202bc1418001172a0a640918017029200a40e08009087e00aca668019004b5c642bc872703ae59f200cc1c100060e040c180192a0214e4b464001801e000c1c080af013600a421e81c10012048c159802d004a297c084800100e214e48e14001800602bc04d838105660704004802502121dac014802b021e048c016800f050605440ac814900b210f42348ed10072010401a8043027a00040ce942e8073161401c4025800602bc1c0800f005207040048025007701c4033968c804b000c1c080af0052026c15994cd0056043c091802d001e0a0c0a881590292016421e81c1001211a40128039883a04a41c597190af216ec39388df017e230c2f694630721003e0018ac9015d001ea598054800b21cc11e8b408007000c002953f054e001c02184fd0061001e002829f054e54fc091803f01e6013c079824d00bd001601c803b007e001402e8129000e09fc04b800f23d611a425b841d0a8212ec5a2825316d5001e3508015000e00d202ec123000a00fc0bc80f3056601740278177002e5124b51403b807e5442017c03b09fa00ba01fd189007354d4ab081b50509001601c803f00e60054002807900d6025a039c03f00720014079803f02460174557403fa31200e6a9a82b1159900de12b947d12c1000e11782af0005009621f80432df20092019c43f004600d4021803300022b5a012c039006a00c4192832d0ee6140c0008939007e199401284f105e600da00cc2a52892006200bc017035d0076168801c80430b4401040018002023a037c06f035d01c600080ac80db0b4406c406780020d2a032cce7035d018e15f81ae80c300045c7405f80021fea02ed71b035d016e86d81ae80af5b440d74055a5e206ba029cbb7035d014607a81ae809f54ac0d7404b80025292023c2dd035d011616081ae808700047a6404180023d5a01fc0011ea900ee0008f74807300047a5403780023d4a01ac0011eb100ce0008f2e806300047ad402f80023e22012c0011ea1006609e808120565114810814301dd00265668009053a026c05a8003003200147b880f28033000400282a5087e005404a8317069604fc00082a51f0a010c20383971e65004e72a903700623e52004c0030e92002414c80b504fe0c8418a8131035203cc00181a902b9002600182b3016a0a3400480010e9200541d883d10056004cb8c8585069648c45a2401387a200ac1e38749000204a41c5834b1eb62d141f68b328013002400180b505320c5413f813106424624141809701e6003e0dc80ca801300240019188801700047ad871d1e9a140cb6a40098002000c159834b0012007c0bc8a79170e3d647ad8ba50ee207fc7aa40098002000c1a58b45005604a45c384bb245a2d82001c37b055a000c18e82a3001a146c1c08383053602d4151831d0626002ca88800105a2005404b8bc30012150409f8dad1e6617fc7c440098002002402a8b6280170e041c1951101a60a8c18e8381070602d418980150a3e025c05984df2d16000401c823f165a04a41ad80a7291205ec02a833d00162d12006c0010bd613f47b5400b8002390439a869d1f1100260008f85010e3e1a001c07d028200541c18001054652440018dad1b5e1cd409f4003801204fc0014009800252440c582fe800f025c2a0813e800700040808eae80030004001801904e20c944638328800300240038013001254fc9868271053e06b4872884710a60034000845b00150006006843f04e2000c00c800906520c94a9f800100262ab407d8ae503fe56c42ad85a5002a167a006c271000600640048329064a0a7ca9f8013000204f400696cf015e02c400a808b09522b9453696fb05ce0f2c00d8064801b004c004953f04e2006400183250652000405780150116025c00680fb15ca07fc00782e7003605b40d7400f816254fc0a78c790cf1003613880030032002419480af011654fc14f8013261a06b4872884710a6002c00095b110ee53040da87e512e5002e0018013000204f400c8db31b8e25ac6f8400980ce09c400180130566000409e8019001200342588847109e229442f800b087e0094028807123c60b9c05e800e804b004c25184a915ca51ec6fd81391aed003ea3e8178801b002422b800b801209c400180130566000409e801912fe48143a482e702f251f4af840098026002498684b1088211a4005884f10be0034050947a801b004c2208003000204f46f883791bf10026001827100260acc000813d0032003402983250e920024af3800f03fe009400a84b70b4a1674039402583fe01c42d3859f079a03fc08c8179148e18fa007c43f0032000c138832500121d2400982b3000204f40078025002a46940bc8157292615da012c071004a0b9c1e5881100c5009607f8119021e05e431f967d02ae291c31c400f8006004c000813d1afe385c7098dff00760962006c00304e2) (q (ReplayFast.packedGroup 4 0x12a004c00102521f2409086af054e18dc0e08183000e2dfc55787eb0daa53cc58f890f006a00c43b683da800f000432f87e7151a1d1a002c001079a1f8409783c3013d000e0008121000600840c1865080072b34af840018006001407b8257002a00041c08123054e0ac414f805b035221740b4815900a2001c004867b001a0c5c1e9806f29590026a3e885d2a7e00dc0259536800f27b42a5400583820004a9f80030702048c15382b1053e06a40ac81510012195c3278007000a0c9436793f900be548c0299316800b001c0e080030702060c00082a7053e0ac40d4953f035a0024019800f0292007c1d88317078e473c094802b07165c642bc858522be00140d88b26800f000c1c08001054e0ac40d4953f0012193c32b800f02a2007c42e81230d06003418b83d3075e01141d080470ab2001a006c0030702007c42e8001001a13141b1804523d219ea004c00f2be1001e4b8805e8003000c1c0800104ae00440038009054a51f40cf953700260a940b340138006000407b86a30056002400a829902460e0412b801104d2001c15281a91402052402a8063056a131495f8b870dba2cca004c0070006000407b8257002a0e04009809b0d4200248bc82b300762fd2009c00700060e0400082570022004ca3e8da900c254da009c0070006) (ReplayFast.packedGroup 3 0x125a003c0010036066a002c00102521abc41083cb005615c445a811f000e002c9638913121220dc43e816f092e0014533400b823e04a4535847713462ca43aa81b1009900264898909106e208c43e880702de125a003c0010252006c25d8b330e0e01b2002c0e71d25000e0008003024200142658007004214dc23b40078996060c2a380070975001600081c100060a9c14f8005024204a435782b12a7e18dc07380090faa0d24a0486e30ae255bc05f800b004200345e882551fa5003600081c100060a9c14f80052c265332005c5450326002a004c00105620a9ca9f8121170200240108a7516a20954008917b25e6))) (q (ReplayFast.packedGroup 2 0x6c002801d096e08dc30680070012019c31b953f0cfa00bc489868d004e2caa004c1290f921abc01180090cfa396439b87330d1a18f45954007825212ec0cb8b32800b000409081290d5e000c41083cb005646942b88289116a006c00a8005000e012403c800b0cfa055472c400b9216245c00482390a12) (q (ReplayFast.packedGroup 1 0xc8d28571104204841e583b1116a00540158005099a2cd407381b11f02031c5b140058002000c41083cb005604a48d285710d4a0a2409083dd116a) (ReplayFast.packedGroup 0 0x837b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35031 : (runProg 6 (evenMask 217) (s35031,get4 s35031 0) p35031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h44 h84 h86 h88 h90 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7595,(R u1 Z3 1)⟩,⟨Z717,Z4684,Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5955,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6853,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3594,(R Z7731 u122 122),(R Z162 u20 20)⟩,⟨Z917,Z4980,Z917,Z917⟩,⟨(R Z1918 u102 102),Z6159,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z7001,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨(R Z1259 u26 26),(R (R Z5314 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6502,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u113 Z2955 113),Z7129,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,(R (R Z4128 u22 22) u86 86),Z562,Z562⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5414 u22 22) u86 86),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u42 Z2359 42),Z6728,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3211,(R Z7282 u122 122),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,Z7633,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4757,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z6015,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6885,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7765 u122 122),(R u1 Z195 1)⟩,⟨(R u84 Z1004 84),(R Z5023 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1948 u40 40),Z6218,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7035 u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3868,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1331 90),(R (R Z5349 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2241,Z6563,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z7161,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z605,(R (R Z4274 u22 22) u86 86),Z605,Z605⟩,⟨Z1482,Z5666,Z1482,Z1482⟩,⟨(R Z2397 u106 106),Z6751,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7352 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R Z7659 u122 122),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4829 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z1820 44),Z6067,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2670 u20 20),(R Z6916 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z249,Z3679,Z7812,Z249⟩,⟨Z1064,(R (R Z5080 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 Z2073 104),Z6314,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2849 127),Z7066,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3986 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5369 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6614,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3115,Z7221,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),(R Z4336 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),(R Z5757 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2503 u108 108),Z6784,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),Z7413,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,Z7693,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4920,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1856 104),Z6118,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,(R Z6981 u122 122),Z2694,Z2694⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3759,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),Z5144,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z6442,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2897 104),Z7108,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z513 15),Z4076,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1404,Z1404⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7240,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4580,Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6827,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z7465,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7601,(R u1 Z9 1)⟩,⟨Z721,Z4704,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5970,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z6860,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3613,(R Z7740 u122 122),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),Z5002,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1929,(R Z6168 u122 122),Z1929,Z1929⟩,⟨Z2756,(R Z7008 u122 122),Z2756,Z2756⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2156 42),(R Z6530 u122 122),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2968 42),Z7135,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z579,(R Z4156 u102 102),Z579,Z579⟩,⟨(R u84 Z1438 84),Z5465,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2363,Z6732,Z2363,Z2363⟩,⟨Z3218,(R Z7292 u122 122),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7640,(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R (R Z4787 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R Z6026 u122 122),Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6893,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3645,Z7773,(R u1 Z213 1)⟩,⟨(R u84 Z1011 84),Z5045,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2004 104),(R Z6230 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2808 63),Z7042,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5353 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6570,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3062 127),Z7170,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1495,(R Z5708 u102 102),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6755,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7358,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7666 u122 122),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4857,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1827 44),Z6090,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,(R Z6931 u122 122),Z2678,Z2678⟩⟩,⟨⟨(R Z268 u22 22),Z3686,(R Z7817 u122 122),(R Z268 u22 22)⟩,⟨(R Z1071 u86 86),(R (R Z5085 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6339,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2859,Z7074,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨Z1381,(R (R (R Z5373 u22 22) u86 86) u102 102),Z1381,Z1381⟩,⟨(R u44 Z2262 44),(R Z6626 u122 122),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7226 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4428,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z5777,Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6810,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z7424,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,Z7697,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4941 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1868 u108 108),Z6124,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2713 49),Z6986,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5151,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6453,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7114,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4088 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5394 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,(R Z6710 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z7246,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4604 u102 102),Z697,Z697⟩,⟨(R Z1627 u24 24),Z5858,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6831,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z7486,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7619,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1754,Z5990,Z1754,Z1754⟩,⟨(R Z2593 u122 122),(R Z6873 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u84 Z177 84),Z3617,Z7746,(R u84 Z177 84)⟩,⟨(R u84 Z950 84),Z5010,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1933,Z6190,Z1933,Z1933⟩,⟨(R Z2776 u22 22),Z7014,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1315 90),(R (R Z5325 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,Z6539,Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z7143,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4180,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1452,Z5504,Z1452,Z1452⟩,⟨(R u42 Z2367 42),Z6737,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3225 u122 122),(R Z7331 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7644,(R u1 Z36 1)⟩,⟨(R u79 Z753 79),(R (R Z4791 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z6034,Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6904,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R Z7786 u122 122),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5054,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),Z6270,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2824 63),(R Z7052 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1343,(R (R Z5360 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 Z2250 44),Z6586,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3079 44),Z7177,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4292 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z5723 u102 102),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6768,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),Z7368,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7683,(R u65 Z69 65)⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1834,(R Z6098 u122 122),Z1834,Z1834⟩,⟨Z2684,(R Z6970 u122 122),Z2684,Z2684⟩⟩,⟨⟨(R Z272 u22 22),Z3730,(R Z7842 u122 122),(R Z272 u22 22)⟩,⟨Z1129,Z5101,Z1129,Z1129⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6409,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7097,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z488 90),Z4044,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1388,(R (R Z5378 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2304,Z6666,Z2304,Z2304⟩,⟨(R u63 Z3125 63),Z7230,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z680,Z4512,Z680,Z680⟩,⟨(R u90 Z1545 90),Z5786,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),Z6816,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7441,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,Z7709,(R u65 Z128 65)⟩,⟨Z864,(R (R Z4946 u22 22) u86 86),Z864,Z864⟩,⟨Z1892,Z6134,Z1892,Z1892⟩,⟨(R u113 Z2727 113),(R Z6991 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5164 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2144 42),Z6458,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2912,Z7118,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z543 79),Z4104,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,(R (R Z5405 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2348,Z6718,Z2348,Z2348⟩,⟨Z3194,Z7251,Z3194,Z3194⟩⟩,⟨⟨Z706,(R Z4615 u102 102),Z706,Z706⟩,⟨(R Z1631 u24 24),Z5869,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z6839,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7577 u122 122),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R Z7629 u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z739 15),Z4740,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u106 106),Z5998,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2597 49),Z6881,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3632,Z7757,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5017,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1943,Z6199,Z1943,Z1943⟩,⟨Z2781,(R Z7026 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u104 Z392 104),Z3854,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1322 90),(R (R Z5342 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2236 u108 108),Z6555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),Z7150,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,(R (R Z4262 u22 22) u86 86),Z594,Z594⟩,⟨Z1470,Z5615,Z1470,Z1470⟩,⟨Z2384,Z6742,Z2384,Z2384⟩,⟨(R Z3229 u122 122),Z7341,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7650,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z4796 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z6058,Z1814,Z1814⟩,⟨Z2655,Z6909,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z238 65),Z3668,(R Z7796 u122 122),(R u65 Z238 65)⟩,⟨(R Z1044 u22 22),(R (R Z5076 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2062 104),Z6302,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2840 127),Z7059,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1355,Z1355⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6594,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3087 44),Z7199,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4302 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5747,Z1516,Z1516⟩,⟨Z2454,Z6777,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7392,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7687 u122 122),Z88⟩,⟨(R u79 Z792 79),Z4911,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1848,Z6106,Z1848,Z1848⟩,⟨Z2690,Z6974,Z2690,Z2690⟩⟩,⟨⟨(R Z294 u86 86),Z3739,(R Z7852 u122 122),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),Z5134,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2099,Z6414,Z2099,Z2099⟩,⟨Z2886,Z7103,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4057 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1393,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1393,Z1393⟩,⟨Z2319,Z6690,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z7236,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4554 u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6820,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z7452 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3582,Z7727,Z141⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4950 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1897,Z6146,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6997,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1247,Z5188,Z1247,Z1247⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6490 u122 122),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u49 Z2930 49),Z7124,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R (R Z5409 u22 22) u86 86),Z1430,Z1430⟩,⟨(R u42 Z2354 42),Z6722,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3200,Z7262,Z3200,Z3200⟩⟩,⟨⟨Z712,Z4644,Z712,Z712⟩,⟨Z1655,Z5887,Z1655,Z1655⟩,⟨(R u49 Z2546 49),Z6845,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7589,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z7596 u122 122),(R u1 Z4 1)⟩,⟨Z718,Z4688,Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6854,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z163,Z3595,Z7733,Z163⟩,⟨Z934,Z4981,Z934,Z934⟩,⟨(R Z1919 u102 102),Z6162,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z7005,Z2750,Z2750⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨(R Z1260 u26 26),(R (R Z5315 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2153 42),Z6521,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2956 113),Z7131,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5415 u22 22) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u42 Z2360 42),Z6729,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3212,Z7287,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,Z7635,(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4764,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6889,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7766,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5025 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1977,Z6222,Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7036 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3873,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1335 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6566 u122 122),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3056 127),(R Z7162 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z612,(R (R Z4275 u22 22) u86 86),Z612,Z612⟩,⟨Z1490,Z5700,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z6752,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),Z7353,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7663,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4836,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R Z2671 u20 20),Z6920,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z251,Z3680,Z7813,Z251⟩,⟨Z1065,(R (R Z5082 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u104 Z2074 104),Z6318,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2850 127),(R Z7067 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4014 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5370 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u44 Z2259 44),Z6618,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7223,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4340,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1530,(R Z5759 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6785,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z7415,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z7694,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4937 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),Z6119,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2700,Z6982,Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3761,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,Z5146,Z1167,Z1167⟩,⟨(R Z2134 u106 106),(R Z6445 u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2898 88),Z7109,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z517 15),Z4080,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1413,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨Z2330,Z6703,Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z7242,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4584,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6828 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7467 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7604 u122 122),(R u1 Z12 1)⟩,⟨Z722,Z4708,Z722,Z722⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6861,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3614,Z7742,(R Z167 u20 20)⟩,⟨(R Z941 u20 20),(R Z5003 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1930,Z6174,Z1930,Z1930⟩,⟨Z2764,Z7010,Z2764,Z2764⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1267 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u42 Z2977 42),(R Z7136 u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u44 Z580 44),Z4160,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1439,Z5469,Z1439,Z1439⟩,⟨Z2364,Z6733,Z2364,Z2364⟩,⟨Z3219,Z7297,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7641,(R u65 Z32 65)⟩,⟨(R u79 Z749 79),(R (R Z4788 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,(R Z6027 u122 122),Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z6898,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7774,(R u65 Z221 65)⟩,⟨(R u84 Z1012 84),Z5046,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2006 104),(R Z6231 u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2811 63),Z7043,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 Z2247 44),Z6571,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3063 127),(R Z7171 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4279 u22 22) u86 86) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1496,Z5711,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6761,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7359,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z7674,(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4866,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1828,Z6091,Z1828,Z1828⟩,⟨Z2681,Z6943,Z2681,Z2681⟩⟩,⟨⟨Z269,Z3688,(R Z7839 u122 122),Z269⟩,⟨(R Z1072 u86 86),(R (R Z5086 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6342,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2860,Z7079,Z2860,Z2860⟩⟩,⟨⟨(R u42 Z472 42),Z4030,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1382,(R (R Z5374 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u44 Z2267 44),(R Z6627 u122 122),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R Z3122 u108 108),Z7227,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,(R Z4436 u102 102),Z669,Z669⟩,⟨(R u90 Z1538 90),Z5778,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2515 49),Z6812,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z7425,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,Z7702,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4942 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6988,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3765,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5153,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6454,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u104 Z2902 104),Z7115,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z525 15),Z4092,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5395 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2344,(R Z6711 u122 122),Z2344,Z2344⟩,⟨Z3177,(R Z7247 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z702,(R Z4606 u102 102),Z702,Z702⟩,⟨(R Z1628 u24 24),Z5862,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z6836,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R Z7487 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7620,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4733,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5991,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2594,Z6878,Z2594,Z2594⟩⟩,⟨⟨(R u84 Z181 84),Z3618,(R Z7747 u122 122),(R u84 Z181 84)⟩,⟨(R u84 Z951 84),Z5011,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1934,Z6194,Z1934,Z1934⟩,⟨(R Z2777 u22 22),(R Z7015 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u104 Z386 104),Z3831,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1317 90),(R (R Z5326 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z7144 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4184,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1464,Z5598,Z1464,Z1464⟩,⟨Z2368,Z6738,Z2368,Z2368⟩,⟨(R Z3226 u122 122),Z7332,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z7646,(R u1 Z37 1)⟩,⟨(R u79 Z754 79),(R (R Z4793 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z6042,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6905,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3663,Z7791,(R u65 Z232 65)⟩,⟨(R u84 Z1020 84),Z5056,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2013 104),(R Z6290 u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2826 63),Z7056,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1344,(R (R Z5361 u22 22) u86 86),Z1344,Z1344⟩,⟨(R u44 Z2251 44),Z6587,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3080,Z7186,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4294 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z5724 u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6769,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7369 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R Z7684 u122 122),(R u65 Z70 65)⟩,⟨(R u79 Z789 79),(R (R Z4905 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 Z1838 44),(R Z6099 u122 122),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2687,Z6971,Z2687,Z2687⟩⟩,⟨⟨(R Z273 u22 22),Z3733,Z7849,(R Z273 u22 22)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),Z7098,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z491 90),Z4046,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1389,(R (R Z5379 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2316,(R Z6670 u122 122),Z2316,Z2316⟩,⟨(R u63 Z3127 63),Z7232,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z682,(R Z4518 u102 102),Z682,Z682⟩,⟨(R Z1550 u86 86),(R Z5794 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6817 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7444,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7710,(R u65 Z129 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4947 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1893,Z6135,Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6992,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5179,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2145 42),Z6472,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2920 49),Z7119,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4108,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,(R (R Z5406 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u42 Z2349 42),Z6719,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3195,Z7254,Z3195,Z3195⟩⟩,⟨⟨Z708,(R Z4616 u102 102),Z708,Z708⟩,⟨(R u88 Z1643 88),Z5870,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),Z6840,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7585,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7630,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6006,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),(R Z6882 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3633,(R Z7758 u122 122),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5018,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1944,Z6202,Z1944,Z1944⟩,⟨Z2790,Z7031,Z2790,Z2790⟩⟩,⟨⟨(R u88 Z393 88),Z3861,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1325 90),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2237 u108 108),Z6558,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),(R Z7151 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z599,(R (R Z4266 u22 22) u86 86),Z599,Z599⟩,⟨Z1471,(R Z5623 u102 102),Z1471,Z1471⟩,⟨Z2390,Z6745,Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z7343,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7651 u122 122),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R (R Z4797 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨Z2664,Z6913,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3670,Z7805,(R u65 Z239 65)⟩,⟨(R Z1046 u22 22),(R (R Z5077 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2063 104),Z6306,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2841 127),Z7060,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5365 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6595,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u44 Z3091 44),Z7215,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4306 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5748,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2478 u40 40),(R Z6778 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),Z7395,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7688,(R u1 Z89 1)⟩,⟨(R u79 Z793 79),Z4915,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1850 104),Z6110,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u84 Z2691 84),Z6978,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1156 88),Z5136,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,Z6418,Z2122,Z2122⟩,⟨(R u104 Z2888 104),Z7104,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4058 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1394,Z1394⟩,⟨Z2326,Z6691,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7237 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4560,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5812 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6821,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7458,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z146,Z3585,Z7728,Z146⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4951 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1911,Z6147,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6998,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1248,Z5189,Z1248,Z1248⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6491 u122 122),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u49 Z2932 49),Z7125,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4120,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5410 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u42 Z2355 42),Z6723,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3201,Z7269,Z3201,Z3201⟩⟩,⟨⟨Z714,Z4648,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5915,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6846,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7591,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,Z7597,(R u1 Z5 1)⟩,⟨Z719,Z4692,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5959,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6855 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3596,Z7738,(R Z164 u20 20)⟩,⟨Z935,(R Z4982 u102 102),Z935,Z935⟩,⟨(R Z1920 u102 102),Z6163,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z7006,Z2753,Z2753⟩⟩,⟨⟨Z364,Z3817,Z364,Z364⟩,⟨(R u90 Z1262 90),(R (R Z5316 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2154 42),Z6522,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2958 113),Z7133,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,Z4152,Z567,Z567⟩,⟨(R u90 Z1436 90),(R (R Z5416 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u42 Z2361 42),(R Z6730 u122 122),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3213,Z7290,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,Z7637,(R u65 Z29 65)⟩,⟨(R u79 Z746 79),(R (R Z4784 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z6019,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6890,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7767 u122 122),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2001 u40 40),Z6223,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7040,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5351 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z6567 u122 122),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3057 127),Z7167,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4276 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1491,Z5704,Z1491,Z1491⟩,⟨(R (R Z2399 u102 102) u106 106),Z6753,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),Z7354,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7664,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4850 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R Z2672 u20 20),Z6922,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z260,Z3682,Z7815,Z260⟩,⟨Z1069,(R (R Z5083 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 Z2076 104),Z6326,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2852 127),Z7069,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R (R Z5371 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u44 Z2260 44),Z6619,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3119 u122 122),Z7224,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4352,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R Z5760 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2510 49),Z6790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z7422 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,Z7695,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4939 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,Z6121,Z1860,Z1860⟩,⟨(R u49 Z2706 49),Z6983,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6446 u122 122),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u104 Z2899 104),Z7110,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z518 15),Z4084,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5392 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2338,(R Z6706 u122 122),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7244,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5833,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6829,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3296 127),Z7476,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,Z7609,(R u1 Z16 1)⟩,⟨Z723,Z4716,Z723,Z723⟩,⟨(R u42 Z1723 42),Z5982,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2574 113),(R Z6862 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3615,Z7744,(R u84 Z175 84)⟩,⟨(R u84 Z948 84),Z5006,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z6182,Z1931,Z1931⟩,⟨Z2767,Z7012,Z2767,Z2767⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1268 90),(R (R Z5321 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2191 44),Z6535,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2987 u26 26),Z7139,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u44 Z581 44),Z4168,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u84 Z1440 84),(R Z5479 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u42 Z2365 42),Z6735,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3223,Z7299,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R Z7642 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z751 79),(R (R Z4789 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u113 Z2633 113),Z6899,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R Z7775 u122 122),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5051,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2007 104),Z6254,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2814 63),Z7050,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5355 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 Z2248 44),Z6578,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3068,(R Z7172 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4282 u22 22) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1497,Z5713,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7360,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R Z7677 u122 122),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R Z4874 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1832 44),Z6094,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2682 84),Z6961,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3725,Z7840,(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R (R Z5087 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6346 u122 122),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2870,(R Z7081 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R Z480 u26 26),Z4032,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1383,(R (R Z5376 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2295,Z6662,Z2295,Z2295⟩,⟨(R (R Z3123 u108 108) u122 122),Z7228,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨(R u90 Z1539 90),Z5783,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2518 49),Z6814,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),Z7426,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7704 u122 122),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z6131,Z1873,Z1873⟩,⟨(R u49 Z2718 49),Z6989,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),(R Z5160 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2141 42),Z6455,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7116,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z4098,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5396 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3182,Z7248,Z3182,Z3182⟩⟩,⟨⟨Z703,(R Z4612 u102 102),Z703,Z703⟩,⟨Z1629,Z5863,Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z6837,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R Z7488 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7622 u122 122),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R Z4735 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5994,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2595 49),Z6879,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,Z7755,(R u84 Z183 84)⟩,⟨(R u84 Z952 84),(R Z5012 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1941,Z6195,Z1941,Z1941⟩,⟨(R Z2778 u22 22),Z7024,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3832,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1319 90),(R (R Z5340 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2231,Z6547,Z2231,Z2231⟩,⟨(R u63 Z3030 63),Z7146,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z586,Z4188,Z586,Z586⟩,⟨Z1465,(R Z5599 u102 102),Z1465,Z1465⟩,⟨Z2377,Z6739,Z2377,Z2377⟩,⟨Z3227,Z7333,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,Z7648,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R (R Z4794 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z6050,Z1812,Z1812⟩,⟨Z2645,Z6906,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z7794,(R u65 Z233 65)⟩,⟨Z1023,(R (R Z5073 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2029,(R Z6291 u122 122),Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z7057,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z429,Z3884,Z429,Z429⟩,⟨Z1345,(R (R Z5362 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u44 Z2252 44),Z6590,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3085 44),Z7190,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4298 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z5739,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6770,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7376 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,Z7685,(R u65 Z71 65)⟩,⟨(R u79 Z790 79),Z4908,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1841 u40 40),Z6102,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u84 Z2688 84),Z6972,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z275,Z3735,(R Z7850 u122 122),Z275⟩,⟨Z1142,Z5117,Z1142,Z1142⟩,⟨(R u42 Z2084 42),Z6411,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7099,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z496,Z4048,Z496,Z496⟩,⟨Z1390,(R (R Z5380 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2317,(R Z6671 u122 122),Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z7234,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z686,(R Z4520 u102 102),Z686,Z686⟩,⟨Z1553,(R Z5805 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z6818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7445,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7720,(R u65 Z130 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4948 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1894,Z6138,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6993,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3793,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5183,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2146 42),Z6482,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2921 49),Z7120,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4112,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1428 84),(R (R Z5407 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2350,Z6720,Z2350,Z2350⟩,⟨Z3197,Z7255,Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4620 u102 102),Z709,Z709⟩,⟨(R u88 Z1646 88),Z5872,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2544 49),Z6842,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z7587 u122 122),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R Z7631 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4749,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R u49 Z2607 49),(R Z6883 u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z189,Z3635,Z7763,Z189⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5019,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1945 u40 40),Z6210,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2800 u102 102),Z7032,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u104 Z394 104),Z3864,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1326 90),(R (R Z5344 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2238 u108 108),Z6559,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z602,(R (R Z4270 u22 22) u86 86),Z602,Z602⟩,⟨Z1478,Z5659,Z1478,Z1478⟩,⟨(R (R Z2395 u102 102) u106 106),Z6746,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7344,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,Z7657,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R (R Z4798 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z6063,Z1817,Z1817⟩,⟨Z2668,Z6914,Z2668,Z2668⟩⟩,⟨⟨Z244,Z3672,Z7806,Z244⟩,⟨(R Z1048 u22 22),(R (R Z5078 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2064 104),Z6310,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),Z7062,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R Z5367 u22 22) u86 86),Z1357,Z1357⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6598 u122 122),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3093,Z7217,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4308 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5749,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u104 Z2494 104),Z6781,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),(R Z7396 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,Z7689,(R u1 Z90 1)⟩,⟨(R u79 Z794 79),Z4917,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1851 104),Z6111,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2692 84),Z6979,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3756,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),Z5138,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),Z6426,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),(R Z7106 u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4059 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1400,Z1400⟩,⟨Z2327,Z6694,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z7238,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4568,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5813 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6825,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7460 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z152,Z3589,(R Z7729 u122 122),Z152⟩,⟨(R u90 (R u84 Z904 84) 90),Z4962,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1912,Z6155,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6999,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3810,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1256 u26 26),Z5190,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6494,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u113 Z2952 113),Z7126,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4126 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2356,Z6725,Z2356,Z2356⟩,⟨Z3202,Z7270,Z3202,Z3202⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5947,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6847 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z7593,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7599,(R u1 Z8 1)⟩,⟨Z720,Z4700,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6859,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3602,Z7739,(R Z165 u20 20)⟩,⟨(R Z938 u20 20),Z4987,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u102 102),(R Z6166 u122 122),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,Z7007,Z2755,Z2755⟩⟩,⟨⟨(R Z375 u40 40),Z3823,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z5317 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2155 42),Z6526,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z2961 u122 122),Z7134,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4154 u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u84 Z1437 84),(R (R Z5417 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2362,Z6731,Z2362,Z2362⟩,⟨Z3217,(R Z7291 u122 122),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3403,Z7639,(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R (R Z4786 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,Z6022,Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6891,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3644,(R Z7768 u122 122),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5043,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2002 u40 40),Z6226,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,Z7041,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5352 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6568 u122 122),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3061 127),(R Z7169 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4277 u22 22) u86 86) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1494,Z5707,Z1494,Z1494⟩,⟨(R (R Z2400 u102 102) u106 106),Z6754,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z7356,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7665,(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4855,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1826 44),Z6086,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2673 u20 20),Z6923,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z262,Z3684,(R Z7816 u122 122),Z262⟩,⟨(R Z1070 u86 86),(R (R Z5084 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6338,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5372 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u44 Z2261 44),Z6622,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7225,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4364,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),Z5775,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),Z6808,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z7423,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7696 u122 122),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4940 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),Z6122,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2707 49),Z6984,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5148 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6447 u122 122),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u88 Z2900 88),Z7112,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4086 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5393 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2342,(R Z6707 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z7245,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4592 u102 102),Z696,Z696⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6830,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z7483,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7611 u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨(R u113 Z2577 113),Z6871,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z176,Z3616,Z7745,Z176⟩,⟨(R u84 Z949 84),Z5008,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1932,Z6186,Z1932,Z1932⟩,⟨(R Z2775 u22 22),Z7013,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,(R (R Z5323 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u44 Z2197 44),Z6538,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3018,Z7142,Z3018,Z3018⟩⟩,⟨⟨Z582,Z4172,Z582,Z582⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R u42 Z2366 42),Z6736,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3224 u122 122),Z7322,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7643,Z35⟩,⟨(R u79 Z752 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,Z6031,Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R Z6900 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7784,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5052,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2009 104),Z6255,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),Z7051,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R (R Z5359 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u44 Z2249 44),Z6579,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨Z618,(R (R Z4290 u22 22) u86 86),Z618,Z618⟩,⟨Z1499,Z5715,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6763 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7361 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7682,(R u65 Z68 65)⟩,⟨(R u79 Z787 79),(R Z4875 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z1833 44),Z6095,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2683 84),Z6968,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R Z271 u22 22),Z3729,(R Z7841 u122 122),(R Z271 u22 22)⟩,⟨Z1075,Z5098,Z1075,Z1075⟩,⟨(R u104 Z2081 104),(R Z6347 u122 122),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2880 u40 40),Z7095,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,⟨Z1387,(R (R Z5377 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2303,Z6663,Z2303,Z2303⟩,⟨Z3124,Z7229,Z3124,Z3124⟩⟩,⟨⟨Z679,(R Z4480 u102 102),Z679,Z679⟩,⟨Z1542,Z5784,Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7431,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,Z7706,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4944 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1874,Z6132,Z1874,Z1874⟩,⟨(R u49 Z2719 49),Z6990,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5161 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u42 Z2143 42),Z6456,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7117 u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z539 79),Z4100,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1423 90),(R (R Z5404 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2347,Z6714,Z2347,Z2347⟩,⟨Z3188,Z7249,Z3188,Z3188⟩⟩,⟨⟨Z704,(R Z4614 u102 102),Z704,Z704⟩,⟨(R Z1630 u24 24),Z5865,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z6838 u122 122),Z2541,Z2541⟩,⟨Z3316,Z7568,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7627,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z4738,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1761 u102 102),Z5995,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2596 49),(R Z6880 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3620,Z7756,(R u84 Z184 84)⟩,⟨Z969,Z5015,Z969,Z969⟩,⟨Z1942,Z6198,Z1942,Z1942⟩,⟨(R Z2779 u22 22),Z7025,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u88 Z391 88),Z3847,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1320 90),(R (R Z5341 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨(R u63 Z3031 63),Z7149,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z593,(R (R Z4254 u22 22) u86 86),Z593,Z593⟩,⟨Z1467,(R Z5608 u102 102),Z1467,Z1467⟩,⟨Z2378,Z6740,Z2378,Z2378⟩,⟨(R Z3228 u122 122),Z7339,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7649,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R Z4795 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,Z6054,Z1813,Z1813⟩,⟨Z2647,Z6907,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3666,(R Z7795 u122 122),(R u65 Z237 65)⟩,⟨Z1038,(R (R Z5075 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u104 Z2061 104),Z6298,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2837 127),Z7058,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5363 u22 22) u86 86),Z1351,Z1351⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6591,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3086,Z7194,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4300 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5741,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6776,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7387 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z7686 u122 122),Z87⟩,⟨(R u79 Z791 79),Z4910,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1845 104),Z6103,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2689 84),Z6973,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z284,Z3738,(R Z7851 u122 122),Z284⟩,⟨(R Z1153 u24 24),Z5125,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2086 42),Z6412,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7101,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z497 90),Z4052,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1392,(R (R Z5381 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2318,(R Z6672 u122 122),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z7235,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4548,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6819,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7450,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3578,(R Z7722 u122 122),Z139⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4949 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1896,Z6139,Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6995,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6486,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u49 Z2927 49),Z7122,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4115,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),(R (R Z5408 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2353 42),Z6721,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3198,(R Z7256 u122 122),Z3198,Z3198⟩⟩,⟨⟨Z710,Z4640,Z710,Z710⟩,⟨(R u88 Z1647 88),Z5875,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2545 49),Z6844,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7588,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z7632 u122 122),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R (R Z4752 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z6014,Z1786,Z1786⟩,⟨(R u49 Z2609 49),Z6884,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z194,Z3637,Z7764,Z194⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5021 u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1946 u40 40),Z6211,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7034,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3866,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1328 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2240 u108 108),Z6562,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),Z7160,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z603,(R (R Z4272 u22 22) u86 86),Z603,Z603⟩,⟨Z1481,Z5661,Z1481,Z1481⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6747 u122 122),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7350,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7658,(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨(R Z2669 u20 20),Z6915,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z247,Z3677,(R Z7807 u122 122),Z247⟩,⟨Z1063,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1063,Z1063⟩,⟨(R u104 Z2065 104),Z6311,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z7065,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5368 u22 22) u86 86),Z1361,Z1361⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6599 u122 122),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3106,Z7219,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4310 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5752,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u104 Z2495 104),Z6783,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),(R Z7397 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7691,(R u1 Z91 1)⟩,⟨Z810,Z4919,Z810,Z810⟩,⟨Z1854,Z6117,Z1854,Z1854⟩,⟨(R u84 Z2693 84),Z6980,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3758,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R Z5139 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z6438,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7107,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,⟨Z1401,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1401,Z1401⟩,⟨Z2328,(R Z6699 u122 122),Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z7239,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,Z4572,Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5814 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7462,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z159,Z3591,Z7730,Z159⟩,⟨(R u90 (R u84 Z905 84) 90),Z4965,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1913,Z6158,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z7000 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3811,Z349,Z349⟩,⟨(R Z1257 u26 26),Z5192,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6495,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u113 Z2953 113),(R Z7127 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4127 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),(R (R Z5413 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2358,Z6727,Z2358,Z2358⟩,⟨Z3203,(R Z7271 u122 122),Z3203,Z3203⟩⟩,⟨⟨Z716,Z4680,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6852,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35031 ok35031)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s16712 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1116994970222919738) (lf 90119) (lf 90119)) (node (lf 12953526455) (lf 6979813396) (lf 12953526455) (lf 12953526455)) (lf 7718199347) (lf 864770297587630096)) (node (node (lf 1515671) (lf 122609103093780) (lf 1515671) (lf 1515671)) (node (lf 1687751) (lf 115455700910116) (lf 1687751) (lf 1687751)) (lf 2105591) (lf 864776895194464284)) (node (node (lf 319523) (lf 111055640756232) (lf 319523) (lf 319523)) (node (lf 12617996332616565440534) (lf 990907373990936658) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3326245) (lf 138546787188776)) (node (node (lf 16107700398) (lf 891803990382395404) (lf 16107700398) (lf 16107700398)) (lf 1827031) (lf 3391835) (lf 1135024762163740716))) (node (node (node (lf 1188989886728839174) (lf 1117005965339246664) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 9224227823600260169882) (lf 120954064437268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2039929) (lf 9150395787665754980368)) (node (node (lf 51131384569877) (lf 860288695038050342) (lf 51131384569877) (lf 51131384569877)) (node (lf 6241738765) (lf 990883184466690086) (lf 6241738765) (lf 6241738765)) (lf 8658034753) (lf 9298140883638609985564)) (node (node (lf 12215238823) (lf 101162317971464) (lf 12215238823) (lf 12215238823)) (lf 104575551798932480008470554) (lf 3424565) (lf 1135043453861691432)) (node (node (lf 1482805) (lf 6979813388) (lf 1482805) (lf 1482805)) (lf 7047274567) (lf 3211625) (lf 8264961099116549947444))) (node (node (node (lf 3154255887) (lf 1135043453861691464) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 945849385739436068) (lf 68723839311901) (lf 68723839311901)) (lf 8389615707) (lf 85767544438812)) (node (node (lf 221207) (lf 122610311299164) (lf 221207) (lf 221207)) (node (lf 15101190289) (lf 101162854875192) (lf 15101190289) (lf 15101190289)) (lf 3219847) (lf 138546786959400)) (node (node (lf 12483674283) (lf 115456506216456) (lf 12483674283) (lf 12483674283)) (lf 68725987057755) (lf 3522881) (lf 100060390408236)) (node (node (lf 64324987297813) (lf 7248609292) (lf 64324987297813) (lf 64324987297813)) (lf 8255283307) (lf 3252619) (lf 981883680853655604))) (node (node (node (lf 3422724115) (lf 12818743304) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238779568160) (lf 108856349261860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 114852675792889672121417788) (lf 1008892084880769052)) (node (node (lf 4362346525) (lf 91262015406088) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020455122562727954) (lf 7785513020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3178773) (lf 1080963973643681832)) (node (node (lf 11068532865973856010252) (lf 120952453234700) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 68725718556701) (lf 3359055) (lf 1008911876090232876)) (node (node (lf 9076653869361651826838) (lf 93465736462356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449731119) (lf 3539327) (lf 9150666023434607001652)))) (node (node (node (node (lf 1006706695) (lf 105558754000960) (lf 1006706695) (lf 1006706695)) (node (lf 16711688377) (lf 990900775847247892) (lf 16711688377) (lf 16711688377)) (lf 68727329169461) (lf 1116971880478474256)) (node (node (lf 3959660571) (lf 6980100116) (lf 3959660571) (lf 3959660571)) (node (lf 180326886875144) (lf 120954064437284) (lf 180326886875144) (lf 180326886875144)) (lf 2056439) (lf 927827290380369948)) (node (node (lf 10773132750418941878306) (lf 7784923144) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 16577650899) (lf 120954064535644) (lf 16577650899) (lf 16577650899)) (lf 3424553) (lf 131948912214056)) (node (node (lf 32439284441139) (lf 891806189405683724) (lf 32439284441139) (lf 32439284441139)) (lf 1585320401457348640) (lf 3408225) (lf 1080987063388209196))) (node (node (node (lf 2885787659) (lf 131948912214088) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 765703198936973348) (lf 68723839311931) (lf 68723839311931)) (lf 13872528070710259515496) (lf 9298023783451228373008)) (node (node (lf 85837127663781805736280076) (lf 105014501376038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1495254456089526284) (lf 891806191956049962) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 17249050873) (lf 98959536521256)) (node (node (lf 31338833174537) (lf 120952453562376) (lf 31338833174537) (lf 31338833174537)) (lf 138003542139091) (lf 3522871) (lf 1008901980485435436)) (node (node (lf 29140480991253) (lf 108858631045132) (lf 29140480991253) (lf 29140480991253)) (lf 62129454243913) (lf 3285391) (lf 837768491569725492))) (node (node (node (lf 13892722831) (lf 1080987063388209236) (lf 13892722831) (lf 13892722831)) (node (lf 68723570745373) (lf 891810587452260388) (lf 68723570745373) (lf 68723570745373)) (lf 16980598971) (lf 1116978477548240924)) (node (node (lf 1319067) (lf 2416017416) (lf 1319067) (lf 1319067)) (node (lf 15034073232) (lf 909828287583830072) (lf 15034073232) (lf 15034073232)) (lf 3350935) (lf 864790088797028392)) (node (node (lf 12483674283) (lf 7248609288) (lf 12483674283) (lf 12483674283)) (lf 51133398294557) (lf 3260743) (lf 1135007169977434156)) (node (node (lf 1507509) (lf 97859890610196) (lf 1507509) (lf 1507509)) (lf 8255266891) (lf 3473785) (lf 1135006070465953844))) (node (node (node (lf 5570453523) (lf 122609103093772) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 7248248868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 17181942010) (lf 7084360458003596869660)) (node (node (lf 6510092321) (lf 4026695688) (lf 6510092321) (lf 6510092321)) (node (lf 1786067) (lf 990900776921169990) (lf 1786067) (lf 1786067)) (lf 3326229) (lf 1116994970222805032)) (node (node (lf 11745452199) (lf 91262015537164) (lf 11745452199) (lf 11745452199)) (lf 139103053766813) (lf 3490127) (lf 113254932742188)) (node (node (lf 31339772813353) (lf 990889780730806292) (lf 31339772813353) (lf 31339772813353)) (lf 62129856946281) (lf 123151745351715) (lf 9150449851752004452406)))) (node (node (node (node (lf 4764852231) (lf 1080969471201968192) (lf 4764852231) (lf 4764852231)) (node (lf 94905178124558541550600218) (lf 945866977925742612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13724936101522781667380) (lf 1080943082922672144)) (node (node (lf 14698127515) (lf 7248535572) (lf 14698127515) (lf 14698127515)) (node (lf 7181393995) (lf 765703203097755686) (lf 7181393995) (lf 7181393995)) (lf 9445859000902036996286) (lf 1008892084880998428)) (node (node (lf 1368103) (lf 91266444738568) (lf 1368103) (lf 1368103)) (lf 1843415) (lf 3522861) (lf 1008926169741606952)) (node (node (lf 92487031319405306755432466) (lf 101159096745996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1843421) (lf 3514795) (lf 1135039055815114796))) (node (node (node (lf 1946263563) (lf 1008926169741606984) (lf 1946263563) (lf 1946263563)) (node (lf 33539064438813) (lf 909818389160312868) (lf 33539064438813) (lf 33539064438813)) (lf 13872528070710259417144) (lf 1080943082922901520)) (node (node (lf 120957017759898) (lf 1004423676470984774) (lf 120957017759898) (lf 120957017759898)) (node (lf 12322920488879339913230) (lf 97864319991858) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17249018097) (lf 4832198696)) (node (node (lf 57728185999397) (lf 909835981346619400) (lf 57728185999397) (lf 57728185999397)) (lf 138003407790235) (lf 3244349) (lf 927840484519739436)) (node (node (lf 33538930286613) (lf 111057654333452) (lf 33538930286613) (lf 33538930286613)) (lf 66528037642281) (lf 3457393) (lf 864790089333997620))) (node (node (node (lf 18143082815497) (lf 9150666042126304673878) (lf 18143082815497) (lf 18143082815497)) (node (lf 516155) (lf 97864319909924) (lf 516155) (lf 516155)) (lf 70926889558077) (lf 819740897712635932)) (node (node (lf 1269911) (lf 4026630152) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 945866977925742652) (lf 50033618231379) (lf 50033618231379)) (lf 3326217) (lf 963869282075574312)) (node (node (lf 33538124898317) (lf 91262015406092) (lf 33538124898317) (lf 33538124898317)) (lf 6510321749) (lf 3424585) (lf 1008908577555300396)) (node (node (lf 93696104730989123407757334) (lf 111055640756244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68726792478765) (lf 3219847) (lf 1080962874132299828))) (node (node (node (lf 1243039678521843730) (lf 14965571604) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 680003) (lf 108858631045156) (lf 680003) (lf 680003)) (lf 1056891) (lf 8264952078723155656732)) (node (node (lf 15100813469) (lf 6979485704) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158293) (lf 108859436662854) (lf 64327135158293) (lf 64327135158293)) (lf 3522845) (lf 1116998268757737512)) (node (node (lf 16040452263) (lf 108856349065228) (lf 16040452263) (lf 16040452263)) (lf 138553297944732) (lf 3277139) (lf 138546787188780)) (node (node (lf 66524279136297) (lf 101159096746004) (lf 66524279136297) (lf 66524279136297)) (lf 1657395039200723048) (lf 6641530507245635469328) (lf 1080963973643927606)))) (node (node (node (node (lf 40133315338247) (lf 9298167925027583557696) (lf 40133315338247) (lf 40133315338247)) (node (lf 138001260044443) (lf 111058459639828) (lf 138001260044443) (lf 138001260044443)) (lf 7986667575) (lf 810727102596153360)) (node (node (lf 15944730714125) (lf 12818743332) (lf 15944730714125) (lf 15944730714125)) (node (lf 14631420107) (lf 891803992932794406) (lf 14631420107) (lf 14631420107)) (lf 8658067553) (lf 981870486714220572)) (node (node (lf 12215238823) (lf 909828284765110280) (lf 12215238823) (lf 12215238823)) (lf 1794139) (lf 3522863) (lf 1117015860944044072)) (node (node (lf 102266796671155) (lf 101162049536012) (lf 102266796671155) (lf 102266796671155)) (lf 942187) (lf 3260771) (lf 8264952088618760306734))) (node (node (node (lf 3020136461) (lf 1117015860944044104) (lf 3020136461) (lf 3020136461)) (node (lf 35738221977629) (lf 91267250044964) (lf 35738221977629) (lf 35738221977629)) (lf 140754200477880) (lf 85764860084252)) (node (node (lf 14765260957) (lf 122609103339594) (lf 14765260957) (lf 14765260957)) (node (lf 16040714439) (lf 945853785531105330) (lf 16040714439) (lf 16040714439)) (lf 17248821441) (lf 119852807585832)) (node (node (lf 10920940896786378424328) (lf 111057922768904) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 9224371956382669815962) (lf 3408193) (lf 1080962874132037676)) (node (node (lf 64325255864341) (lf 115455969345548) (lf 64325255864341) (lf 64325255864341)) (lf 13282160193960348811304) (lf 3178869) (lf 8855301945472603127860))) (node (node (node (lf 1224996691971784712) (lf 14965440520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564859) (lf 990893079265738788) (lf 1564859) (lf 1564859)) (lf 68726792364093) (lf 927827290380140572)) (node (node (lf 1237135) (lf 6979420168) (lf 1237135) (lf 1237135)) (node (lf 50033483997203) (lf 115455969345596) (lf 50033483997203) (lf 50033483997203)) (lf 3440913) (lf 1116991671687872552)) (node (node (lf 59927477723173) (lf 4026695692) (lf 59927477723173) (lf 59927477723173)) (lf 6510321693) (lf 3375437) (lf 927847081589604396)) (node (node (lf 101717107859607) (lf 7784923156) (lf 101717107859607) (lf 101717107859607)) (lf 8389500973) (lf 3506557) (lf 9150566944242804670516))) (node (node (node (lf 5838921751) (lf 108858027065364) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 990902974870536228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007727) (lf 819740898920677404)) (node (node (lf 12953329809) (lf 93461307228168) (lf 12953329809) (lf 12953329809)) (node (lf 1761367) (lf 945866980207509578) (lf 1761367) (lf 1761367)) (lf 3195173) (lf 119852807815208)) (node (node (lf 16174817455) (lf 7248052236) (lf 16174817455) (lf 16174817455)) (lf 778327) (lf 3539285) (lf 131948912214060)) (node (node (lf 66524816023593) (lf 101162317971476) (lf 66524816023593) (lf 66524816023593)) (lf 7852679251) (lf 9150287701274697891856) (lf 8855301948771138011194))))) (node (node (node (node (node (lf 155655) (lf 1135009369000837178) (lf 155655) (lf 155655)) (node (lf 16711622839) (lf 7248248852) (lf 16711622839) (lf 16711622839)) (lf 68727597867093) (lf 79169669365776)) (node (node (lf 1515681) (lf 122610311200788) (lf 1515681) (lf 1515681)) (node (lf 1753287) (lf 115455969345572) (lf 1753287) (lf 1753287)) (lf 2105583) (lf 8265006121918684200988)) (node (node (lf 352291) (lf 120952453365768) (lf 352291) (lf 352291)) (node (lf 12618104422856248672278) (lf 115455969525842) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162407) (lf 1117005965339246632)) (node (node (lf 16107552912) (lf 990883183660941324) (lf 16107552912) (lf 16107552912)) (lf 1827023) (lf 3490139) (lf 1008926169741606956))) (node (node (node (lf 1188989886728896521) (lf 1135020364117164104) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 35738222026805) (lf 7248609300) (lf 35738222026805) (lf 35738222026805)) (lf 66528440393833) (lf 9297969740255699828752)) (node (node (lf 51131384569869) (lf 105014501015590) (lf 51131384569869) (lf 51131384569869)) (node (lf 7315480589) (lf 91266713714726) (lf 7315480589) (lf 7315480589)) (lf 8657969249) (lf 9298167905236374257692)) (node (node (lf 31338833174565) (lf 101162854842376) (lf 31338833174565) (lf 31338833174565)) (lf 104576584825608357357961242) (lf 3359031) (lf 810743593928343596)) (node (node (lf 33538661834789) (lf 7248248844) (lf 33538661834789) (lf 33538661834789)) (lf 7047274535) (lf 3309929) (lf 8855256909476329340980))) (node (node (node (lf 5301739535) (lf 1080981565829988436) (lf 5301739535) (lf 5301739535)) (node (lf 33538661785629) (lf 93465468026916) (lf 33538661785629) (lf 33538661785629)) (lf 8389615675) (lf 981870486713860124)) (node (node (lf 221199) (lf 14966161512) (lf 221199) (lf 221199)) (node (lf 16174932113) (lf 891813889074315320) (lf 16174932113) (lf 16174932113)) (lf 3285391) (lf 95662343831592)) (node (node (lf 12483674283) (lf 120953259130888) (lf 12483674283) (lf 12483674283)) (lf 53332555816989) (lf 3547567) (lf 1008906378532012076)) (node (node (lf 93091568025198314593337380) (lf 7785480204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7315742795) (lf 3375481) (lf 1008905279020531764))) (node (node (node (lf 5570207763) (lf 7785406472) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601592) (lf 115454224334884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 114852565098911132447113276) (lf 1080949679992438812)) (node (node (lf 6509830173) (lf 93461307097096) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222074355730) (lf 7748542346939895201862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3195157) (lf 1116992771199516712)) (node (node (lf 1433647) (lf 6979485708) (lf 1433647) (lf 1433647)) (lf 8389369885) (lf 3408207) (lf 1080969471201902636)) (node (node (lf 9076653868811560468630) (lf 97860561813524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194319) (lf 105557948629027) (lf 9298239976024551850036)))) (node (node (node (node (lf 1543577607) (lf 963875879145504832) (lf 1543577607) (lf 1543577607)) (node (lf 1116998273120780468) (lf 108858631045140) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 13724936103172250681428) (lf 810727101253910544)) (node (node (lf 6107144219) (lf 14966128660) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 7248609316) (lf 1663051) (lf 1663051)) (lf 2056415) (lf 85767544700956)) (node (node (lf 1315075283132653602) (lf 828753594659684360) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 16577650887) (lf 120954064568412) (lf 16577650887) (lf 16577650887)) (lf 3162411) (lf 136347495596072)) (node (node (lf 32439150206995) (lf 93465736462348) (lf 32439150206995) (lf 32439150206995)) (lf 12987084341976450695200) (lf 3440993) (lf 1117015860944044076))) (node (node (node (lf 5033271307) (lf 136347495596104) (lf 5033271307) (lf 5033271307)) (node (lf 33539064504365) (lf 801731996492808228) (lf 33539064504365) (lf 33539064504365)) (lf 113643749955258445950943288) (lf 79170474934288)) (node (node (lf 85837127663780156267462668) (lf 105014501408806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 182526178721804) (lf 945849387216158762) (lf 182526178721804) (lf 182526178721804)) (lf 17249050865) (lf 100059182366760)) (node (node (lf 57728185999399) (lf 6979813384) (lf 57728185999399) (lf 57728185999399)) (lf 138003542139083) (lf 3359035) (lf 819754091852234796)) (node (node (lf 64324987412517) (lf 108858899480588) (lf 64324987412517) (lf 64324987412517)) (lf 66527500755017) (lf 3375473) (lf 8264979113515059462196))) (node (node (node (lf 13892968591) (lf 1135030259721961556) (lf 13892968591) (lf 13892968591)) (node (lf 95509714816837451367415836) (lf 909824986230177828) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16846119099) (lf 1134992876326158364)) (node (node (lf 1319063) (lf 91262015340552) (lf 1319063) (lf 1319063)) (node (lf 16107815056) (lf 990893080071340088) (lf 16107815056) (lf 16107815056)) (lf 3178761) (lf 98960878764072)) (node (node (lf 33538124898341) (lf 7785480200) (lf 33538124898341) (lf 33538124898341)) (lf 8389369947) (lf 3293511) (lf 864793387331960876)) (node (node (lf 1499191) (lf 101158828146708) (lf 1499191) (lf 1499191)) (lf 7181262891) (lf 3506553) (lf 9150512901047276126260))) (node (node (node (lf 46732801122323) (lf 122610311200780) (lf 46732801122323) (lf 46732801122323)) (node (lf 1153027620231119008) (lf 7785119780) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140754468946140) (lf 810733699665920028)) (node (node (lf 1319069) (lf 108856348934152) (lf 1319069) (lf 1319069)) (node (lf 14631485651) (lf 990900777458040902) (lf 14631485651) (lf 14631485651)) (lf 3391773) (lf 105557948629032)) (node (node (lf 11745452175) (lf 93461307228172) (lf 11745452175) (lf 11745452175)) (lf 139103322218653) (lf 3539279) (lf 123151745351724)) (node (node (lf 66524279136309) (lf 97863514603540) (lf 66524279136309) (lf 66524279136309)) (lf 70926084186217) (lf 123151745351747) (lf 1080963973643829302)))) (node (node (node (node (lf 4764917767) (lf 1116998268757803072) (lf 4764917767) (lf 4764917767)) (node (lf 102816351084699) (lf 990902974870536212) (lf 102816351084699) (lf 102816351084699)) (lf 2023543) (lf 1116971880478507024)) (node (node (lf 14698373275) (lf 14966161428) (lf 14698373275) (lf 14698373275)) (node (lf 6107521035) (lf 828753597881057318) (lf 6107521035) (lf 6107521035)) (lf 2105473) (lf 1080949679992668188)) (node (node (lf 30239724216359) (lf 91266713174024) (lf 30239724216359) (lf 30239724216359)) (lf 2040023) (lf 3359023) (lf 1080983764853276712)) (node (node (lf 92487031319406406267060242) (lf 909828284765110284) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 2105569) (lf 3539297) (lf 1135043453861691436))) (node (node (node (lf 24740957921293) (lf 1080983764853276744) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723570860077) (lf 990883183660941348) (lf 68723570860077) (lf 68723570860077)) (lf 13872528070710125199416) (lf 1116971880478736400)) (node (node (lf 120957017759898) (lf 108864469893190) (lf 120957017759898) (lf 120957017759898)) (node (lf 13893198023) (lf 891810590539431986) (lf 13893198023) (lf 13893198023)) (lf 17249018049) (lf 113254932512808)) (node (node (lf 57727112224777) (lf 108858899480584) (lf 57727112224777) (lf 57727112224777)) (lf 8191345281055680184474) (lf 3277117) (lf 98961684070444)) (node (node (lf 64325524332597) (lf 111058459639820) (lf 64325524332597) (lf 64325524332597)) (lf 62129453998121) (lf 3482023) (lf 7600923348458071916596))) (node (node (node (lf 10035172900632860393480) (lf 9150666047623862812768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 101159096746020) (lf 516151) (lf 516151)) (lf 68727329366109) (lf 837755296490553372)) (node (node (lf 1269903) (lf 108856348868616) (lf 1269903) (lf 1269903)) (node (lf 63227757764691) (lf 111057654333500) (lf 63227757764691) (lf 63227757764691)) (lf 3293453) (lf 981883680853491752)) (node (node (lf 59927477723179) (lf 93461307097100) (lf 59927477723179) (lf 59927477723179)) (lf 68725987057749) (lf 3457353) (lf 1080966172666970156)) (node (node (lf 93696104730988573316399126) (lf 120952453365780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8389533805) (lf 3375485) (lf 1135006070466052148))) (node (node (node (lf 1243039680132456466) (lf 105014500835348) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1630279) (lf 108858899480612) (lf 1630279) (lf 1630279)) (lf 1056887) (lf 8855247889082935050268)) (node (node (lf 1319057) (lf 7247921160) (lf 1319057) (lf 1319057)) (node (lf 64327672045589) (lf 8117513259410799607882) (lf 64327672045589) (lf 64327672045589)) (lf 3490079) (lf 1135012667535654952)) (node (node (lf 96218744414351) (lf 115454224138252) (lf 96218744414351) (lf 96218744414351)) (lf 138553499295900) (lf 3293523) (lf 1008919572671741996)) (node (node (lf 35737953542185) (lf 891813885987192852) (lf 35737953542185) (lf 35737953542185)) (lf 1657395039200706664) (lf 7084252365015470014480) (lf 8855401025763917086774)))) (node (node (node (node (lf 40134926016521) (lf 9150666030031676768320) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126004372998078634) (lf 115455969345556) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16712130775) (lf 810727103401459728)) (node (node (lf 18143888187405) (lf 14966226980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1687755) (lf 891803993469665318) (lf 1687755) (lf 1687755)) (lf 8658067521) (lf 1008892084881096732)) (node (node (lf 12215238823) (lf 945857082320945160) (lf 12215238823) (lf 12215238823)) (lf 51133398278219) (lf 3162419) (lf 1135030259721961512)) (node (node (lf 12215287987) (lf 101162317971468) (lf 12215287987) (lf 12215287987)) (lf 13060808272824844697634) (lf 3309923) (lf 9150395804158429397038))) (node (node (node (lf 9887652997286160605194) (lf 1135030259721961544) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723839311925) (lf 828755793682972708) (lf 68723839311925) (lf 68723839311925)) (lf 2056315) (lf 810733698323644444)) (node (node (lf 270363) (lf 122609103372362) (lf 270363) (lf 270363)) (node (lf 13893165199) (lf 97864320352306) (lf 13893165199) (lf 13893165199)) (lf 9482761497348356702400) (lf 123151745122344)) (node (node (lf 1400875) (lf 111058459639816) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 3440961) (lf 1116991671687872556)) (node (node (lf 33538661720085) (lf 115456506216460) (lf 33538661720085) (lf 33538661720085)) (lf 13282196222757367775272) (lf 3277173) (lf 9150449850652492824628))) (node (node (node (lf 1224996691971768328) (lf 105014500835336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564855) (lf 101162049536036) (lf 1564855) (lf 1564855)) (lf 114852675792889672658419804) (lf 85767544471580)) (node (node (lf 8191210140627507527822) (lf 7247855624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020456222141603906) (lf 120953259130940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3457297) (lf 1135006070465789992)) (node (node (lf 59926403915789) (lf 108856348934156) (lf 59926403915789) (lf 59926403915789)) (lf 68725987057693) (lf 3391821) (lf 105558753935404)) (node (node (lf 135801968418983) (lf 91266444738580) (lf 135801968418983) (lf 135801968418983)) (lf 13429788193594314407980) (lf 3539325) (lf 8855446060660679245876))) (node (node (node (lf 1499287) (lf 111055640977428) (lf 1499287) (lf 1499287)) (node (lf 98531217821732469624815622) (lf 111057654333476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 974959) (lf 8264961085922410414108)) (node (node (lf 15100813457) (lf 97859890610184) (lf 15100813457) (lf 15100813457)) (node (lf 65426781003847) (lf 990902975675990090) (lf 65426781003847) (lf 65426781003847)) (lf 3227941) (lf 123151745351720)) (node (node (lf 16174669969) (lf 7784923148) (lf 16174669969) (lf 16174669969)) (lf 778319) (lf 3424599) (lf 136347495596076)) (node (node (lf 106115288719541) (lf 101162854842388) (lf 106115288719541) (lf 106115288719541)) (lf 7852679219) (lf 9297861653864642740240) (lf 927843783054786618))))) (node (node (node (node (node (lf 155659) (lf 1080966172667183162) (lf 155659) (lf 155659)) (node (lf 12953526453) (lf 7785119764) (lf 12953526453) (lf 12953526453)) (lf 68727597867061) (lf 1008885487810969616)) (node (node (lf 12349341846) (lf 6979837972) (lf 12349341846) (lf 12349341846)) (node (lf 14362984647) (lf 120953259130916) (lf 14362984647) (lf 14362984647)) (lf 2105567) (lf 8855301932278463594524)) (node (node (lf 417827) (lf 6979616776) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 115456506429522) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3309863) (lf 119852807913512)) (node (node (lf 16107700368) (lf 91266444738572) (lf 16107700368) (lf 16107700368)) (lf 1843297) (lf 3318163) (lf 1080983764853276716))) (node (node (node (lf 1006739467) (lf 119852807913544) (lf 1006739467) (lf 1006739467)) (node (lf 35738222026797) (lf 7785480212) (lf 35738222026797) (lf 35738222026797)) (lf 70926621122665) (lf 864770298124697616)) (node (node (lf 85837127537679366701088780) (lf 891817740720455718) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7315628045) (lf 93465468174378) (lf 7315628045) (lf 7315628045)) (lf 8657969217) (lf 9150666010240467468316)) (node (node (lf 22542605918217) (lf 111055640952840) (lf 22542605918217) (lf 22542605918217)) (lf 104576584825608357357895706) (lf 3424567) (lf 864786790262095916)) (node (node (lf 33538661834773) (lf 7785119756) (lf 33538661834773) (lf 33538661834773)) (lf 6912794663) (lf 3342697) (lf 9150404814656219037748))) (node (node (node (lf 5301985295) (lf 1080983764853276756) (lf 5301985295) (lf 5301985295)) (node (lf 68723570810925) (lf 93465736462372) (lf 68723570810925) (lf 68723570810925)) (lf 8255135803) (lf 1008892084880736284)) (node (node (lf 188431) (lf 14966227048) (lf 188431) (lf 188431)) (node (lf 16175079569) (lf 8117477220718175928376) (lf 16175079569) (lf 16175079569)) (lf 3293443) (lf 1116988373152940072)) (node (node (lf 1425579) (lf 120953527566344) (lf 1425579) (lf 1425579)) (lf 6241869909) (lf 3162439) (lf 1080963973643681836)) (node (node (lf 93091568025198314593222676) (lf 7785512972) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315742763) (lf 3424633) (lf 1080962874132201524))) (node (node (node (lf 5570224147) (lf 14966226952) (lf 5570224147) (lf 5570224147)) (node (lf 96718788228421268288241696) (lf 120952453562404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 114852675792886373586534460) (lf 1116978477548273692)) (node (node (lf 4362346513) (lf 97859890479112) (lf 4362346513) (lf 4362346513)) (node (lf 14631485651) (lf 909835984165224518) (lf 14631485651) (lf 14631485651)) (lf 3277077) (lf 102259413696552)) (node (node (lf 11142328850567594852366) (lf 7247921164) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139103322218715) (lf 3440975) (lf 1116998268757737516)) (node (node (lf 1515577) (lf 891810587452260372) (lf 1515577) (lf 1515577)) (lf 16040714415) (lf 105557948653632) (lf 9298276004821570879540)))) (node (node (node (node (lf 2617319431) (lf 981890277923422272) (lf 2617319431) (lf 2617319431)) (node (lf 1531963) (lf 108858899480596) (lf 1531963) (lf 1531963)) (lf 13724936103172250681396) (lf 864770297587662864)) (node (node (lf 6107389979) (lf 7248273428) (lf 6107389979) (lf 6107389979)) (node (lf 6107553867) (lf 7785480228) (lf 6107553867) (lf 6107553867)) (lf 2023663) (lf 963856087936204828)) (node (node (lf 1315079681179164706) (lf 91263491948552) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14430036119) (lf 7785513064) (lf 14430036119) (lf 14430036119)) (lf 3309867) (lf 138546787287080)) (node (node (lf 63225878454323) (lf 93466273333260) (lf 63225878454323) (lf 63225878454323)) (lf 12987084341976450695200) (lf 3473761) (lf 1135030259721961516))) (node (node (node (lf 5033517067) (lf 138546787287112) (lf 5033517067) (lf 5033517067)) (node (lf 33539064504349) (lf 828753594659684388) (lf 33539064504349) (lf 33539064504349)) (lf 13872528070710259515448) (lf 963849490866438160)) (node (node (lf 85837127663781805736230924) (lf 105014501474342) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 93465736970282) (lf 1695823) (lf 1695823)) (lf 17249050849) (lf 102258474057768)) (node (node (lf 57727112241161) (lf 7248248840) (lf 57727112241161) (lf 57727112241161)) (lf 121510733373595) (lf 3391803) (lf 864790088797028396)) (node (node (lf 64324987412501) (lf 108859436351500) (lf 64324987412501) (lf 64324987412501)) (lf 66527500754985) (lf 3408241) (lf 8855274923874838855732))) (node (node (node (lf 1187857) (lf 1117024657037197396) (lf 1187857) (lf 1187857)) (node (lf 95509714830349899516968988) (lf 97863514603556) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2072701) (lf 783712100156801052)) (node (node (lf 1319055) (lf 93461307031560) (lf 1319055) (lf 1319055)) (node (lf 16107962512) (lf 990893080339775544) (lf 16107962512) (lf 16107962512)) (lf 3211529) (lf 927840484519739432)) (node (node (lf 24741897609229) (lf 7785512968) (lf 24741897609229) (lf 24741897609229)) (lf 6241869853) (lf 3342663) (lf 102259413696556)) (node (node (lf 93696104730989123407855654) (lf 4026826772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7584194667) (lf 3539321) (lf 981883680853753908))) (node (node (node (lf 46732801187861) (lf 14966161420) (lf 46732801187861) (lf 46732801187861)) (node (lf 581699) (lf 909835981346619428) (lf 581699) (lf 581699)) (lf 16980590812) (lf 810733700471226396)) (node (node (lf 10805813393) (lf 111055640625160) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045651) (lf 108858899759174) (lf 64327672045651) (lf 64327672045651)) (lf 3473693) (lf 105558753935400)) (node (node (lf 16040452267) (lf 101158828146700) (lf 16040452267) (lf 16040452267)) (lf 138553499295962) (lf 3162451) (lf 131948912115756)) (node (node (lf 35737953558569) (lf 97863783038996) (lf 35737953558569) (lf 35737953558569)) (lf 1657386792662171752) (lf 702640709391581200) (lf 1116992771199664182)))) (node (node (node (node (lf 4765048839) (lf 1135012667535720512) (lf 4765048839) (lf 4765048839)) (node (lf 138001260109995) (lf 111057654333460) (lf 138001260109995) (lf 138001260109995)) (lf 8121147479) (lf 1134986279256424464)) (node (node (lf 119859250954395) (lf 105014500835364) (lf 119859250954395) (lf 119859250954395)) (node (lf 99740291233317385788735498) (lf 91266444918822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8658067577) (lf 1116978477548503068)) (node (node (lf 88859811084653856798556166) (lf 93465736462344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2040033) (lf 3440943) (lf 1117012562409111592)) (node (node (lf 102816619602099) (lf 945857082320945164) (lf 102816619602099) (lf 102816619602099)) (lf 876647) (lf 3162467) (lf 6715425586424339398702))) (node (node (node (lf 1946296333) (lf 1135026961187029064) (lf 1946296333) (lf 1946296333)) (node (lf 68723570860061) (lf 91266444738596) (lf 68723570860061) (lf 68723570860061)) (lf 16712130745) (lf 1134986279256653840)) (node (node (lf 120957017759898) (lf 1004423676739420234) (lf 120957017759898) (lf 120957017759898)) (node (lf 16040714443) (lf 7748542335944778924082) (lf 16040714443) (lf 16040714443)) (lf 17248952545) (lf 5637505064)) (node (node (lf 57728185999369) (lf 108859436351496) (lf 57728185999369) (lf 57728185999369)) (lf 9224371956933029675162) (lf 3350935) (lf 963869282075574316)) (node (node (lf 31339638464533) (lf 990907372917112844) (lf 31339638464533) (lf 31339638464533)) (lf 66527500509225) (lf 3506545) (lf 8043645206227906461748))) (node (node (node (lf 1224988445433233416) (lf 9298276037806919712880) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516143) (lf 891813885987192868) (lf 516143) (lf 516143)) (lf 68727329366077) (lf 864776894657429532)) (node (node (lf 1564827) (lf 111055640559624) (lf 1564827) (lf 1564827)) (node (lf 47834460741651) (lf 111058459639868) (lf 47834460741651) (lf 47834460741651)) (lf 3375377) (lf 1008905279020367912)) (node (node (lf 59926403964941) (lf 97859890479116) (lf 59926403964941) (lf 59926403964941)) (lf 53332555767837) (lf 3539273) (lf 1135009369000722476)) (node (node (lf 101717107957927) (lf 6979616788) (lf 101717107957927) (lf 101717107957927)) (lf 68727060930605) (lf 3391869) (lf 9150548929844295155764))) (node (node (node (lf 10182981059645553156114) (lf 108856349286420) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 47834058006599) (lf 108859436351524) (lf 47834058006599) (lf 47834058006599)) (lf 1056879) (lf 9150395794262824747036)) (node (node (lf 1581217) (lf 7784792072) (lf 1581217) (lf 1581217)) (node (lf 12544308438262509879316) (lf 945866979402203210) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522847) (lf 113254932742184)) (node (node (lf 8781505959233624260750) (lf 120952453365772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 794719) (lf 3342675) (lf 1080977167783411756)) (node (node (lf 66524816023605) (lf 909828284765110292) (lf 66524816023605) (lf 66524816023605)) (lf 1974511) (lf 702640711539064848) (lf 9150666024534118629430)))) (node (node (node (node (lf 1188972292932182022) (lf 963883575726948424) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1126004372998078618) (lf 120953259130900) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16712130743) (lf 8264952072126085890064)) (node (node (lf 33537050976269) (lf 860280998456541222) (lf 33537050976269) (lf 33537050976269)) (node (lf 1786059) (lf 909818391979180070) (lf 1786059) (lf 1786059)) (lf 8658034801) (lf 1080949679992766492)) (node (node (lf 1425575) (lf 990893079265738760) (lf 1425575) (lf 1425575)) (lf 67626072694859) (lf 3277107) (lf 1117024657037197352)) (node (node (lf 12483723443) (lf 115454224334860) (lf 12483723443) (lf 12483723443)) (lf 7449944167) (lf 3342691) (lf 6863008549512073887796))) (node (node (node (lf 1171471) (lf 1117024657037197384) (lf 1171471) (lf 1171471)) (node (lf 35738221912093) (lf 93462515236900) (lf 35738221912093) (lf 35738221912093)) (lf 8389615731) (lf 864776894657396764)) (node (node (lf 270359) (lf 1004423677276291154) (lf 270359) (lf 270359)) (node (lf 8781650092016033906830) (lf 990893079265771576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3162371) (lf 131948911886376)) (node (node (lf 32438747504683) (lf 990907372917112840) (lf 32438747504683) (lf 32438747504683)) (lf 53332555817045) (lf 3473729) (lf 1135006070465789996)) (node (node (lf 64325524299813) (lf 120953259130892) (lf 64325524299813) (lf 64325524299813)) (lf 13282196226605859799080) (lf 3309941) (lf 9298023803242437673012))) (node (node (node (lf 1187983) (lf 122610311200776) (lf 1187983) (lf 1187983)) (node (lf 1564847) (lf 101162317971492) (lf 1564847) (lf 1564847)) (lf 114852675792889672658419772) (lf 963856087935975452)) (node (node (lf 1318945) (lf 7784726536) (lf 1318945) (lf 1318945)) (node (lf 102157552558725185994768402) (lf 7248609340) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3490065) (lf 864791188308672552)) (node (node (lf 59927477723149) (lf 111055640625164) (lf 59927477723149) (lf 59927477723149)) (lf 8389369941) (lf 3457357) (lf 963875879145439276)) (node (node (lf 7010591510958326464662) (lf 91266713174036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584211023) (lf 3383707) (lf 9150593965840568942644))) (node (node (node (lf 1761431) (lf 111063492804628) (lf 1761431) (lf 1761431)) (node (lf 98531217821735768159698950) (lf 111057922768932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 115457138689183988937637950) (lf 837755297430192156)) (node (node (lf 15101075617) (lf 101158828146696) (lf 15101075617) (lf 15101075617)) (node (lf 47834326425623) (lf 111057923014730) (lf 47834326425623) (lf 47834326425623)) (lf 3260709) (lf 131948912115752)) (node (node (lf 16174817425) (lf 765703198936973324) (lf 16174817425) (lf 16174817425)) (lf 1843423) (lf 3490135) (lf 138546787287084)) (node (node (lf 12416639157) (lf 108856349261844) (lf 12416639157) (lf 12416639157)) (lf 7986896979) (lf 79167790317584) (lf 1008908577555415098))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 927847081589669952) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 16711622837) (lf 909835981346619412) (lf 16711622837) (lf 16711622837)) (lf 66528305913909) (lf 1080943082922639376)) (node (node (lf 1269787) (lf 12818645012) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 120953527566372) (lf 57729259986953) (lf 57729259986953)) (lf 2105535) (lf 9298023790048298139676)) (node (node (lf 29140078370853) (lf 7248052232) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430134471) (lf 120953527664732) (lf 14430134471) (lf 14430134471)) (lf 3326247) (lf 123151745450024)) (node (node (lf 1466419) (lf 93462515236876) (lf 1466419) (lf 1466419)) (lf 1585337444088922204) (lf 3375457) (lf 1135026961187029036))) (node (node (node (lf 1812045835) (lf 123151745450056) (lf 1812045835) (lf 1812045835)) (node (lf 35738222026781) (lf 7785512980) (lf 35738222026781) (lf 35738222026781)) (lf 66528306077753) (lf 8265006115321614434320)) (node (node (lf 85837127663781805736280084) (lf 945860936248999974) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 182525104832524) (lf 93465736609834) (lf 182525104832524) (lf 182525104832524)) (lf 8657838145) (lf 95660598984744)) (node (node (lf 57727112241189) (lf 115454224334856) (lf 57727112241189) (lf 57727112241189)) (lf 121510733439179) (lf 3506487) (lf 95662343831596)) (node (node (lf 64325524299827) (lf 990900775847247884) (lf 64325524299827) (lf 64325524299827)) (lf 66528037642343) (lf 3244397) (lf 7084387492795500675124))) (node (node (node (lf 11745239183) (lf 1135026961187029076) (lf 11745239183) (lf 11745239183)) (node (lf 68723570810909) (lf 97860561813540) (lf 68723570810909) (lf 68723570810909)) (lf 16980599003) (lf 1080949679992406044)) (node (node (lf 86441664369572614215221262) (lf 1342275592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16107962574) (lf 909828287046959160) (lf 16107962574) (lf 16107962574)) (lf 3326211) (lf 819754091852234792)) (node (node (lf 1523883) (lf 120954064437256) (lf 1523883) (lf 1523883)) (lf 68725718605909) (lf 3211591) (lf 1116992771199516716)) (node (node (lf 1482930) (lf 91262015537172) (lf 1482930) (lf 1482930)) (lf 7449960523) (lf 3449251) (lf 1116991671688036404))) (node (node (node (lf 5570256915) (lf 14965440524) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705601568) (lf 6979813412) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 140754468946140) (lf 1134992876326191132)) (node (node (lf 6509830161) (lf 101158828015624) (lf 6509830161) (lf 6509830161)) (node (lf 1753299) (lf 945864780378947654) (lf 1753299) (lf 1753299)) (lf 3293461) (lf 1080966172666970152)) (node (node (lf 11142328850567594819598) (lf 7784792076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 123709890977949) (lf 3457359) (lf 1135012667535654956)) (node (node (lf 35737953558581) (lf 909824986230177812) (lf 35737953558581) (lf 35737953558581)) (lf 1974385) (lf 5637734435) (lf 864791188845625398)))) (node (node (node (node (lf 4764803079) (lf 1008911876090298432) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550665754) (lf 108859436351508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13724918087124272185396) (lf 1008885487811002384)) (node (node (lf 12550643867) (lf 12818677780) (lf 12550643867) (lf 12550643867)) (node (lf 7181295691) (lf 7785512996) (lf 7181295691) (lf 7181295691)) (lf 2023615) (lf 981870486714122268)) (node (node (lf 1315079681447600162) (lf 990883183660941320) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 9076798001593970114710) (lf 3506477) (lf 1080981565829988392)) (node (node (lf 92487031301390908245950482) (lf 97864319909900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1585337444088922144) (lf 3490145) (lf 1117024657037197356))) (node (node (node (lf 1140957195) (lf 1008923970718318664) (lf 1140957195) (lf 1140957195)) (node (lf 68723570860085) (lf 91263491948580) (lf 68723570860085) (lf 68723570860085)) (lf 13872496543863466164280) (lf 1008885487811231760)) (node (node (lf 10738704538) (lf 122610311200828) (lf 10738704538) (lf 10738704538)) (node (lf 12322920488879339945998) (lf 93466273841194) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17249050817) (lf 105557411594280)) (node (node (lf 31338833158153) (lf 7785119752) (lf 31338833158153) (lf 31338833158153)) (lf 138003407855771) (lf 3506491) (lf 98960878764076)) (node (node (lf 33538930286629) (lf 945866977925742604) (lf 33538930286629) (lf 33538930286629)) (lf 66528037642313) (lf 3441009) (lf 9150422829054728552500))) (node (node (node (lf 9346855575561) (lf 1135039055815114836) (lf 9346855575561) (lf 9346855575561)) (node (lf 532543) (lf 97863783039012) (lf 532543) (lf 532543)) (lf 68727732084797) (lf 810733698323677212)) (node (node (lf 1826977) (lf 101158827950088) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 108859436351548) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 98961684070440)) (node (node (lf 59926403964965) (lf 2416082956) (lf 59926403964965) (lf 59926403964965)) (lf 68725718605853) (lf 3375433) (lf 102260219002924)) (node (node (lf 93696104730989123407855638) (lf 108856349065236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389501035) (lf 3187075) (lf 1008905279020630068))) (node (node (node (lf 1243022086335799314) (lf 12818087956) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 614467) (lf 990900775847247908) (lf 614467) (lf 614467)) (lf 17181941980) (lf 8043591149838238384156)) (node (node (lf 12953329821) (lf 120952453234696) (lf 12953329821) (lf 12953329821)) (node (lf 51132995624981) (lf 108859436630086) (lf 51132995624981) (lf 51132995624981)) (lf 3490077) (lf 1080969471201902632)) (node (node (lf 11745419407) (lf 4026826764) (lf 11745419407) (lf 11745419407)) (lf 123160135155868) (lf 3195219) (lf 136347495497772)) (node (node (lf 66524816023607) (lf 97864319909908) (lf 66524816023607) (lf 66524816023607)) (lf 1657395039200723052) (lf 702640709660016656) (lf 1135007169977581622)))) (node (node (node (node (lf 22541129293831) (lf 1080969471202066496) (lf 22541129293831) (lf 22541129293831)) (node (lf 138001260109979) (lf 111057922768916) (lf 138001260109979) (lf 138001260109979)) (lf 8121147447) (lf 7084360451406527102992)) (node (node (lf 1286173) (lf 122610311200804) (lf 1286173) (lf 1286173)) (node (lf 14631420107) (lf 91267250225190) (lf 14631420107) (lf 14631420107)) (lf 8658067569) (lf 1134992876326420508)) (node (node (lf 88859811120682653817520134) (lf 97864319909896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16644833494) (lf 3506479) (lf 1080987063388209192)) (node (node (lf 102266796671155) (lf 990893079265738764) (lf 102266796671155) (lf 102266796671155)) (lf 942183) (lf 3195235) (lf 810743595270570030))) (node (node (node (lf 3020038157) (lf 1080987063388209224) (lf 3020038157) (lf 3020038157)) (node (lf 35738221977645) (lf 91266713174052) (lf 35738221977645) (lf 35738221977645)) (lf 17249018041) (lf 1080943082922999824)) (node (node (lf 14765236378) (lf 111063493050442) (lf 14765236378) (lf 14765236378)) (node (lf 13893197967) (lf 909824989048946738) (lf 13893197967) (lf 13893197967)) (lf 17248952513) (lf 117653515894824)) (node (node (lf 10920940896786378440740) (lf 111057654333448) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 9224371956933029609626) (lf 3375425) (lf 1008905279020367916)) (node (node (lf 64325255864357) (lf 115455700910092) (lf 64325255864357) (lf 64325255864357)) (lf 13282196226605860044840) (lf 3539313) (lf 8265006135112823734324))) (node (node (node (lf 1224996691971784716) (lf 12817956872) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 909828284765110308) (lf 1581247) (lf 1581247)) (lf 68727329235005) (lf 85766739165212)) (node (node (lf 1826971) (lf 120952453169160) (lf 1826971) (lf 1826971)) (node (lf 63228026200147) (lf 115455700910140) (lf 63228026200147) (lf 63228026200147)) (lf 3408145) (lf 1080962874132037672)) (node (node (lf 33538124849165) (lf 101158828015628) (lf 33538124849165) (lf 33538124849165)) (lf 8389402717) (lf 3162443) (lf 105557948629036)) (node (node (lf 135802102669491) (lf 7248052244) (lf 135802102669491) (lf 135802102669491)) (lf 7584194605) (lf 3416479) (lf 8265123228703135580212))) (node (node (node (lf 3691175955) (lf 108864469516308) (lf 3691175955) (lf 3691175955)) (node (lf 47833655336967) (lf 945866977925742628) (lf 47833655336967) (lf 47833655336967)) (lf 1007735) (lf 9297969746852769595420)) (node (node (lf 1843361) (lf 91262015537160) (lf 1843361) (lf 1843361)) (node (lf 1531287651155091476) (lf 945866979670638666) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3178789) (lf 5637734440)) (node (node (lf 12953444497) (lf 6979616780) (lf 12953444497) (lf 12953444497)) (lf 778331) (lf 3424597) (lf 123151745450028)) (node (node (lf 66524279119913) (lf 990893079265738772) (lf 66524279119913) (lf 66524279119913)) (lf 2105585) (lf 8855139796094808195088) (lf 864793387868880954)))) (node (node (node (node (lf 9740205152083120300038) (lf 1008919572671742024) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1126004372998013082) (lf 120953527566356) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16577650871) (lf 8855247882485865283600)) (node (node (lf 51129237020685) (lf 860285396503117862) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315628107) (lf 945847188461338662) (lf 7315628107) (lf 7315628107)) (lf 8658034785) (lf 1134992876326518812)) (node (node (lf 1491111) (lf 101162049536008) (lf 1491111) (lf 1491111)) (lf 50033349713947) (lf 3309875) (lf 1135039055815114792)) (node (node (lf 12483739827) (lf 120952453562380) (lf 12483739827) (lf 12483739827)) (lf 7986815079) (lf 3178857) (lf 7084369478396991160372))) (node (node (node (lf 1140973579) (lf 1135039055815114824) (lf 1140973579) (lf 1140973579)) (node (lf 68723839311917) (lf 891806189405683748) (lf 68723839311917) (lf 68723839311917)) (lf 8389615723) (lf 85766739132444)) (node (node (lf 270351) (lf 122609640210514) (lf 270351) (lf 270351)) (node (lf 16175079631) (lf 101162318004280) (lf 16175079631) (lf 16175079631)) (lf 3187075) (lf 136347495268392)) (node (node (lf 90068884478223274941366282) (lf 115455969345544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321755) (lf 3506497) (lf 864791188308672556)) (node (node (lf 64325524299797) (lf 120954064437260) (lf 64325524299797) (lf 64325524299797)) (lf 7449976939) (lf 3342709) (lf 98961684234292))) (node (node (node (lf 1319057) (lf 7785144328) (lf 1319057) (lf 1319057)) (node (lf 1581121) (lf 101162854842404) (lf 1581121) (lf 1581121)) (lf 114852675792889672658288700) (lf 981870486713892892)) (node (node (lf 2214830097) (lf 2416082952) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 7785480252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3522833) (lf 100060390408232)) (node (node (lf 11068532865973856059404) (lf 115454224007180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6241820701) (lf 3539277) (lf 981890277923356716)) (node (node (lf 9076653869361651925142) (lf 93465468026900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7584210991) (lf 3506559) (lf 9298167918430513791028))) (node (node (node (lf 14429905047) (lf 111057050353684) (lf 14429905047) (lf 14429905047)) (node (lf 14362984647) (lf 111058459639844) (lf 14362984647) (lf 14362984647)) (lf 2105595) (lf 8855274910680699322396)) (node (node (lf 303139) (lf 4026826760) (lf 303139) (lf 303139)) (node (lf 12618104422856248672326) (lf 111058459918410) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309861) (lf 136347495497768)) (node (node (lf 12886327440) (lf 828753594659684364) (lf 12886327440) (lf 12886327440)) (lf 1827035) (lf 3359067) (lf 1080981565829988396)) (node (node (lf 136901614297269) (lf 111055640952852) (lf 136901614297269) (lf 136901614297269)) (lf 8255332435) (lf 810727101253877776) (lf 1080966172667084858))))))
set_option maxRecDepth 524288 in
private def p16712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a5ccc0c31715036606c8084972f11141468324972b01141584b9381c20d6c5ab4b9188960ce25a4c0e300662dd45a4858d0186136c02b4b8f81120d6c071858909d600d40544b8d80f6077a5c5c6e316fa015a5c0c3d3092e0d8c0458441051a11845c083248bb713c42ed4b89815217762ee8056970f29ec15189768baf175c5bc4b8589361b8a19bc091066d2e0e2208324970314d42ec4b4981c62d22594c443078a0f7c09e85ab0a2614ac594816487e7024c225833687db0fcc23a83ec96ff12943714b7d89ba14fa5bdc0e9094e1b8c5b2c53f0b1e0e3a5a6c4a70dc52d265ba8b3d01512d0e2ce83f0967302a459e8b78966b0f7413a82b0965f15042db4b2981860842589c08b08820b441914b0f806a016a49ec2c505821f843e583b307ba0fc22f0c58f0b69177e1f081668bbb136c27645d788c217562cd85888b9f02443ec45c781ce00dc5898b78898f12f426345118a22176a2e0cb39015116ee5898b748b67031c2cb45b180ae0fbc2d4c4df0b6d0a5622082948b4712641ad8b788b43237c17889088b23096c5a64377850e168a052c0e301490c861bb83208717127c1c543c5892e0f12029c0df00a516161bb8b64871b09545a4424f849e0e322c1c0ff127900a60ad80288a870f2c5a1429586ee2cd2136c26d0b4109ee2538b2e821303fc0844269849e09a20b2c25502c9094e137829483a309b413d411784a60742080c101022d0456080811482cf09540b341d384a6074a0e6c2530399043607f810c821f03fc0874193820a064a0c8c10503210dee1278b0e84cb093c1324263849e098a130c24f04c10b7e13882de84f309b413c427d84da09f216dc27105b50b8e13882e285bb09c416e432586ee0c92157c37b055d13162a184c48a83150c2a045298a8614a228cc5430a3114462a1851089bf150c26f40c78b22031a277c59109dd15a62c885688a6b16442c144dd8b221372003c535000d140629a850089a314d426844bd8b0a12f2269c58509a515ce2c285728b3b16cc2d845678b66159a2a9c5b30aa515de2e385768a43171c290457b8b8e15ea2a8c5c70aa1166e2eb85d48b03175c2c0455b8bae156a296c5d70a5915fe2ee857e8ac317742b0452b8bba14aa291c5dd0a4516662d485ba8a6716a429945318b8214c227ac5cf09e90de62e783788adb173c2b6447d8bc211f22cbc5df08f90e6e2cc839a8b2b165c1cd44f58b2a0e6a279c59d0735131e2cd839a818f13cc06344c589ea031a003c4c7000d12f6262800686f312f4003425181fe2ca2107c251041d0846128821086470ddc19142ff86f20bfa181c37906050c061bc8300860b0de418242b186f60ac2170c27105c12de61ba838a870f0dd41c3438986ea0e225b6c0e916d92d8612c8b6084d7095c1354b4f84b22d3a5bbc20516952dd6073813e965b129c596417584ba05d215ec3830579078612d81e083c7096c0f1422184b2088210dc25904350c3e1c0830e83bb096c0ee41df84b6077a19cc37f06710cd61bf833486670dfc199433786fe0cda5b7c20316dd2c6612d8b188a13171c284457d8a4e16442be45258b8e14925b9c08f015d2dc627385bc96df096c20e807b03bd2db61ba84a707152da61138b6896d708f45b4c35516cd13c62a184f096cf03a45ab4b65811a1114168832296c703cc0424b618892086a1c7c375071d2d7e2c585c58b8e17125aec37501c60d541c54b5b9256236404e88f096b32d645ad80a10146231a5adc8ef013a235a5acc8e911a2027c4944b5786ea129c1c58b310dc50c8604582d10641087612c821c96ab0324068808496a72d4407580d10165063e082818e96a303ac0424b4f88920872135c4af04d5168e1d0800f077600842d184cf8b0a133a5a6c07b03c12d2e12b80f504d52d260208166843f096410f4b4784b2112410f4947811e02d24a0c495080a117a49ec06303820bc42ab84e98a9601ca273c58509cd12e629a84e885e712e417982ef128112e649e82f1128d029e03680a681fb095c25c80fd04d5142e1ef825500820592133c499049e03a411f8266878b0f7c1ea83ee871b126c132413f86ea128c1c64029878a040c0148b1f027e142c27b4b458a3613825a1c02d027d146e2e7851a839f094c0e74b2d849e2cb25a0c1d5023d2cfe29b85138bba144a052c375071a029459ec58909d7175c2754b3b84ae09aa59cc0c300ad2cde223836908d52cd6045832496670f7c0898166966314fc2c7c5910b1d2cbe12981ed165b03a413440b986fe09642258490816f02dc06480b89657007c2e8c4f9099b17442664b29837a05640874b27801e0082592c44909212c8e099810a9643114c1798410963f03fc0ad810e8b4f17042d34b1d837a2c6e22a84109633107c03f81de962f0bc403180748aaf0704087454b89fa13962d484e488df0e0c1f282bc88db11b423f846e8a0f01ec0fe80848993132428345058a0a16142a545458b9e155a25fc4bf0a89157627685b30ab9142e2e7850a8ae301f406d44c3898615c22d0c3a104f1130626085a0962b0e441b7451d898614722a3c4c10a8d140e2e785029627016c3f4c58d09b716cc26d42a987b200dc15446e3849e099a029c03300a51b7636e81f503ce07cc37146dd8dba1fa40f486f08dbb07ac0fb86dc9623024414e410b81fe042a587c0e904c9) (ReplayFast.packedGroup 6 0x2874298c39106d9092e0ad8582821f043c125853109f52e2e2508265166e10b25b8c0e104352d5e034840105c12d3627f84e700dd2cde2a085cc963712841344b0f84821d52456c097162d22ae17883f9163522a60318072914f056c08548a5850e2c9a451c3a1077122860db810c913f2c3c1db489d879e13d244ac3cd09e921ce1c882cc8ba30a1c00785d080431344010485b8ba2042a0e8c1d104b6097408d46d18da20b7a3e5c1ab02191e7658783b88f2b130c2a445d18ba20082368c57309fd152e25e84fe8a3f06d41bb41d183a221ca182c2b30535074618288ad05e2229c28f84f7097e22a442d81d105cd0c162a5851f060a0684274451f8a3e225418281a1021d15f611a874a8a3f147c451454b80c2227c12c825b033d147e44a81591155123e0f68638890f01cc5b8840e83a30be418388a5050e0e8400781d086ef01cc2a5810c860b225459b825b04ba0c143ca82590f3a1cac09e81431139063e0c7851f09ce01ca182c48703ca2254450842116ae0c4c454885b02660ddc368841900f21f2c2be8304890f2284243848f087122865ab825b04ae037410588a103de07c43644b37966e2d3444f4b57966e227c44a8b4d8346228a59bc25904b6066259ac23b049d2cce59987b104521ea2599c22f04761fda510c0e5171524f61c882c88fd30de427080728fcb01145d943358126112c19a45b7893216da3f0cb7d04d11f7604487d98886083a3eac0e7071d1f2e20c8079022d1f1e1ee83ee8f770ebc38b47878f761e1c1a186668f770d041ad865e8f5f0f5423247a5882a10b23cdc3d707a61e4a39dc35706b20d4434f458184b2023c06d452d80f21602108c0e9027a0894222808d169a084429685388b83037c26e84ef0b811b6601a80df0b47168c33ac7e900ad188600681008baf038c2d14461888211822b3c5670b1916de5bc85d508bd16d60e7852908f916c624c85d68b0310640e74565881201b4510455f892e037c1ea80330b6111ae5cd8564871b176c054436789d602a219bc09101b502d6048836701690aa609d821e84ab16042c4421b8dc603ee05484ef0a7d03e6021805681bb086c06e82c50fba05ec0be87bb01d21cec10d80dd058a1f7407d86750f36086c07680dd058a1f74253833716f22d5c2c385130ac203e207dc359047a2d5a07cc21b01da037416187cb008a2ed45d88bc30fb204ec1b480910fca08a45d487ae81bb086c3f080dd0f8e03e43dd84a501f609542b085ab127a1b6207dc21b0fc203e43dd84a501ba0b043e583dd01f61cec1eb83ef0b6e15045bf823d047e08945dd867484ab02fc3f0821b01ba2cd45dc40f98436037416087cb0f8e03ec1be87e104ae05dc02e879b0db21cec12a804507660f5c1f685b50b5615a42898b35176a2ccc5d887d50fb21e9409e807f0f5e024c06d40dd8fc21f74251821b01f2037407180e90cea1eec0bb83370f361cec1ef83d707de16d42c7838681f31f843ee84a3043603e433a80ed066e2de42c6859d0e760f5c5e483ec81f303e43dd8359175503e6251821b01f20aa433a81770f361cec1ef83d707de16d42c78b79066f0cec19f838c8553128c1ac8b790b1a16740bb879b0e760f7c1eb83ee8437188410d8b37178e0fdc1fa82bf0f8e1f2c02182a901ca1eec2af86d90e76135400d803700a90aa602182a90e7600dc02b84d50ac2157c3dd8bbf0fca11ac19b844908ea1ebc1128b9e8abf158428981790f360f845d88bad02cd0aa6021873b006e0aa402b84df0abd2f1e10d80b7166e188436c87e104360dac3f283d30f8e006c1d983ed178e16ba5e4c7c707661b625e3c55105112f161d9801b07da16a402d4bc3928e02d43d7808701221f645da8b970ac716042b14b37843618843ee82cd07ee1cec01b8b3717861e6c0bc87bb0db2129c2e3801b0f8d2f0e073804100ae135426d85130b1a2de423a849902ca1f9409d813d0f5e2d1e0478b46966f0d5c19f87e5166e1f625e0c481091211aa5dfc49b047e2e7a154c33b06ce0dac3ec87e5051a0aa25dec44908d52eee3d787e506d6251a5dcc3110fa92ede2b082ae976b0a345d9c3e1055d2ec61f08164961f130427c45cf96220af21c6c5cf0169086e3108675006a086c58783f707ea0afc3e387cb071a1e6c0bc87bb0db21cec00d823d11a10e3606f80350086015c26a85610a260f841c68165175b0ac41578275051a1f545d687d8975f111c1b2846a975b1b6439d8113027a1e943d7841f01712c3e3f086210cea1b6439d83d70f8e037c1d9801b07da16a45874b858112089c05445bb84822e1210dc6210cea00d406f87dd06b216ec3f083f707ea086c3dd8bab97562d5a10dc0df04ae05e43cd86d90e76010402b84d509b6144c2c685a316f21f9423a8165071a04ec09e81130f5e1e942248b470436032406b826b03ae12422ddc359006a037c5ba85890b1a13ac26d85c10b761eec5d5c23d0e7516ee06f803506b22dd42c684db00ae03142c484eb0b8216742c585250b76128c36c873b07ae09241f783ed0fca03d423d812d026a09ac08b82010f492e3e06f85a3046a2e3a5d4c44b043d2e9e0208056974b12645bc4b9384822e4a2b8c3810ae12e8e24d86e308c22e862cd8538866f0abc145828d0fb2111c19b4b9f81ca00dc5c54b9d827a08425cdc57b06092cd616087c7166a)) (q (ReplayFast.packedGroup 6 0xe845068281055a094c18c82d9063e0c741bc800b00120e441b6836f089a025c50181bd02ae0934206803b01ca12842d9407582660412002c965129e259c099818f05da13dc27e84fb12c216642d380050ba2256a002c50304da0a0414182f9061a0014159895c800b0ab42b6854507f203fc13883c309ea01d418c8253000a0b8a03ac86705760e441b6836f089a0f6c1f383a7059a103407681a1035616040ce8954800f0a4c0038075020625944a7896707f2063c27e8599163a2562136c133029e254c0a2816302d225441d1800d0229063e1288958820709c40818a2713ae0fe407f8133031e2834143800f04da132c27b801f006e042a136c3a1097e13d4270828f055a0a6c50b418f82660fe414182f905b627b4082826d09ee285c2b6818f05390b6e09983f900d21b443e5426d826603fc1fc8271020a13dc27e856d0b320b6c14882a1063213d450f83a313ba09b40d081b7033607544fc426d8822092e2268530820b042c0ab8a028207040c08289d90496273c18282a313a1092e1fc827107420a1c2f382a3054a27444e9829d05360c6415684e10a92151c2cc84c30b2a0b6c1e782f9081620b42108365062d0416099815b021613dc25f81050546286414d82b3055a13845074105820a0a8c1fc813302b6042c27e8599163a27fa082c3f90266056c08584fd0b3213dc2b684bf053a0a6c18c82ad05c20b6c00182f905061fa40828391054a2822082c3170842103c0d081b70336080c4f94103820613dc0828133114d04164e482a313a20a7414d82b306320ab44e78b5707420a1c007856f0a8e09e2081c2710ada040c4ec89c907f204140348b5705be0c6417c829d050627444e7802b001e0de2081c56d020627bc5ab82a306320a7450c410382b604cc08584f9098203fc13883f9020606ac12589e507420a1c27a83cd0771092e18282a313cd040e1fc815b0266042c27e85990ada1044207844d08a6108408189e907220c5c1b682f9031f0c6416d41038ada01a45ab82df05460c6417c829d1756284a03ac8f311be23d446383f900622c7c27e8599163a23a2018c1bd11d1001e003803100ea241c46484f311fd01d61fc806304e203fc0e0807511b6040c16f82e105f20c64141829d11a623541d083c306360e6c46b859909ca104458b844d012e0dc2081c1c101fe15d4261856d0a0216e408685570822103c1d683d1073501d60e080ff00ea15d425c8501162e00e42ab40758496070407f83f900c609c416f82e105f20c64141829d126624e41d0831b128a0a441cd839109ca22b41b7403180c601d4081837707f2018c138818f099204140d6826d09ce15cc58b8097013e24bc007803109791326264856f0a8e0a8c525829b05660ab452484e187420a1c007827889930b8418c829d0546292a136c5bd031e0fe41388411081e108445484e10ada138c1d683b50bce22720c7c3f900c6293c0d68621025a28dc08f81cb031d040e2df84c9026a04b40818a5d168228da081c12d026a0fe403184f30b4a09b451781d5023a29540b1816905060c1451d82f914ae040c0aa854305be15cc28645a5823e28ba279c1bf115602742de84e7162d09b6143800f054613cc14e829b06320ab4170879504d913ce52b81d5146113262df83f900c609c445281a1037e06e40cd84c90a9a15d42d282df05c20be418c8283053a29841d08287001e09e41dc85e7051a13cc1e68a7c8993072c26484e9145e0754529492f85be0b8417c831905062c5453748a58b7e0fe403186218c4216e42de856d09ce0b7c58b82f9013a1bdc141828714c118862df83f900c6103c2108bb309c70fe403182df05c20be418c8283053a0c5c03984e3099a18844528a728c432c843108287072229ba310cb27054629b22dfc06306ef07041bb407580c601d42df837782660dda2dfc07512f218842df88ab12dd188603a80631759147e224846889d30e8c3104075838206fc4b74007800e01d446e42dd87420a1c1dd407580c625ec099837703762692003c063000e2a3c4a6813300ea04060dd8ae080eb0ddc5474007800e2424038806312122c7c27f84e700ea02744974071837624ba003c06304e204041518a7f05360c141568a7507420a1c00782790bce153425c8007006201c2080c06301fe056c099810b0a3e13dc27f856d099e13a40d081a903760404006800f15360a0c17c82dd06320a741518a9c95372b0c5598aed15352a765648ab7153a2bb60ea819a820315b428184bf04e20de40158aed0336072c5cd8287159e0a0c17c82df05ba0e5c18c8101053a2a740ea8ac8973700bc00f4aed956e0a7414d8319055a0b7417c828315661fa6143826c85272e6c1498b0d151a270c3f48a7b83762b7a3f4c063163e13fc2738075013a2b7a149c06305262a2c4a489c103822ecc1fc806305be0b8417c831905060a745768afd001e00ac3f4429387f2018c53d897711b207045dc87e917760b8418c829d052626c25ddc1c117652ee6031800f13520a0c17c8bb305bd1fa60e080ff00c609c43f44a7b849629ec0df8a6694f7092c1fc8063054629ec14e831905c22ece2ba8bad897201ca5cdca23144a27544b183f917522c7c27e85990822103c5cd845308420be450e8bab87220c5a5d4c1bd14012e6e1fc8b1f09ee13f42b6859905b6104418c844d08a6) (ReplayFast.packedGroup 6 0x100c1c5802196be10b200fc4ab1649004e03083fb035a01cc5a281908023005408a4007829a2452002c005035606b446f400591ca070447d4001859e001c00282f100c6009c000894d05e6168443188dd10be01c40ad8b1f09ee13fc27d84bf09ce169c00f8399072e0ff416983ff07220a8c49d829b05660ab449a827d002600440378097013602641b980c7089a00a200fcb1f09f2130427f84e709ee15b407f886110be2194431806304e20e44151893b053a0a6c19582b3056a0c6449a82e307420bf417d82f909ea0c5c1df83c1084201bc04b809b01320dcc2548491086a248c09883bb076e09dc1f583790b2e00940634001800a0bc40138001138a0b3c17882ef137e25ec099801f021613dc25f84ff099e040c4d682810a8a00841cc82d70802263c15683051366094c016898d028e085410983390d7100864df8133003e042c27b84bf09fe133c08189ad05060be4273856d00c60b8c18c839106de269404b8030803f05644d24001800a0bbc178802700022a3c544889911360a8c53f829d05360cb4156801f026a04b452f8a39023e04740ec804b0209007e182839114ea0e84143800f09c2153425f84d10b3e007c1dc804d005d00661c882c68003001417880270266000400c8aff05360ab4010810b09ee12fc27082b315e1006617880190043055c570401980560bc41778b0b026603fc0318271021613dc27f85450ada0de427384cf09a6003c578828105060be401082ad0056006401d8391012e0dbc18c81d10732094a010c133004600d4080806e800300141788027000204cc0ad810b09fe139c03182a3004100c60dd806e805f0f9c166402195aa06ec01040018266056c08584ff09a6133c27384f7097e018c17882ef053a0a6c1bf82ad09c200040268305056a22cc575839106560b341fb8491005e00d4037402f834206a40da8ab31586075c0cd400180c60bc4000806f013a0c14567402987b60fac1f48596800301b400e80010075009e5868a8d138629ec58f84ff09ce018c56f8021813a01ba005c029155d00160028a23144a2754478896317520bb407f8b1f143a13dc27f84cf0546285414e829b065a0cac005812513b604740b181690052277a005c2ad12c60bb450e82a3142a12fc443888b04e20c1415a800b1416003c00e804f00a20fdc2488021004e00bc1bc4027882628741c8896311122214034806505aa27ac06384c504fa149c2c983a50712276c0e98075006a076c33d402184e2019c013837880170e441668305009a282c007801c800b09c400288f311be23d446380ff07f20bb401888ef163e13dc27c84c100ee002c151802111d9002e15188ed053a0a6c196800a80ef049c470811d02c605a401488e280430c1447583a11129002e42c8857060a0adc47583a1076e109c47380098106020406d4005800a0024005802113b22864099815b0536042c15684f7097e13841598a0e80430bb403b89d113a60a7414d832d02920ab4010414990e221bc09a812d1396271c08f811d02de0764082c08301b5008618289cf050e003c27080210a9901de07f813302b6042c27b84ff09f613e426784d30b4e130403b82ed142615b425f83f904e20e440818a0705020a0c15c82bb05f20c341858105029207441b7809700760f3400084f50752007a0e8c31905c6000c00e418f86da02441b94149942621f444082cf02921244249818f07b611341b6837301220ce20c7c87d110221fc43d83f9072a0efc1e083b7084e063a0a4c87d110221fc43d83f9087605241ed8395077e0edc2138425031f108c4fa8597010614d400e80db0006021c19282e2820b0bb4509839110fa2204026804f00a20b341f383f7092210ec0a483db072a0edc1dc80190209052622a89fe820b21f4440887f10f60fe41388427084a108c1d589f509ea020c1df802f01b6165c1bc808700ca031a081c287001e138400f82ad009a24f203bc13302b6042c27c84c109fa166427f84d309ee15b425f82ed07f20a7414d831906fe0ab427080770002000c00682e303a20be41418a0906560ad41c883170842040c1b980970076013400c82cd07ce0ef2081c421089a12a42068491036e10d44f940778266056c08584f701fe09c403b83790266056c08584ff099e00bc00e40778266056c08584f7097e0ab4270837f09f2130427d85a709fe133c176806500ce0acc504832d06560ad400e8a09072221d443b8879009a013c02882cd018e0f9c1fb8491082601d41b9844d07b60e541df83c1076e10942cb407581d602ba005c9d7142e01d414d84f7055a12fc27082b314190026138828b00560a8c51389d707f203fc03a84f70a3600241ca83c707920f2c4f0800b13da06ac034819106f20834006814902d22772005ca2713ae01d427c84c109fa166427b850305da287c09980ff07f222444468271059e061c0058103001a13a41bc81cb00ee066c0cf82150426072419c81e5020a109421185b4820b092c2064103944e002c0998893111e2774081810505ba0edc50683e705020a0c18682bb07220db4166837301da0cda082c9dd030e22444468427084a108c20189f908fa075429481cd1406055c3a44103944e11342068427168227e2005c1bd1405002603a84fd0a66166427f84d309ee15141768a1f01fe0fe4448888d005609c427a839f073a))) (q (q (ReplayFast.packedGroup 6 0x1c2c1d78708815b037c12480330159151607a826a881f03a420745438ad2145a084c54b021114ce06182ae8a630f845ca41e1883e0782279c4f30a6207c40fc87e68a631fb40f688128847108c27ac53109e911ae545846b138114c60ae815302b225aa27ac4f512de053c4c344f582b613d2294ca6713420534552447388e61312269cb5909a6028c09984ca89a712e45ad84d1013a275409289da8993134c2648133024a2a82279c6eb0dfe07bc36f448b89161bba242cb670df511ce23e847309e6121228dc75701061daa286c6eb01061bea233c287001e119a095c8d90256232a280c6af0d7e07bc35544ff89fe2524095891289ff04d40948aa288e7056c23944f582aa057451e44f382aa132a23ec4f308f911ce092847289e705540ad88f8898b13145518a8b024a2522262c4c5120e049c48944c5826613121f7c3ef16fd13a61f2801889cf0ed41d9884c87df2cbc1f744e5881a1d8a271c75b0cb6089c3a744d3921e240c093894289a325dc0928984899f232c09388d8899725dc096896889932a140968a32898b28dc0968a8a898707e40f8873e897b07240ea81c68247130c091890511ee04ac47e4123897a04c40918910897b12f448f44c3898604d4094812f1469130e2618a2d025a296a261c133024a2a4a25ec127121512e625c892b11fe049c48644b98972299c0968a2e897304940998a948927024c5a7410581c60412245c6e7044e191a219c22708650bbe177871c890b12140968133145112165218125152111f6466814f119111ce0a7897c88d70534556400791b6001c483446796560432230c1ef0105117622e86810eae08c43fb40518b0e144c028445d88ba08f4113874c88bb195c112867c886702245b8442f810a01f418b44259342056c533442393462a9c0a68a68873b12841ce8268881b103433182250cfd1046252826887df12941f74319863217841f6440f96ca2cb2206c23d044e1d4a15dc14516c1040624f82bb0201073e0e780c1041d100607384008817100c1a985b6881317544a04401806a0d6459c439d966e0e721ffc629048e185a1fec363069a0d7c42343fb880a125407281f5166a0fae59b87a487d303a41c743d18b36116a1e0c19507820872175c0e705d50f3e1e7823b048217c21e7c5fb0472188a1e6c2290cf90f2e20a84170fe50f2625084a510790f1e0ca8b4f078303440ef42b985720e72193c039064d02961ac80a48757088c356437b84ea0e3c2b38b9485fb07d417e424f81c209041278b37075508b624a80e306f5029e044822d014d0efe0ca821c877b2d7c1ce437b848e0d6c202837b16f10eee2e9845e876f198c120879087571254201842c8753091c32a43a783de0b4a046c445011a0c8a1cfc3af076a1af21cec43308e610ba1c5c49907150e6604880b0872b038c2f94021893e101c1a8802087170d5c1c3437d880e1014386437b8b1616242e2859b085a11dc4a04105820a0e2213bc2710ac609da158c04500f20ac21bbc40901b90dd620284030d9d0ce61ae840908c90cae202832a856309d420c82b0866f0904330402180420e1a196c3b505110c9e1218495080a0f641b180ab0bb61192181c49f071d074e0ca8b1880ff01fc0f141d186aa0e22002c1d103a60a1c00242ed80f20c0a171c49f0e3907460e882ed064e2a32082cb3d0209001600282e28657117423b842c864f06b40e08a4c864312641a98b78856311ac15841db86b609040ed431f832a2d3a18ec24301550c6e251838e8633128c1c342ed83a227520e9c1d305d90c364a489370546236217ec23903b50bee04982e883c301fc0f04011874a0042179c523022d02ee0708241049d02b6045838d08c1001600288f50352245a055c0ab017602b2142c35b0bae175414242ef8dde07bc37042ed94ea273c0d68a4885d7127c03842e3800a242204cc40501310b8620b802285bf1254202842c85af03a416b42dd8d661ac413a86b685b70f4c39e42d9882e10b20edcb6d1662076a16bc4a716ca076a16ac7330efa10143bd407180e20e3a169c41708610aee5af838e857317142d742b58812101c3c942998d7a0f6438f42938de6092431e428f8d8218e412086ae804712540114285892e1eba13cc233165109661b085648323038c0c8401f84b2007a13bc045176909c60468b9684db0d24589425386920c82126c3750715092e09684e8843f08d43ee40f181c216ea05ac0f10169086e07f855683b7129c1bd41d9895e2dda0ebc3270539073e20b81ce83a7074c0d581a9141d074e4f281c1156507460e88abb038227aa0e8c1ab035228920c8c34316f105261ea849707dd04560778b3a820b038c054410381c200cc02185dd1709040624f87a4819f075410540c78f3a043204dc13302190266203884e810703a4253826916622db203bc285116101ce25183890bc20fba00ac015074a09e2038cb5f086101be245848506fa0dfc037846906d901be03288bf118a230c03388b9091612141bf88c108ce0bb418d8453108d00b61be80cf01ae0dfc016406984022cea033c37f07060a62032c38106fe0baa028c045176100ee01d8268809f17841f8403b968614f2018c0e9094e11041a0823b166a00be5d0845e805b02bc1b7402983820432013c363006a037c24b82411732086a012c44b0126087a011c37506a6) (ReplayFast.packedGroup 6 0x1bac37d863f0fbb0d6404147d580fa2d8a234c4ab08d11f2e11f822510051a1e11b8243048a1a1a090c49d086103b621c841d024102c607680b08ba7105c2e9402d832a00b23e0c4a907051ebe0fe8b8c83bf0d340ef422181ce088423b80228d0b266c4c9829f132d10de21a8437069d08c634282310ff11ea601986808f3f1e5c244847c8f2f12a423446c7891211fc21c43018cde0c04340466f847e08f434b436d803e02e41b64293852608f411f864a8ae303ac2b84323958207044f843018492205217fc1c1134906e60dc8a6a8183162c2c3857b0afe0bfc180847701820c8a0a7c66f029e26ac0a68aa8829f053c0ad8988843308640a3466f92e229cc0aa8a3e84231cbc3d887c10f2e1ea410887c28bbf08945bd40d9819a03622ddc25b00f6036a2dbc02505d1011e079804701b506b60d481ad139916060fe8b5081930654064455988060d84231444f892a11dc227842a892305a40a243cd888608d42db43c181de2dca0b9c6dd0d8e03740f786c8805b00b40b9438d805a177a004c02d001101c60168070870700b42dd401f805a007a1bfc02d0b010d3e016849081b700b406d43258112110c1c641fb8dea1b0c37d86e504ee1be2022c1130089019627c84c1114500b60fd802d00c90abe1a7835b068219ba14bc3af07661922065c0cb0d2d07ee1c1837f052e07ec43682a1117507ee152829f10d1077e045828d054e15642b0857f055e11e419240cb879a1a02064c1fb01920f040ef847f0195016e0dc805a889700940cf421d8126112c0cd821c8f3b0d5c1a587d6869f19c41a787d68f37059423c8b9c8b4700cc2d145b589d616d2056c34f01591e5601a85c0877f024c22583be8f270b9c19a4675806628822e6c04301ca00dc5cf828d0a67015c23a8bb709a914160758b55015d06b653581ad148d0da604883690165102e11e8b668443039c20541738442036c0b9811c81af03ac06880ae80ef035c03b4483888e11a2220c5190b9904262468483087103fe07f81088023141400843dd86960f741e98497088214cc2ec845a81ab035433a46ed89361bb2053c0e3014d0a561a5829485d7105c17543f9893a0fe22eac0e90ba90fa625383e88b2b08042ca432b892a0caa142c2490509119e0998466874f12841d3477b80c60372256c4ad175d078e03d81e28b4b126c2d2474f81ca104201dc1f9076200ea379c3490b09133e26584cf11911bb611485668da30d645b34465896e2cea231c46508e2118a064c4890902032410e46b982d20602131c1c1169a086a017c49b005e098a35bcb01136a0a8c579462781c6038406f862680930124025820902fd1ace38386410dda076c386403b894a00ea33fc2090bcd14f626d853c8ad30d44041453d8a7a0982176c41905d9029e1aa80a688fb12a421c40cb81962cea003c47d000d0fae20381f507d50f861a9808285db0b4417642eb876a07c4175437b87c20dea299c5690a6a0a342998b8287a30f442c4438184820e0214ac28d052919ee0198b708ceb035c2484277867e09da31ec33d049909b6073805684ab039c33a8b7883570d6c071849904da09545bc41a9835606a22fdc5fb015d18a607a820104d5134610280fc8997132c09984d08193032459d4621898a132422c84b88bf7023c0cf45e781de09aa2f0c201169511be025846e816703ac05943bb888209b424a84030afe0eea2efc0eb0b010e6607583988bbb280c53481c115c106960d281bd035106960d289d9034e27220d2c1a5037e2942033c41700cd117e0448359046200e422f45b186b6038c2d845db86ae0d4438645d1895e147a2e1c1f10f3d0c0e07383028b2f01ec08f407f883e01fa2cac0f50ac506ae0d581bd0382278a0d4c595035206ec5584595940a068c4f7454d883a165a291c355010512ce5be8054890f06545b743f9882a153205fc089046a02a2031c4b30ba1016e1fc8063090d015602a80bf00b50e0624d808b069e2dc2117cb7904aa0c920b0c03907b205820c4c22f03110de6048836901650bce0fc8b2c809f128c027859485bf109c4d642b192f2052c4c541cf82ba25b2085c3d707b2213a05ec79b0f1e0f6442a407180f6096c24880710b2101de03d825b083e0784248807183c607f410b819c80df0f841584067893e0ed40f8811305a601c42e180bd05e5019644b885d00ca019c45a406590d601bc015826f00ee073c07f810b09ee0de4032888280ef0e041c1800f00ed073e457815710d50196031806480df01bc099885c80cb019445e418983d6062420b8443039e170c16f41cf8a4614ac0e745b786b6038c2db45d58b2a2cc4208445f81c62ce21c6c38d08bd174e0f7824e8ba308245a545bf966e10aa2dec09317210f6e09888a08137070404d416788aa0f6a022c04502cd16ee12d841d092116e620d843886ef100c1bb43eb81ca12841f582688b6b037c1248033015116ce220834708b5169607285a1847e1b8a2cfc0450bbd103e253840e8b2f080c2c8459589461f522bac49d0faa162c2c685c50b3a10a423d83f08ae7101c20187c88a8f151c37b45439666150a2b7c3af0dad15b60a381748acf03943714543902a088c401416787c21f942a181668acb1f8402b456380f602122abcb4d02190e76072839c8a9b0ebc218454b8a921ec411f87c88a9308dc12288148a8f)) (q (ReplayFast.packedGroup 6 0x158a1c1c6eb07520e0c2424301860213321e7c7a90c49005636187668023004400a4277879e0ffc2f94181830209da34dc655006a18322e1c6af16f61aea280c5c30dd61b2c0fa86fe8847108c280468787661e3a33dc6bd07a61b0233ac6fd07aa1c022fdc70117021be2232c0f508c917b637f86df03d61b2a2e1c473102607dc3d840d788e6035c3964155948225cc0aa8a828adb1aec20786ae89cb0f94025856c82eb00e401b85ec829b0f940258174825718bc01986908253053409581350252261212ec169023505364cc88cf025a25fa0a1c14309ca053452e4095842602520e7c18502fe01740ba414389ca050c0e740ad87aa125c056425784ae09740bf459f87aa0fb2191c32314a513964c88a5302b62afa14cc3d7053106062728815048e1a020bfc17f003a06022a1c157138110962128adc8a2b204c1d8881089eb1eec38c44e5847608e434b440d902a203c1a0880c835b2ccc2a187c8824f0cf41a98834818f049c1d180c682a313d40a841a5834a06b2118c40d04621392220c4410a291606358876f07621db22b7c6c9081e1b522b5c0dd0ad61b2c1d887c48ad70ed42b7432b8b8a166c1954519849208f43de4441876a110440d451588821bba271c479174513362a587568927065424944c386aa0d4c34b446b84821fda14bc2970d4a0ed4323444187660ebc37842f1847a19d202dc2f100b50b6e1eb82da866f0d6419b417b8d0e05ea0b0c24902c1011e12e8046887312bc5de43e1893e2d721ddc23d0cf50d261a483ba87a30d7435143bd8e760cdc34d43ab837606f44fd42fb85f606721d4c63f0e02090437543a7896210e21bfc2a315890cde1af836310950b16236848306dd0a563de82950f690b0e113880284ef19ac3d882410f91088e24c83d116f105f639e87490e5905ee27183a90ecd044e19b876081af07dc2398764808b044c395401d803a05ec0be84c3008a1abc06b82770d820b0c31c822704721ab411186a885870c841f086a9011e0eaa06bc01d008a11ac022801d098605f435782770d821aac06b8639044e1ab422487970d7e07bc2538b2d0a7e163c26640d7808a00740be86af01ae0aee5a881e5081d09de0798241045218e45b986ac808b0b141d3801d02fa011415d87610eca0dfc39681f704ee19543ab83b5077a1d6a13bc17b003a05f439282c307c21d64048808f0ebe09dc3a543a7803a05ec0be84c3008a0aec3b08765093e0dfc39681f70e4a1cfc08984410a2a0e9a220c4170a4a17140e681a708590ef624f8407077a2d721f0c0f300ba16ea1d3c59f0b850dfe00e804502fa0aec3b2876102f61c943ab80670e7e07f418b811d03c10c8603d858085770074022817d0eae05ec39283130eba170c03782750e7e14c42a6856b022214642cf4223832a0aea022c321098600741d384730e4e0c841d3847301e6130c00e8045081e01ec39b822306fe1d421d3c32101e600740be817b0586141c21183e1081e1ca43c587430ee60ed408983a70882167a239c1f303f203721bdc227161d0c86261801d02f60c8423986dd0bf6129c07483130e8e07cc39787230e6a0b0c1bd87308e8f0074261847306421b74393c40f0bf51b76103879e88e703cc36e80450406158a022c2c3098605ec00e8045081e07cc0f6872a808b1cdc1118751043a01121f0c76b0e4e1d043b48b2d022611ca190c4c3003a05f41f0833709c60c4c19081ed0e8e1cf43a4c2410c9d1d1e3a386670e92089c5b781950ea91d1e12082290ca6121c328432181d20c821f0c0f30dba0f840f281f303da158c39546dd840e14121f0c3e10d871e342b4877c87c308ec39b83e10e6511a622484688bf71cdc11c86608643129c59680830a7e163c19045c385861d6219bc3370f19152e3b882410cad138e11d82390ccd0c8619d87870f26138c5ae83210ccd13365ae86b48987130c00e82c50d7600740be84c316f61aba261c17b023a12e2239cb3f0b3d11ae16286ba8847130c3b281ed0e8d0dfe02e837e808b1ca435d87430ee601143c143838e021bec1ad863e86d32994494813315b50cbe3438669047e19da10bc217033d0c3e2fd81c685630d6c345428d923a2b2c0998a58842b227c0864211832a1eba0ffc35906a219020fdc4030ded05ce36e817282a3108c158815102ae29120a6c1571335050e0ac815b132101463758b7b0df500760a1817b003a014416282c302fa0fd40a641538dd6103c37d414d89620e0c0a681530846152c2248447042208ac11b87f682a7001c27a846b050e0a040a7414d83fe1b1a0a1c01d00a212c40bd83f50706050c10a8b6e808b0a3402240d18dd61bec2ef86e480a3007416282c30fca05ec0be8051000e0c4c1408001029e0a1c17380d080a3014408d8472829713d423540518dd61bec0288b7b029605440a9897880a31bac37d86f50d8601441f440d1936e2a040a68aaa80bf0dbc2418372803b0b0c14082c500ba0fd41fb805f003a16ec18b825b083e03441a7401d80be05f40bd82c5058601343f287d503ca082c003811b08e607ec5b9801d0fc107ee00381e5003a1f8437586fb03f60da43e58b7a803b0684140814f05360a1c007846b003a133427c810d170d0346068830f065e0ba20b9c17301ba07e42e147d58faa0c5a3f2c17b0289132e25c84c502b2057426588c88fc3) (ReplayFast.packedGroup 6 0xd7c3bc4109876e1d8a079c72f0ee21d040c4874c81a315f43b340b18722017a051c7d107a61f4a033c7c907a61f12003c067000e007428280b700ea018c0bf808f040600640a385b680cf001c079806716aa10bc1c880b080cf019c0038321000e03cc1874067814608040bb800700ea023c0a08197016e0e440a881a500cd028e00380b70722007418b8075011e079458880a30b020c1c0008af516060a8c4db40a3873e06cc05180d081ab11dc21540cf96be048203bc07701a9028e22081b309e9025614b863f0d2a0ec434940858a8e139c345404d86ee0ad439e400b88c614440af4007801603cc5aa8563000e0134160829b07220c54188801d05ce0ccc12e812308da07240d88374809b0134005800701e6158c031825d02461b1c0e481b10f2e05ec36e8518809b002c3ea4007809a0e4418a82c100160c4423680f304fe2d542b1801d023e0b9c14d81230666001c16e81a309a617ea040c12f051901de198829c80df07842a6831680bb07cc0f4873e809b002c07980850b2e0074079842f0212018c0e7401586e60cd2005c04d001605dc0a2400b84ae0174004804d001600540e3400b84ae002c18a805d07220024026801d0d72028c079820b012a078c5e0817b003a1752026c00b05820134102820102ee066c1888151034a01ba026c00b05820c4418a839100ee07f4141801d02a2071c02683ff05ba047c1b44077872211b41c8801d02f60544026c39f15ba011e56d82a51341001e00e804d00020b9c16e80070296053c2338154802b084c0a3400b810201dc102817f008e005400540a3828e024c14e401583fa071c109819e8017002c03b81fd038e112c1b7400b810201dc102817f008e07f410381e5003a0544191817f02c6068412b81c708da061c10b8393002a028c310811102e20d3c20981cd073e0b5c293800b022611442c78457070d028e15786b280ef028c03b81770402033c0a0821d06dd028e03b81770402046c03b81770402095c0678141043a10e4104801d00ba00240be81a501461b3c31d86db0d521b5c36a83770509033e03b8177041208040a8806700ff066c0d2406781ba019c3544077810205fc023801d00ee01fc10184e904ae079421b8217034a15bc36981be80ff082c03b808102fe011c00e80cf0d7205b403f831682db084c0ce40cf82fe07940b680cf034a05440df416d803a053400c4077810205fc023825700ee0bec0b68219086d0bee03b8203010205fc023825703ca0bec0b8843702a2085c0d281be85f711b40a8817b0972170a04ac09505f611aa03bc01d03ca02040bf8047041605fc18b846d02f60e4c2c1815102da1ae403b4583873e1b3400a837715bd160600e817f08de0062294c2010b22120459d417d8426065a0bdc17b02f90cbe197865704721d5a197c23704861a020bec32f02f9145637d86df10710e7e3258581073e1a1a037c72f0e621cd4395806f0e45025604a85ba89a7052c0038287029d002e0058a8c88d70cd40a340678e461cac39b80670e5d06ce0d9840f0a290b7632582dd0b050da631084d308da1b4c33342d789720da412e85d305ae145429489a108d619522e9c1b30a52268423586608a2b110428a41b38dbe174c0d946df876a0ec441b44f5881e13d20aec15d12ed1b4e0a8825d0995192e35f839f0d61002e4e1800b161917560d2856b0ba9160e5778ae71416160c53845fb8dea1bf42fd863e8bab2b4c56e82a31341174e1d988388a331b245b386d4899312641c744c58992133c15284c4865f146419742af8d5e1aac31c86c10ba61afa0d1c5d5048a192a051c4c9099e12e40d182af014619da366c75b05ae1dda365c49508b506de0db87b68d871b0c3e7835d0fbd1b0e1a883570fa516864748a0102662732097c12f128604c448143418dbe0d0212dc49b0b4100b612d802c8cdf037c5c4454b8cde152a1a0c3410f9d028625d80a30142255a2eac24704861b0225dc9f1157a027c4c843ab83b206121cac6550cc2198c2ea85ee86471cfc2078742837f1ccc39687370a46193a0dcc0370be106ce429840f103506c60df81af036206e44e641b1836606c44ec41bf86460eac52f81bf139506de0738616836b039c1ca41af836a06bc0db8a048347068c25c40cd819a0af21c9c39309751a2e41483b1105511ae04f80a3140110b6390871906b6192220cc49f08590f761ee8825069a1a2a1eec34506be1a3a161c725105906b60d081ac819b034c06680ae8197032c161846b041a08d406541a7902220fc120869283470f740d181a70d8628ac0968a4c83c7078c10543cb87961fd420c885087bb12e40d186ca84530c54166418f86e6063c03a402f845200ba1bac0dd0db61b5c36686d306ea0f720d1c1a3037a245c0998aba89a7134c26446a386be0d7432546a186ba0d7c1a286a085870b0c40a43418fa60d043e644118d461042392c34110491be61d883ec8dbf1e741a887de8dbb1cec19b86708d972424546812d14711b0e48481a711f51a9601a80548d472cbc1f644b3806a12ca2dbc11f02990ffe2db819e81af035c1ff460f80f62d42097c12f026a2a122d1c22916f5044e2d181128be7183c01a86608b47168c40c82490d05168e11f823d0d45133607385a282570f3c5b3812a85930074164448589560dca1ffc6af0d7e07d435443a981ee)))) (q (q (q (ReplayFast.packedGroup 6 0x9e3908649000e1c7437880270c1104be350812f0d3d01ce12480e306b60f5403984790b61067606e881304721a520b3c33707a20ef20b0c0e101ca17c2026c04d05a9057600380fd08ca0b320acc42502b2150c545415982b205720abc0350569043e1f685a90d4903fe0dc805881d303a43138682813b0d8c0b087950a1d026e07280430a662882030c11d160d00ae2ed871b06ba1c1a001c167021e073c000828113722c145418a1b160624fc14181c1013604cc18584f70a060e4409283e3060a2bdc56c826f0056055c04e800301fe0fdc030836d157206740cf81cb097a092c54f41bb837606f40cd41cf82ce043c0e7800113720c141508af6839f059c08780011601059e1838282821f0a0c1838001021e26ec18282a315f1043e0008283060e043c4ce830505462b42087c00105060c1c087895f05460c14508410f80020a0c183829304a213ec2d38159060a043c1e182a3053e059c4da83e7039d043e22a8159135e0274087820d04c6018455a819d033e07f40e4429392e60c141518a76851f0a4c1474089811204f43cd42db82f2051216bc03505190b2e2a2818485931e245bd876280ef10d42588077056e0022163c0eb085d079e00385fe81af001c1d5405d81ae0b1c068805d0d5e079c35542c78d521cb406b81ed01a21caa095c6270256102c40a86250bae13342c480c306cd0b0641d862f0d22203c3b5849b05e2030c1dd42b1856220ec3488361104d0ac626182b110590ad601b8058855f0b6c39c83d90fc50a661c880b6852f109c44f83da851b03942b2407387aa01ca050c14301420162144c089041d095e12b85708013095c004422384ae0d3a06dc25701b507ee422884f102e0e0434e41498a2a1c0437e86ff000e180c0738289027e1634358859d0cea052423c81fb04450a261a986f6850b0d6c07185d7167a02fa13fc41d08f90346031841d0406001c1d38184816b009425680b500b20dec068427d81ee141a087c1bb021d068e50089cd000e280c47485a112b2229c15184f713fe12fc182827d13fa0f9c0d184e084fb23a44e68a03060a27f4032815b12b109ee197872f0f6208f4335425d8c8e00cc35e422989e215e210dc407082e106210cc0e11635052e1ac805881ab105c3a2402988e20352007c97712c6047418289a911b2003c00089c3136e075c0e0829b05ce26f415682f9043200a410d814b099d086627b84fd097e166413e83971641052e248814a823b08641518b87023a05644d0411d84320a8c1148b8712c6000400c88d9138626dc15682e704360be418384f7135211bc25f800f04fa0e9408e898484530864151829f1379086600389b1054a2bec45b8391000200641668af507c60b9c174830906520fdc1a7421787ea0b320dac0f50a5103a607480070369084e061840083d305d402c80350bf9028605084bb132e02744fb41e383c6127c250880e83c720e4253881283c303740f887a0839f001c439419b91ea289c51289d912ce073c143819a839f0a8c50783051431066e0e781330335073e0ac8a04813f2c244e1809f1449073625880ec81e703cc3b741bf811e01d2060c2d1067a03045b641b389520b12001c0030aad068e15682ca80cb04cc591828700c9066e007885a832f0a1c4514125800e0b32006c00d024a216a0c4c36b08d9060e305872f00361aa20b8c00703050486003822880d30b24163405980d2198402c83150cc9016632b812100b20cb431c405980d2198432b81890cb2016413a83110cb901662aa84df0a9e158400385ef0312196402181710cc60484298864d02f219540728058831301a43308171057e198a0b8c17102fb0f9c0bbc007030905c632d817d08ea11e40c4866706ba0f4c0bb85ad0b36116c201817082ef06240bb86668313196c0be865708f611d409081d90c9e018c33283af0512101c2a985c9085105f60b88189093a04841f885af0aa20a2432b4121800e17bc090863880d3001c2f780e702fa199c264858d09b601a400385ef0c9a010431c80590243006c32b40698346198c03481790ca901a60348651000e17bc073817d0cce13242c9854104f618e2034c0070bde039c0be86670992164c2a0838500d2065c332841d033604820cbc0690caa001c2f780e702fa199c26485930a820bcc31c40698346198c07a84b700d105f60d18663095605f40cb85e10ca9065e0be863907d2103c2c381f90afe065c332417d8c7219440be81d90caa07b4207417d8ca218e432781e9081e1954031817d0cc9068e0d18665000e17bc073831b0b26150431c82f302fa19520d1c0070bde039c18d85930a82161c2bf83e7070a068c32880630caa123c1ca41a3894610740cb8063000e17bc32a819b0acd065e0cb87c10892111c32d86530cbe0cf42c283130cb9066e32a80070bde199c0bd86ed0422194a0cbc3f5000e0b2c1f2800707ea060a0c4c3b10c7105f600380f50bde039c0be8663096e06243338b3b03ca080432882e10cb505f6003817d0cce062631c81d90c9e07dc2a282010ca2105c010865a82fb17bc1ab849901ce2de42c6859d02ef0f4c31c86f902e3018c332415f82be128c171415f8e2e127438c40458e460114354401987220b2400c4155853219ea0a7c8d7137a0a1c4d3414192b20bfc4b7412f86960ff434c41218cc22dec32a41138cc6) (ReplayFast.packedGroup 6 0x3dc06086ef005a07d417785070dad00b6089802701821bbc2508097002a122c37381090e1e105438480070c0e037c132824f0a7e1c7c29a84ad0de61c4a00ac1090e1e044c01384150e12001c30380df005a1b5c203801501821bbc11c81f51715005608980270e1200b436b840700da042438780070c0e037c04b871702be0d5412682fd027e162c37781eb0aee1b8417a8629059e0b4400a8712805b04243878709012e035c38f802d0e2e06ac38983730f2500b606b871f02121c3c0898027082a1c2407b80c10dde093c12081e505de0d2403d821101361c4c2448093005904b638f81d916d21bba089c0630e120c5438b81130ddd042618880070c0e037c384871706aa042438f812d0dae0c4c013815f049a101c17e858b0dde171425780f50c522cec37081e505b104b6084871f0e2e0764377870902272dac35e41098e2e001c30386bd01ff0d6c09e40c1804203fc12180c081ff1c240318027004203fc38f84d10dae01b419340ff8e12018c0138097000e181c12e802b03b21b5c203806d015608a417b40c189a21b5a03ec3fd025d003e00789c0805f110c0174021800e061403e805905321e243bc802102ce02da03ec779000e184403e877f012e055c07f878901821e440b381ab050a1e143c9875281ff03fc3c88391012e044c003861102ae1de418a878f080626fa07fc07d012e001c3088157022612b43bc877f0f0a0b441c882e513690306003861101be1de403e878906aa0e242c585c5018203d40ec87390c5209ac03183cb03ca03fc3c740c18f12025c3b182c90182148a06ac3630f2901f603e83110f1101f603e877901aa01641aa8109025a1d8c04181e506261e3c23081f516d21d1439c83c70ea504b60be807d000e1844314876d0e8a0bac35e410986aa01f4209841f08361d143c783e10b161714230876303b21ce40f580ff880e106206ac77900fa05dc010c1d90cfe179c39c878f03ca080406a802080fb1e4403e83530ef101f63c8807d0212079403e80590932001c30880e7071e161c2c9852b0a8203c43b1812d0e7203fc031874502ca1e3a084c0590f22076c3b1877902120824102878f045a1ce2084c499000e1844073838f0b0e0c4c295878f045a0b8439c80ff0e8901f6003861101ce01f40f280830ec60824100878f0e8a0b843bc407d80fa2d4207fcb19030e065410f875281831d8c07f87390462042402c80c10ec60c7c3a281ed0d7903063b184a70eda034c049878506860644041858b0b0e07942bd857f033e1dfc3bc80c104a60bb4139828b0e8a0f1c2468275057a1dd20cfc1e503a61d140f7817d86261e3a0b3c385031d05960f886bc825b091c0be4117826a04b408b40fb8e76059a01dc1f9076200ec134847b0b7d00ae07d802b03120cec0b28707067e0e64382416581f600ac0c4833b06a20d141cc8710805703ec14c802a81f703ec351864106c61c3207dc1ff01f60d7c38380fb069a0d7c256870481f707fc3228641068a12b432140a586de016435d833b014a1abc5b38083044e0a3c02e86ad092606cc21140a580b21aec07180070bfa0dcc0f486b501f6059402b80c30082029435384a302f21af20b2c4db0b1a0f840b2417d8932084c36c416580c6009a07dc06d03b21aa205dc3630176090407d413f8f4a2d7c126410385be26a207fc239046e016204dc19503b9022606f8bc480e701cc07f403982ae184c01c85f880e7055c01c860a804f1afc081871d07ae026c3248039004e01cc39081d90e160374044835f0556090c2ae80aa80e7026c32480070c121afc081871d07ae00e401380730e3209241b184970b821c2c2ec84d106720372081c6bf0136192401c8027003a05e430486c501be2e9c26b855b02061c841ec83630555040e35f809b0c92007430480df0072009c0bc86c5174e135c27581d90e160374044835f0639022606e80730e320624324806d0e15009e37880890e3a12940398719004e062432480e102061b8c29f813f06761e54106413f88da009a081c0730e32009c0c486490de208f435f4027811201cc38c8299004d03be1e9835d09c60fba04dc07305321c62044c0730e32022414c864881131afc378870b06be007404487210c1201cc38c809b057e1c0a04dc033047a01cc38c85cd0136040c38a828b0dd20d941f94089803a1824072825b0a7e00cc11e83630b8101ce35f80ef070a022421687210c9201cc38e801d0c1204f626685d7018616d42c4407381121c84077864900e61afa044c6bf01de19240cf80890e3a03bc32480070c1204fc5a4408981de192435f835908161bc409e81650e2a007430486bf01de19241ac840b0de21e5428b852f03b205e4362804101121ba4314821c82cb007430486bf01de19241ac840b0de200cc04581650cde01040dc416581de192435f8359027f102c378813d8486076406e40ef827e1c7409e80ef0de21afc0de8721047e073a09fc17d01df001c35f80ef0e3a0f5c30480e7006e0594125813e84a300dc5ba824b8b12156c155420d800e18220e7cb6706a61c2a0dec5e70de21afc00381850bbe11a4374416586a21c2a09ec1e501de1bc42b4870a81df007430480e701de05e435f86c5006e01045d384d509b6144c2c684c90e420de438a833f16f211d40b2813b027a2d1c37441b982f21b120cfc3550e15)) (q (ReplayFast.packedGroup 6 0x6540658b7a81ef079428240f184be0e0c0f6867881530e14041833b01e202a404140c9819218d2078c3990561038e14c825f007a038a075c81d00621a32071c0e504d214fc256846907ba14d426e80e30d121a3c138867c81c70394018803508661fea066c69500622082064c0c90e02097c06681f303da1f243f78315090e0c8407d883b01962d9a066c0e504d214fc26e80cd057e0a6441180310d2d0326064825f007a0a64066c40f1075032634b80c906be20b2064c0e504be00f4134853f0d2e152c3ca40b1882a2e2a029c0e701ee0a64407401d902a204c00e8625007a014a035c40d08122e92029c80f04422022011c053062a008a029c02300c6008c0358810804703ac349802300a62042011c0b101fa004c41e80eb0d2620dc01180e30f8a076441f8403079a1ffc06480cc81c720f401181f70029008e05880230a8a20fa011c0b101fa20f4009840301d61a4c41b80e3004608b41e682e108261f143ff82110fd503ae05880f0819b1fac0f88014816302c40f28205040e204406680530d25033600982990ad220da058c0b10d261f140f28013000e0a640758631106e039c0668063040220f43f5840705c2105c41f84190b960de42c7863d106503360588693053220dc0f280130ad22042058c7c50162090c01040b18f8a004c03681a28153049c161409792de000c0038a69012e0e4400c82cd042e00041fb8a630162075c0664097854a2992023cadd008e000456b81d7023901ae12f883700d61f1404b8693037e029c0d6883f01522d9a04bc83704722d9c1aa801280d720dc0358693037e029c3ff85a3107d01ae103800704be025c36882cb034d014e00a80070c620f2441e81f900a6030c16b4053800e18c4009835f07760082018c03501f100be10480fc805307f42b980e503ca2c6c29c859b0a76171429081cb0bd617a437d87c3047600c44a0802f005210fc21e83ad0736147402981070ed5014e0e281c300d6064a018c1fd0f8608ec0f2833b05620e640188827068e20c2018c405044200c44124051863e117201ec4f30a020c8401e84f30a02079408481d30622042c082822700a607e4028410982120c5a085c6e503f22002084c4f304fa1402082c63f03f21a5201ec4f30a0209f40848283003a189440780e703c60e3c2c684db0b12156c2798501020a0f8c08580e7006a0d6402b803d057a0a2c153410989e614040f281d30fee203c0f1810902170c84340410988be1d5a082c807003a189402180e700f607941c7858d09b62d4402b83cf0ead014e029882a81ef037c072868081e30a6416340d78242035c25880a709062c5206bc315031d034e18482e681530d4c00940a1875e0ecc013409d8b720b9a045ca79150e0a8c4ba4079816e0282029c839102620045b486948067000448d401380261f4400a803301ae1a7400386370042022c08380a9013a213a019c033000e18dc06b869d102e004c3e88239002a07cc06f84b304c100ce00381190c6d004e00a80d70d3a001c31b80d3109a041442784950226105c0f88109108601e407b8817048203c429d853f021614942e284ef0a5a1de40198053086602ac08b8013085503de268810501ee213a084c11301a6213400a80070c6e0c44084884882271fc408980c9100a041442780d70d3a001c31b84d1171e2122089c7f101a62134082884f092a035c34e88170216044c21981fb077e2012089c0d70d3a001c01a86368217035c1b1869c820b034c0ec8817109a20a406b869d002a07e410c853f09ba001c31b801b0d49034e18a884901ae1a741ac8063102e102c3bc408b81ae1a74045811280a7001c31b88170b4a14fc26e80d70d3a037c02980c301a503de06b869d0042001c31b80ff1091035e003863701ee205c07280d7109e126c14c8849020a0cec5bc85930a82096c3bc40d78312029c424810b109a103c0fa80d70fa10416082810b81ee205a082c0070c6e0a6442480e701d6129c1cc8845067e2de42c98541000e18dc4a388050ace08943bc40a98492090c085884e81170cec01081d90fa2090c00386370066037c04588490152030c02b84db00c61634126884c8153001c31b802100660412045c33b03b21f4412180070c6e00d41b288450116001c31b80df015213b426d8055023320a400d8014822707643e881190226212208cc02103b21f4412180070c6e00d41ac899e81ef03dc3bc4113802a001c31b8299062a1a744148085109a006c0fb86a509b2142409c81070ef1042e0ec87d081ef005407b80070c6e062442485e70cfe080442687f102130bac41440f7800e18dc01b884f0216268c11983c11009034e01a80ba8183075408d40af884e0a1c46e40a7814e19fc0bf40a78952062428f806909ca034408f409b805a03f203fc30105620b0428d812b01061a02022c0d30b9d00b61048201040a001c03f817902320374016814502a100b6354872f008a060c1da8910802b05dc38480150c8e0a6438b802d0e260cf4003860701ce018c013824d0b16171404d871f0a8a07640f282010dae086c370409b8e12005432382990e2e00b4389833d000e181c0738063004e09342c4859b02be113420181550b6500b600a864701d6024405740158e12001c30380df0226009c00a86e7005a1c5c1aa824d0b1213ac0538b8f025a1b5a016c113004e) (ReplayFast.packedGroup 6 0x662001c1250003014400c80110006003c1c88043016e11b400281a1038e005c00f84c5007e12f406080010da605a405a807c803f003c01e40178022003c1f381790182131401580e50116053c0638982800b0e44007804300060044016801f002e001401ec02b00030c441c8800105ce1ada016c011062a003c03483f50092000c15e4019805a05fa008c00f002200f41fa8003008a006201ec0b9007a2b32016c00f000611bc0344011801e000c008805b008500460018011001e04d4015802d0116016e00c83e3008b036415e402d802204d40158003001e0f9c0d7810d09f21304016819715d22bc400c842701d611bc01383a3039a2a62016c003002204d401581af005a003c1f3815b054601945728a07084e016c0138ae309620272016c00f005a0e8c1d089810206269c0138019096211bc076402d821a13e426083e701d608541dc80af1359004600783e7061a004401680eb11ba2534151893a805b003c001830d074224c446982a31265004605f8906801f003c282829b057e0044242802c8023003c14d82bf039206c423686dd01020042016c29b057e017a008c29b00560acc14d82bf00221ac407280a5029d003e14d800f07c601da002c3b5098a03740ea8004801f004414d804500b200b403782bf03ca15b403887dd01d21e2c1da800e80e3026c3b280d500360ed446c406f85360afc008876b00de01140a5406f83ca00b428d401182a205140bc80110536051c14e8093056e0afc2488009024601c40a940118022051c0f28491024606fc0704011828a05e414d8145060a01e40f28163057e0ab424881290056072403789a7029e00444c1406f83ca01bc06b817280f301e424884ce80f305140bc802b05360afc2868071805601e414d8147053a0c1415f82b705b6024c0388037029e075c0008009132901c6058808300e102fe46482a3120102e619d803d0d0a0a8456340798006134a030c17100a205fa019c921119e01e4151891903ae00ca021c11d001e01841508afc806302e406480430cd2037c3d880a70f7a00c43dc83d3006a03c205cc0b901b9013e1d8804f063611ec06740b9808619a401887b90f620ebc07b40438532038a018c0e300620afc3d940318192038c14c866901be12d402187bd07ea00d41b1803109aa135c2bf84eb0ab60a5405f87a701720a9c14580d30b79010e07180c9053219a401a82bf0f66010c0ef84ad0f6903de0648035001d03c65e286c881c71ec406480e300361b22071c7b701e2038c064838f0b1a136c02a80c9006e1cb2078c49f093203743de80a789520c5405382c481d704c414b403181be00c203ac23506490116001829900d20f8c0228074803b00743804017802e007a003c00702c100e6003803880e7001c03940e9800e17ca072c00703d1038e00381b681c3001c0ba40d5800e1a6a068c00704ed0336003861a8197001c31140c9800e185a061c0070c3102ee003861c8163001c30040ab800e1852054c0070c15026e003860c812f001c309408d800e180a03fc0070c3d01c6003860480d7001c3194053800e17c2025c0070bed00fe01480470266025a01ec685054a0dfa014c92d11a200a415289288053234400089270546075c492401f805a082a00bc007003e005c15f809b0c4a201c13e809b00a60a64340803501f2135c27587b110120d7c036827b0155005e00b81e501a2119401e401d800e180c31f86fb01fe1ac200bc01f00fe001c3128053101e00a430780d103fa204c3d88017101604042038808802f007c03f87570052183c0fe87b101a200743fb822b1026078c003862500a6203c025825701222034222801700d6205200bc01f012220342228087083e183c0fe87b104561bac08380070c4a014c2f285e309560fd40388111006e0cfc2e3825516f208bc00b803f0b16161c14885090a5604dc10783ad031a062c263404b82fe012c034401d8f621d5c2348549003901fe014802d0c1d00a60148051805a1192014c01f000e203c34080e90052136c2c6801f03a22022014c01f0d02001c4078625006a09b406180d103c6100401481fd04f500a65aa800700fe014413d401f8052007c0f28007040607f404680a90bea18cc30c80e104720c44315862d080e02c2054c08d057e007c0fe82030052079412f80e50152038c25080cd033a14f2054c0e5011a0afc00f81fd040600a40f2825f000e0604130853f09ba033425080c901520c441fd80ea81530354335408d803e080c05481fd0f86209c0548029000e18bc41c801f03ca1a4410c853f09ba041429d852104721bec203806d038a04cc1ce4029803e07940548007040607f414c88390f8618bc0728b1b0a7e14d405d83e3005220ec25584690ffa209c1f5882f083e088c2238831068a000404640298532080c41c80070c5e1134014882681770a64034401f8c1e097c07d8421007a128407880a9000e2e3407b818701ca2c6c29b852b01961a4400f881f00860bc43b5401f81ca0f8c01a828d018602ec41d84ab003e088c3fe843b044e0a22065c2bf01950416352869081f702a406883a9107103de1d4862e81e3107420f80cb057e0c5a065c3a900d102a620780a904be079413f803c815302a403d82ba815302a41c2825f007a0ac404140a98152001c25380c917260e1412f80f7070603c40f98b6f0cd6))) (q (q (ReplayFast.packedGroup 5 0x44003807d00ee19dc06f803300e6017c5e24011802e0a6400b801f006200bc03e801106ee00fc1b0802d002e007c018802f008a2c22016c017003e00c407e8017007e01f40088361000e037c00f8031005e0ddc06e8495040200d403a802d043a0dc201ac03f006a001a019c01700fa1b6a00fc01700fa097c00f8045053205ec023401f862a005a003c017000e00bc018801f00fa032c03f829901a203bc066400783ce001c06e801f002e01f4065803b006201fc0f3803108e6037400f83b1000e005c03e80cb0066114c208403b876203f40f2804708b2115c15c86f8800f001c01d80dc800f079c06e801f0762001c06e801f002e01f406583d301fa07941f685af0b5a17142cd844f0d96100c066403d87222c2201dc01700fa032c00f80a907aa0a6402980c3075e167c2d6859b0ab20332003c03101ba005c03e80cb004a001c0668377006700c400f801700fa032c24b803b03cd009614c8017802e009439940178066009400b804101522dd42c98541007a00c402e874e807b009435480170152039c019806301ba0ec42ba803d01020132020c351002d00f60198025002e02a402786a880670084012c00f0ef6009400f8037002a005c24f801f01ce0c0c2c5858d0a4a171426d805500ae03142ca803d082e07c408b8430804b0f5c012833b00661b740598091068100ce012833b08d9009600b802504a2032c05380dd06320ec40f34025802e0f540128251089a1b0a012c01707aa0e2c2c685930b3a1504133803103ce1be43bd4017801e005c3cc80630049005e04187df0e6e00cc0f2801701760f7c02083c504f2157c2d587ab0ce2144c08a808f0a1611fc154402581ba1cdc00b80830fbe0f5401981e501761b540f086f90b5603d403d852b167612042c88b8d02de05a40c380db010e02143d5838d004a19c405687d6810b08cc3ec4083806602060f2854480671b5439b800f002e0f5c019820901ba005c24e83b104021e8437c85af0b8a0b4a019c03301761b5400d87c280ff0a64003407d872211b2036c3b500450066036801880f301dc1ea800080ef003c038c0010e0201e41048841076201dc3e4807110760a6434b804704861dc203cc07101fa20ea03bc07109a220ea038c385000501be102815c80d702341d8806a8047028400a40018002008a009c00100250056000801480cf000405e402180020082032c00100cd017e00082ae80b700040a440518002028a025c001012901260008084808b00042b540438002026201fc0010ce500f600087a2805b00043d6401f800201fa00cc0010095005e00087da802300043f1400f800205da002c5d10402) (ReplayFast.packedGroup 4 0xb40078017002a134400380430026252c0cd801b0031005e001829900120164011801d003600b40018009004a001c0fb8017062201f43c083f90b961374352402580de003a011c00f005a000c00484d100fa02ac00bc017000d0076001800f00fa002436084d1000e00740168016803b0a64004805880170814007400980c200c4004801d00f1002601280010012001c00583b1020e2a2a005c00b003b01f4001400b8012007400380250002127403b8245080a002c37a87c70b5e0cac2d6400b811a008c0a6813b006e00ac005401d804a1084007802309fe06d42f64009801e008c004814d09a201a2004c00903ca00c400080250842008c00780fd0a8a01e409186fb00b6007418c833b16a500c60128159005b10840364009801e05ac0a18009040a05b40d28006804b003c03180230996009a011c49102a1007e0d881c9000d005e1238046802300bc03e80070722004400d8023004e0df404f4011805e01f40038071048e09640248046800f00440098017003e00c401780dd00221efc1d7800700fa1b3c00d82990cda014408740118022005c00f8031005e00b41bb807d008a01945864011805a00cc00b801f006200bc06e8011075e0ddc012863b06c200f2019c017003e00c401780dd00220ebc1bb80070036252a016c025002e)) (q (ReplayFast.packedGroup 2 0x24000824700b1001e0098007001a071a005c00b000d004e0d4800d803e003c0128007037600a42ee81a3028207040ad8063002600345a08a968023082400940018002011c014804b002201aa009c01300060a6401c8013004e000c14c807d0012005404b805900ce022200ac0090041004e001829900fa) (q (ReplayFast.packedGroup 1 0x3a000c00f0016000c000800f001606840388005040208241e080f2800b001c03c824514d1000e0d0800503490006001800f001601f4038802f0342) (ReplayFast.packedGroup 0 0xf80010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16712 : (runProg 6 (evenMask 217) (s16712,get4 s16712 0) p16712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u104 (R u98 Z1855 98) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u114 := (R (R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102) u106 106)
  have u66 := (R (R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102) u106 106)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have good : Claims4 f s16712 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5670 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u76 Z1426 76),(R (R (R Z7125 u74 74) u94 94) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u49 Z2932 49),(R Z4773 u84 84)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z6140 u74 74),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z7280 u82 82) u116 116),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,(R u127 Z3249 127),(R Z5138 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6756 u68 68) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2211 u44 44),(R Z7838 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3496,(R (R Z5276 u84 84) u100 100)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6923 u70 70),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3735,(R Z5407 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R Z5766 u100 100),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨Z1499,(R (R Z7169 u74 74) u122 122),Z1499,Z1499⟩,Z3071,Z4824⟩,⟨⟨Z690,Z6246,Z690,Z690⟩,⟨(R u38 Z1933 38),(R Z7392 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3271 63),Z5186⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R (R Z6827 u68 68) u118 118),(R (R (R Z969 u67 67) u81 81) u115 115),(R (R (R Z969 u67 67) u81 81) u115 115)⟩,Z2317,Z3566,(R Z5312 u84 84)⟩,⟨⟨Z1288,(R (R (R Z6989 u70 70) u94 94) u116 116),Z1288,Z1288⟩,(R u49 Z2597 49),Z3794,Z5517⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5788 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,(R Z7196 u82 82),Z1516,Z1516⟩,(R u63 Z3127 63),(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u15 Z731 15),(R Z6692 u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2065 104),(R (R Z7642 u94 94) u122 122),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3320,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z6873 u68 68) u122 122),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,Z2351,Z3619,(R (R Z5342 u86 86) u100 100)⟩,⟨⟨Z1308,(R (R (R Z7034 u70 70) u116 116) u118 118),Z1308,Z1308⟩,(R u49 Z2705 49),Z3854,(R Z5546 u100 100)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6026 u68 68) u122 122),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1627 u24 24),(R (R Z7239 u82 82) u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3201,(R Z5084 u86 86)⟩,⟨⟨(R u15 Z761 15),(R (R Z6732 u68 68) u74 74),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2108,(R (R (R Z7732 u94 94) u118 118) u122 122),Z2108,Z2108⟩,Z3412,(R Z5244 u84 84)⟩,⟨⟨(R Z1102 u24 24),(R (R Z6897 u70 70) u74 74),(R Z1102 u24 24),(R Z1102 u24 24)⟩,Z2367,Z3680,(R Z5369 u86 86)⟩,⟨⟨Z1392,(R (R Z7080 u74 74) u118 118),Z1392,Z1392⟩,(R u63 Z2826 63),Z3886,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5710 u100 100) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u76 Z1439 76),(R Z7141 u74 74),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2984,(R Z4782 u84 84)⟩,⟨⟨(R u15 Z621 15),(R (R Z6159 u74 74) u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R Z7289 u82 82) u122 122),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,(R u127 Z3253 127),(R Z5149 u100 100)⟩,⟨⟨(R Z885 u2 2),(R (R (R Z6763 u68 68) u82 82) u122 122),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u108 Z2218 108),(R (R Z7850 u116 116) u122 122),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3510,(R (R Z5295 u84 84) u106 106)⟩,⟨⟨Z1236,(R Z6937 u70 70),Z1236,Z1236⟩,(R (R Z2476 u40 40) u44 44),Z3759,(R Z5412 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5771 u100 100) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,(R Z7173 u82 82),Z1504,Z1504⟩,(R Z3092 u44 44),Z4858⟩,⟨⟨Z695,(R Z6282 u116 116),Z695,Z695⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z7459 u118 118),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u127 Z3291 127),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z978,(R (R Z6835 u68 68) u94 94),Z978,Z978⟩,Z2327,Z3579,(R Z5323 u86 86)⟩,⟨⟨Z1296,(R (R Z7006 u70 70) u116 116),Z1296,Z1296⟩,Z2653,Z3823,(R Z5522 u100 100)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5847 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1520,(R Z7218 u82 82),Z1520,Z1520⟩,(R u127 Z3154 127),(R Z5071 u84 84)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z6714 u68 68) u70 70) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7666 u122 122),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3328,(R Z5224 u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z6881 u68 68) u116 116) u118 118),(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,Z2355,Z3647,(R Z5351 u86 86)⟩,⟨⟨(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),(R (R Z7040 u74 74) u82 82),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122)⟩,(R u49 Z2717 49),Z3862,(R Z5550 u100 100)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6072 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),(R (R (R Z7246 u82 82) u94 94) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),Z5104⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6737 u68 68) u74 74) u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R Z7792 u118 118),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121)⟩,Z3420,(R Z5256 u84 84)⟩,⟨⟨(R u88 Z1156 88),(R (R Z6901 u70 70) u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2384,Z3686,(R (R Z5374 u86 86) u100 100)⟩,⟨⟨Z1396,(R Z7103 u74 74),Z1396,Z1396⟩,Z2860,(R Z4573 u100 100),Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z5714 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1471,(R Z7146 u74 74),Z1471,Z1471⟩,(R Z2990 u50 50),(R Z4796 u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z6163 u74 74) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1879 38),(R Z7304 u116 116),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z3263 127),(R Z5153 u100 100)⟩,⟨⟨Z917,(R (R Z6776 u68 68) u116 116),Z917,Z917⟩,(R u108 (R u76 Z2275 76) 108),Z3534,(R Z5303 u84 84)⟩,⟨⟨Z1260,(R (R Z6971 u70 70) u94 94),Z1260,Z1260⟩,(R u108 (R u104 Z2491 104) 108),Z3763,(R Z5416 u86 86)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z5779 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1508,(R Z7180 u82 82),Z1508,Z1508⟩,(R Z3096 u44 44),(R Z4865 u100 100)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6588,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z2002 u40 40),(R (R Z7587 u94 94) u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3295 127),(R (R (R Z5198 u84 84) u86 86) u100 100)⟩,⟨⟨Z985,(R Z6848 u68 68),Z985,Z985⟩,Z2341,Z3601,(R Z5332 u86 86)⟩,⟨⟨Z1300,(R (R Z7013 u70 70) u116 116),Z1300,Z1300⟩,Z2665,Z3829,(R Z5532 u100 100)⟩⟩,⟨⟨⟨Z364,Z5860,Z364,Z364⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7226 u82 82) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3190,(R Z5075 u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6720 u68 68) u70 70) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R Z7706 u94 94),Z2084,Z2084⟩,Z3359,(R Z5229 u84 84)⟩,⟨⟨Z1084,(R (R Z6885 u70 70) u74 74),Z1084,Z1084⟩,(R u38 Z2359 38),Z3654,(R Z5359 u86 86)⟩,⟨⟨Z1366,(R (R Z7045 u74 74) u82 82),Z1366,Z1366⟩,Z2762,Z3868,(R Z5569 u106 106)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u12 12),(R (R Z6104 u74 74) u82 82),(R (R Z481 u2 2) u12 12),(R (R Z481 u2 2) u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7262 u82 82) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3232 63),Z5111⟩,⟨⟨(R u79 Z788 79),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2146,(R (R Z7796 u118 118) u122 122),Z2146,Z2146⟩,Z3458,(R Z5266 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R (R Z6908 u70 70) u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R Z2399 u102 102) u106 106),Z3703,(R (R Z5381 u86 86) u100 100)⟩,⟨⟨Z1403,(R (R Z7107 u74 74) u94 94),Z1403,Z1403⟩,(R (R Z2884 u24 24) u40 40),Z4754,(R Z5635 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z148,Z5749,Z148,Z148⟩,⟨Z1493,(R (R Z7151 u74 74) u122 122),Z1493,Z1493⟩,(R u63 Z3037 63),(R Z4816 u100 100)⟩,⟨⟨Z676,(R (R Z6230 u82 82) u122 122),Z676,Z676⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),(R Z7368 u118 118),(R (R (R Z1919 u69 69) u97 97) u102 102),(R (R (R Z1919 u69 69) u97 97) u102 102)⟩,(R u63 Z3267 63),(R Z5173 u106 106)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z6821 u68 68),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2295,Z3543,(R Z5308 u84 84)⟩,⟨⟨(R (R Z1283 u81 81) u121 121),(R (R Z6979 u70 70) u116 116),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,(R u49 Z2518 49),Z3771,Z5427⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5784 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1512,(R (R Z7187 u82 82) u122 122),Z1512,Z1512⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z6620 u116 116),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u104 Z2009 104),(R Z7621 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3300 127),(R (R Z5203 u84 84) u86 86)⟩,⟨⟨(R Z996 u24 24),(R (R Z6861 u68 68) u118 118),(R Z996 u24 24),(R Z996 u24 24)⟩,Z2347,Z3615,(R Z5337 u86 86)⟩,⟨⟨Z1304,(R (R Z7025 u70 70) u118 118),Z1304,Z1304⟩,(R Z2670 u50 50),Z3842,Z5539⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5960 u68 68) u74 74),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7234 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3197,(R Z5080 u86 86)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2090,(R (R Z7721 u94 94) u118 118),Z2090,Z2090⟩,Z3394,(R Z5233 u84 84)⟩,⟨⟨Z1094,(R (R (R Z6890 u70 70) u74 74) u94 94),Z1094,Z1094⟩,(R u38 Z2363 38),Z3671,(R Z5365 u86 86)⟩,⟨⟨Z1375,(R (R (R Z7052 u74 74) u82 82) u122 122),Z1375,Z1375⟩,(R u38 Z2773 38),Z3878,Z5579⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z6135 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z7268 u82 82),Z1788,Z1788⟩,(R u63 Z3238 63),(R Z5117 u100 100)⟩,⟨⟨(R u79 Z792 79),(R (R Z6749 u68 68) u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2189,(R Z7807 u122 122),Z2189,Z2189⟩,Z3489,(R (R Z5272 u84 84) u100 100)⟩,⟨⟨(R u88 Z1217 88),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3715,(R (R Z5400 u86 86) u106 106)⟩,⟨⟨Z1412,(R (R Z7116 u74 74) u118 118),Z1412,Z1412⟩,(R u49 Z2920 49),Z4766,Z5660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5671 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z1430 76),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2977,(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z6156 u74 74),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R Z7281 u82 82) u118 118),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,(R u127 Z3250 127),Z5144⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6760 u68 68) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2212 u44 44),(R (R Z7840 u116 116) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3498,(R Z5290 u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6928 u70 70),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3739,(R Z5408 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u12 12),(R Z5767 u100 100),(R (R Z167 u2 2) u12 12),(R (R Z167 u2 2) u12 12)⟩,⟨Z1501,(R (R (R Z7170 u74 74) u116 116) u118 118),Z1501,Z1501⟩,Z3073,Z4825⟩,⟨⟨Z691,(R Z6250 u94 94),Z691,Z691⟩,⟨(R u38 Z1934 38),(R (R Z7395 u116 116) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 Z3272 63),Z5189⟩,⟨⟨Z972,(R (R Z6828 u68 68) u122 122),Z972,Z972⟩,Z2318,Z3572,(R Z5313 u86 86)⟩,⟨⟨Z1293,(R (R (R Z6990 u70 70) u94 94) u118 118),Z1293,Z1293⟩,(R u49 Z2598 49),Z3799,Z5518⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5840 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1517,(R (R Z7199 u82 82) u116 116),Z1517,Z1517⟩,(R u63 Z3128 63),(R Z5068 u84 84)⟩,⟨⟨(R u15 Z732 15),(R (R Z6704 u116 116) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2066 104),(R Z7659 u122 122),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3324,(R (R Z5212 u84 84) u100 100)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z6878 u68 68) u116 116),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2352,Z3620,(R Z5348 u86 86)⟩,⟨⟨Z1310,(R (R (R Z7035 u70 70) u116 116) u122 122),Z1310,Z1310⟩,(R u49 Z2706 49),Z3858,(R Z5547 u100 100)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6027 u68 68) u122 122),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1628 u24 24),(R (R Z7242 u82 82) u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3202,(R Z5085 u86 86)⟩,⟨⟨(R u15 Z762 15),(R (R Z6733 u68 68) u74 74),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2109,Z7770,Z2109,Z2109⟩,Z3413,(R Z5245 u84 84)⟩,⟨⟨Z1129,(R (R (R Z6898 u70 70) u74 74) u116 116),Z1129,Z1129⟩,(R u38 Z2368 38),Z3682,(R Z5370 u86 86)⟩,⟨⟨Z1393,(R (R Z7096 u74 74) u94 94),Z1393,Z1393⟩,(R u127 Z2840 127),(R Z4513 u100 100),Z5585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z5711 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1442 u84 84),(R (R Z7142 u74 74) u116 116),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R Z2986 u50 50),(R Z4785 u86 86)⟩,⟨⟨(R u15 Z622 15),(R (R Z6160 u74 74) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R (R (R Z7290 u82 82) u116 116) u118 118),Z1871,Z1871⟩,(R u127 Z3255 127),(R (R Z5150 u100 100) u106 106)⟩,⟨⟨(R (R Z887 u2 2) u50 50),(R Z6767 u68 68),(R (R Z887 u2 2) u50 50),(R (R Z887 u2 2) u50 50)⟩,⟨(R u108 Z2223 108),(R (R Z7851 u118 118) u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3517,(R (R Z5296 u84 84) u106 106)⟩,⟨⟨Z1241,(R (R Z6944 u70 70) u118 118),Z1241,Z1241⟩,(R Z2477 u44 44),Z3760,(R Z5413 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5772 u100 100) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1505,(R Z7175 u82 82),Z1505,Z1505⟩,Z3093,(R (R Z4861 u100 100) u106 106)⟩,⟨⟨Z696,(R Z6286 u118 118),Z696,Z696⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R Z7476 u116 116),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,(R u127 Z3292 127),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z979,(R (R (R Z6836 u68 68) u94 94) u116 116),Z979,Z979⟩,Z2329,Z3589,(R Z5327 u86 86)⟩,⟨⟨Z1297,(R (R Z7007 u70 70) u118 118),Z1297,Z1297⟩,Z2655,Z3826,Z5528⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5849 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1525,(R Z7219 u82 82),Z1525,Z1525⟩,(R u127 Z3166 127),(R Z5072 u84 84)⟩,⟨⟨(R u79 Z743 79),(R (R Z6715 u68 68) u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7682 u116 116),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3351,(R (R Z5225 u84 84) u100 100)⟩,⟨⟨Z1081,(R (R (R Z6882 u68 68) u116 116) u122 122),Z1081,Z1081⟩,(R u38 Z2356 38),Z3649,(R Z5352 u86 86)⟩,⟨⟨Z1341,(R (R Z7041 u74 74) u82 82),Z1341,Z1341⟩,(R u49 Z2719 49),Z3863,Z5564⟩⟩,⟨⟨⟨Z469,(R Z6088 u70 70),Z469,Z469⟩,⟨(R Z1655 u94 94),(R (R (R Z7247 u82 82) u94 94) u122 122),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z3227 u94 94) u118 118),(R Z5105 u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z6739 u68 68) u74 74),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7793 u122 122),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3452,(R (R Z5258 u84 84) u100 100)⟩,⟨⟨(R u88 Z1158 88),(R (R Z6902 u70 70) u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2390,Z3688,(R (R Z5378 u86 86) u100 100)⟩,⟨⟨Z1398,(R (R Z7104 u74 74) u116 116),Z1398,Z1398⟩,Z2870,(R Z4575 u100 100),(R Z5614 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z5715 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1490,(R Z7148 u74 74),Z1490,Z1490⟩,Z3018,(R Z4797 u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z6164 u74 74) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1880 38),(R Z7340 u116 116),(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z3264,(R Z5154 u100 100)⟩,⟨⟨Z922,(R (R Z6777 u68 68) u118 118),Z922,Z922⟩,(R u108 (R u76 Z2278 76) 108),Z3536,(R Z5304 u84 84)⟩,⟨⟨Z1261,(R Z6974 u70 70),Z1261,Z1261⟩,(R u108 (R u104 Z2497 104) 108),Z3764,(R Z5417 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z5780 u100 100),Z261,Z261⟩,⟨Z1509,(R Z7184 u82 82),Z1509,Z1509⟩,(R Z3097 u44 44),(R Z4866 u100 100)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z6598 u122 122),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u104 Z2004 104),(R Z7604 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3297 127),(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z986,(R (R Z6854 u68 68) u118 118),Z986,Z986⟩,Z2343,Z3602,(R (R Z5333 u86 86) u106 106)⟩,⟨⟨Z1301,(R (R Z7015 u70 70) u122 122),Z1301,Z1301⟩,Z2666,Z3830,Z5534⟩⟩,⟨⟨⟨(R Z374 u24 24),Z5869,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7227 u82 82) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3194,(R Z5076 u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z6722 u68 68) u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2086,(R (R Z7709 u94 94) u116 116),Z2086,Z2086⟩,Z3378,(R Z5230 u84 84)⟩,⟨⟨Z1085,(R (R Z6886 u70 70) u74 74),Z1085,Z1085⟩,Z2360,Z3656,(R Z5360 u86 86)⟩,⟨⟨Z1367,(R (R Z7049 u74 74) u82 82),Z1367,Z1367⟩,(R u38 Z2767 38),Z3873,(R Z5571 u106 106)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u12 12),(R Z6106 u74 74),(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,⟨Z1765,(R (R Z7263 u82 82) u118 118),Z1765,Z1765⟩,(R u63 Z3233 63),Z5112⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2155,Z7804,Z2155,Z2155⟩,Z3465,(R Z5267 u84 84)⟩,⟨⟨Z1167,(R (R Z6911 u70 70) u82 82),Z1167,Z1167⟩,(R (R Z2400 u102 102) u106 106),Z3704,(R Z5393 u86 86)⟩,⟨⟨Z1405,(R Z7109 u74 74),Z1405,Z1405⟩,(R (R Z2885 u24 24) u40 40),Z4757,Z5640⟩⟩⟩,⟨⟨⟨⟨Z160,Z5750,Z160,Z160⟩,⟨(R Z1495 u94 94),(R (R Z7161 u74 74) u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z3050 127),(R Z4819 u106 106)⟩,⟨⟨Z682,(R (R Z6232 u82 82) u122 122),Z682,Z682⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),(R Z7369 u122 122),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u117 117)⟩,(R u63 Z3268 63),(R Z5174 u106 106)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z6823 u68 68),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,Z2300,Z3553,(R Z5309 u84 84)⟩,⟨⟨(R (R (R Z1285 u73 73) u81 81) u121 121),(R (R Z6980 u70 70) u118 118),(R (R (R Z1285 u73 73) u81 81) u121 121),(R (R (R Z1285 u73 73) u81 81) u121 121)⟩,(R (R u49 Z2524 49) u50 50),Z3773,Z5429⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5785 u100 100),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1513,(R Z7190 u82 82),Z1513,Z1513⟩,Z3124,(R Z5059 u84 84)⟩,⟨⟨(R u15 Z726 15),(R Z6624 u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2010 104),(R (R Z7631 u116 116) u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3316,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨Z1023,(R (R Z6862 u68 68) u122 122),Z1023,Z1023⟩,Z2348,Z3616,(R Z5338 u86 86)⟩,⟨⟨Z1305,(R (R Z7026 u70 70) u122 122),Z1305,Z1305⟩,(R Z2671 u50 50),Z3847,Z5540⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R Z5966 u68 68),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7235 u82 82) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3198,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2104,(R (R Z7727 u94 94) u116 116),Z2104,Z2104⟩,Z3395,(R Z5234 u84 84)⟩,⟨⟨Z1095,(R (R Z6892 u70 70) u74 74),Z1095,Z1095⟩,Z2364,Z3672,(R (R Z5366 u86 86) u106 106)⟩,⟨⟨Z1382,(R (R Z7065 u74 74) u116 116),Z1382,Z1382⟩,(R Z2775 u50 50),Z3879,Z5581⟩⟩,⟨⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6137 u74 74),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1789,(R (R Z7269 u82 82) u116 116),Z1789,Z1789⟩,(R u63 Z3241 63),Z5123⟩,⟨⟨(R u79 Z793 79),(R (R Z6751 u68 68) u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2203,(R Z7812 u116 116),Z2203,Z2203⟩,Z3491,(R (R Z5273 u84 84) u100 100)⟩,⟨⟨(R u88 Z1218 88),(R (R (R Z6916 u70 70) u82 82) u122 122),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3719,(R (R Z5401 u86 86) u106 106)⟩,⟨⟨Z1421,(R (R Z7117 u74 74) u122 122),Z1421,Z1421⟩,(R u49 Z2921 49),Z4767,(R Z5664 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5690 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z1432 76),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2978,(R Z4780 u84 84)⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),(R (R Z6157 u74 74) u116 116),(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7287 u82 82) u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u127 Z3251 127),Z5145⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2214 u44 44),(R (R Z7842 u118 118) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3505,(R (R Z5293 u84 84) u106 106)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z6929 u70 70) u116 116),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2454,Z3756,(R Z5409 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5769 u100 100) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1502,(R (R (R Z7171 u74 74) u116 116) u122 122),Z1502,Z1502⟩,Z3082,(R Z4849 u100 100)⟩,⟨⟨Z693,Z6258,Z693,Z693⟩,⟨(R u38 Z1944 38),(R (R Z7441 u94 94) u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3273 63),Z5190⟩,⟨⟨Z973,(R (R Z6831 u68 68) u94 94),Z973,Z973⟩,Z2319,Z3575,(R Z5316 u86 86)⟩,⟨⟨Z1294,(R (R (R Z6991 u70 70) u94 94) u122 122),Z1294,Z1294⟩,(R u49 Z2610 49),Z3800,Z5519⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5844 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1518,(R (R Z7200 u82 82) u118 118),Z1518,Z1518⟩,(R u63 Z3140 63),(R Z5069 u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z6708 u116 116) u122 122),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2076 104),Z7663,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3325,(R Z5220 u84 84)⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R Z6879 u68 68) u118 118),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,(R u38 Z2353 38),Z3642,(R Z5349 u86 86)⟩,⟨⟨Z1314,(R (R (R Z7036 u70 70) u118 118) u122 122),Z1314,Z1314⟩,(R u49 Z2707 49),Z3860,(R Z5548 u100 100)⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z6028 u68 68) u122 122),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1629,(R (R Z7244 u82 82) u94 94),Z1629,Z1629⟩,Z3203,(R Z5086 u86 86)⟩,⟨⟨(R u15 Z766 15),(R (R Z6735 u68 68) u74 74),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z2131 u73 73) u97 97) u106 106),(R Z7775 u122 122),(R (R (R Z2131 u73 73) u97 97) u106 106),(R (R (R Z2131 u73 73) u97 97) u106 106)⟩,Z3417,(R (R Z5248 u84 84) u100 100)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z6899 u70 70) u74 74) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2377,Z3683,(R Z5371 u86 86)⟩,⟨⟨Z1394,(R Z7098 u74 74),Z1394,Z1394⟩,(R u127 Z2852 127),(R Z4515 u100 100),Z5586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5712 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1447,(R (R Z7143 u74 74) u118 118),Z1447,Z1447⟩,(R Z2987 u50 50),(R Z4788 u86 86)⟩,⟨⟨(R u15 Z634 15),(R (R Z6161 u74 74) u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1873 38),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3257 127),(R Z5151 u100 100)⟩,⟨⟨(R (R Z888 u2 2) u50 50),(R (R Z6768 u68 68) u94 94),(R (R Z888 u2 2) u50 50),(R (R Z888 u2 2) u50 50)⟩,⟨(R u108 Z2224 108),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3524,(R (R Z5297 u84 84) u106 106)⟩,⟨⟨Z1242,(R (R Z6945 u70 70) u122 122),Z1242,Z1242⟩,(R Z2478 u40 40),Z3761,(R Z5414 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5773 u100 100) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1506,(R Z7176 u82 82),Z1506,Z1506⟩,(R Z3094 u44 44),(R Z4862 u100 100)⟩,⟨⟨Z697,(R Z6290 u122 122),Z697,Z697⟩,⟨Z1977,(R (R Z7486 u116 116) u118 118),Z1977,Z1977⟩,(R u127 Z3293 127),(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z980,(R (R (R Z6837 u68 68) u94 94) u118 118),Z980,Z980⟩,Z2330,Z3591,(R Z5329 u86 86)⟩,⟨⟨Z1298,(R (R Z7008 u70 70) u122 122),Z1298,Z1298⟩,Z2656,Z3827,Z5529⟩⟩,⟨⟨⟨Z353,(R Z5850 u106 106),Z353,Z353⟩,⟨Z1526,(R (R Z7224 u82 82) u116 116),Z1526,Z1526⟩,Z3177,(R Z5073 u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z6716 u68 68) u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7683 u118 118),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z3352,(R Z5227 u84 84)⟩,⟨⟨Z1082,(R (R (R Z6883 u68 68) u118 118) u122 122),Z1082,Z1082⟩,(R u38 Z2357 38),Z3651,(R (R Z5353 u86 86) u100 100)⟩,⟨⟨Z1363,(R (R (R Z7042 u74 74) u82 82) u94 94),Z1363,Z1363⟩,(R u38 Z2756 38),Z3864,(R Z5567 u106 106)⟩⟩,⟨⟨⟨Z478,(R (R Z6096 u70 70) u118 118),Z478,Z478⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7257 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z5108 u106 106)⟩,⟨⟨(R u79 Z786 79),(R (R Z6740 u68 68) u74 74),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2142,(R (R Z7794 u116 116) u118 118),Z2142,Z2142⟩,Z3455,(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R (R Z6905 u70 70) u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R Z2395 u102 102) u106 106),Z3697,(R (R Z5379 u86 86) u100 100)⟩,⟨⟨Z1399,(R (R Z7105 u74 74) u118 118),Z1399,Z1399⟩,(R (R Z2882 u24 24) u40 40),(R Z4751 u84 84),(R Z5615 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z5716 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1491,(R (R Z7149 u74 74) u116 116),Z1491,Z1491⟩,(R u63 Z3024 63),(R Z4798 u86 86)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6170 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1897,(R (R Z7350 u94 94) u116 116),Z1897,Z1897⟩,(R u63 Z3265 63),(R Z5155 u100 100)⟩,⟨⟨Z940,(R (R Z6791 u68 68) u118 118),Z940,Z940⟩,(R u108 (R u76 Z2287 76) 108),Z3539,(R Z5305 u84 84)⟩,⟨⟨Z1262,(R Z6976 u70 70),Z1262,Z1262⟩,(R u49 Z2514 49),Z3765,Z5418⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5782 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1510,(R (R Z7185 u82 82) u116 116),Z1510,Z1510⟩,(R u108 Z3107 108),(R Z4867 u100 100)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6616,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 Z2006 104),Z7606,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3298 127),(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨Z990,(R (R Z6855 u68 68) u122 122),Z990,Z990⟩,Z2344,Z3613,(R Z5334 u86 86)⟩,⟨⟨Z1302,(R Z7023 u70 70),Z1302,Z1302⟩,Z2667,Z3831,Z5537⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z5872,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7229 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3195,(R Z5077 u86 86)⟩,⟨⟨(R u79 Z749 79),(R (R Z6723 u68 68) u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2087,(R (R Z7711 u94 94) u122 122),Z2087,Z2087⟩,Z3392,(R Z5231 u84 84)⟩,⟨⟨Z1086,(R (R Z6888 u70 70) u74 74),Z1086,Z1086⟩,Z2361,Z3660,(R Z5362 u86 86)⟩,⟨⟨Z1369,(R (R (R Z7050 u74 74) u82 82) u116 116),Z1369,Z1369⟩,Z2768,Z3874,Z5575⟩⟩,⟨⟨⟨(R Z484 u2 2),(R Z6133 u74 74),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1770,(R (R Z7264 u82 82) u122 122),Z1770,Z1770⟩,(R u63 Z3234 63),Z5113⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z6747 u68 68) u74 74) u122 122),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2159 u44 44),(R Z7805 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3467,(R (R Z5269 u84 84) u100 100)⟩,⟨⟨Z1181,(R (R Z6913 u70 70) u82 82),Z1181,Z1181⟩,(R u63 (R u15 Z2411 15) 63),Z3706,(R Z5394 u86 86)⟩,⟨⟨Z1407,(R Z7110 u74 74),Z1407,Z1407⟩,(R u104 (R u88 Z2895 88) 104),(R Z4758 u100 100),Z5650⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z5762 u100 100),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨(R Z1496 u94 94),(R (R Z7167 u74 74) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z3051 127),Z4822⟩,⟨⟨Z688,Z6234,Z688,Z688⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),(R Z7376 u122 122),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117)⟩,(R u63 Z3269 63),(R Z5175 u106 106)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R Z6825 u68 68),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,Z2312,Z3559,(R Z5310 u84 84)⟩,⟨⟨(R (R (R Z1286 u73 73) u81 81) u121 121),(R (R Z6986 u70 70) u94 94),(R (R (R Z1286 u73 73) u81 81) u121 121),(R (R (R Z1286 u73 73) u81 81) u121 121)⟩,(R u49 Z2595 49),Z3774,Z5509⟩⟩,⟨⟨⟨Z300,(R Z5786 u100 100),Z300,Z300⟩,⟨Z1514,(R (R Z7191 u82 82) u94 94),Z1514,Z1514⟩,(R u63 Z3125 63),(R Z5062 u84 84)⟩,⟨⟨(R u15 Z727 15),Z6660,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2029,(R Z7639 u94 94),Z2029,Z2029⟩,Z3317,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨Z1025,(R Z6870 u68 68),Z1025,Z1025⟩,Z2349,Z3617,(R Z5339 u86 86)⟩,⟨⟨Z1306,(R (R Z7031 u70 70) u116 116),Z1306,Z1306⟩,(R Z2673 u50 50),Z3848,Z5541⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R Z6016 u68 68),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7236 u82 82) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3199,(R Z5082 u86 86)⟩,⟨⟨Z758,(R (R (R Z6730 u68 68) u70 70) u122 122),Z758,Z758⟩,⟨Z2105,(R (R (R Z7730 u94 94) u116 116) u118 118),Z2105,Z2105⟩,Z3397,(R Z5236 u84 84)⟩,⟨⟨Z1096,(R (R Z6893 u70 70) u74 74),Z1096,Z1096⟩,(R u38 Z2365 38),Z3675,(R Z5367 u86 86)⟩,⟨⟨Z1388,(R (R Z7066 u74 74) u118 118),Z1388,Z1388⟩,(R u63 Z2814 63),Z3881,Z5582⟩⟩,⟨⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6138 u74 74),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1791,(R (R Z7270 u82 82) u118 118),Z1791,Z1791⟩,(R u63 Z3247 63),(R Z5128 u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R Z6752 u68 68) u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2204,(R (R Z7815 u116 116) u118 118),Z2204,Z2204⟩,Z3493,(R (R Z5274 u84 84) u100 100)⟩,⟨⟨(R u88 Z1228 88),(R Z6917 u70 70),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3722,(R (R Z5402 u86 86) u106 106)⟩,⟨⟨(R u76 Z1423 76),(R (R Z7119 u74 74) u94 94),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u49 Z2926 49),(R (R Z4768 u84 84) u86 86),(R Z5668 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5709 u100 100),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u76 Z1436 76),(R Z7137 u74 74),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2981,(R Z4781 u84 84)⟩,⟨⟨Z618,(R (R Z6158 u74 74) u116 116),Z618,Z618⟩,⟨Z1828,(R (R Z7288 u82 82) u118 118),Z1828,Z1828⟩,(R u127 Z3252 127),Z5147⟩,⟨⟨Z875,(R (R (R Z6762 u68 68) u82 82) u118 118),Z875,Z875⟩,⟨(R u108 Z2217 108),(R (R Z7849 u116 116) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3506,(R (R Z5294 u84 84) u106 106)⟩,⟨⟨Z1235,(R (R Z6935 u70 70) u94 94),Z1235,Z1235⟩,(R (R Z2475 u40 40) u44 44),Z3758,(R Z5411 u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5770 u100 100) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1503,(R (R (R Z7172 u74 74) u118 118) u122 122),Z1503,Z1503⟩,Z3086,Z4855⟩,⟨⟨Z694,Z6270,Z694,Z694⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R Z7442 u94 94) u118 118),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,(R u63 Z3274 63),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z974,(R (R Z6833 u68 68) u94 94),Z974,Z974⟩,Z2326,Z3578,(R (R Z5317 u86 86) u100 100)⟩,⟨⟨Z1295,(R Z7005 u70 70),Z1295,Z1295⟩,Z2652,Z3813,Z5521⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5846 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1519,(R (R Z7216 u82 82) u94 94),Z1519,Z1519⟩,(R u127 Z3153 127),(R Z5070 u84 84)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6713 u68 68) u70 70) u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7665 u118 118),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3327,(R Z5222 u84 84)⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R Z6880 u68 68) u122 122),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,Z2354,Z3644,(R Z5350 u86 86)⟩,⟨⟨(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),(R (R Z7037 u74 74) u82 82),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122)⟩,(R u49 Z2712 49),Z3861,(R Z5549 u100 100)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z6032 u70 70) u74 74),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1630 u24 24),(R (R (R Z7245 u82 82) u94 94) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z3224 u118 118) u122 122),(R Z5087 u86 86)⟩,⟨⟨(R u15 Z767 15),(R (R Z6736 u68 68) u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R Z7784 u116 116),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121)⟩,Z3418,(R Z5255 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z6900 u70 70) u74 74) u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2378,Z3684,(R Z5372 u86 86)⟩,⟨⟨Z1395,(R Z7099 u74 74),Z1395,Z1395⟩,Z2859,(R (R Z4561 u100 100) u106 106),(R Z5598 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5713 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1470,(R (R Z7144 u74 74) u122 122),Z1470,Z1470⟩,(R Z2989 u50 50),(R Z4795 u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R Z6162 u74 74) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1874 38),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3259 127),(R Z5152 u100 100)⟩,⟨⟨(R (R Z889 u2 2) u50 50),(R Z6775 u68 68),(R (R Z889 u2 2) u50 50),(R (R Z889 u2 2) u50 50)⟩,Z2241,Z3533,(R Z5300 u84 84)⟩,⟨⟨Z1259,(R (R Z6970 u70 70) u122 122),Z1259,Z1259⟩,(R (R Z2479 u40 40) u44 44),Z3762,(R Z5415 u86 86)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z5775 u100 100),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1507,(R (R Z7177 u82 82) u94 94),Z1507,Z1507⟩,(R Z3095 u44 44),(R Z4864 u100 100)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z6520 u94 94),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R Z2001 u40 40),(R (R Z7487 u116 116) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3294 127),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z984,(R (R (R Z6838 u68 68) u94 94) u122 122),Z984,Z984⟩,Z2340,Z3595,(R (R Z5330 u86 86) u100 100)⟩,⟨⟨Z1299,(R Z7010 u70 70),Z1299,Z1299⟩,Z2664,Z3828,Z5530⟩⟩,⟨⟨⟨Z354,(R Z5851 u106 106),Z354,Z354⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7225 u82 82) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3184,(R Z5074 u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z6719 u68 68) u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z7704 u94 94) u122 122),Z2083,Z2083⟩,Z3357,(R (R Z5228 u84 84) u106 106)⟩,⟨⟨Z1083,(R (R (R Z6884 u70 70) u74 74) u82 82),Z1083,Z1083⟩,Z2358,Z3652,(R (R Z5356 u86 86) u106 106)⟩,⟨⟨Z1364,(R (R Z7044 u74 74) u82 82),Z1364,Z1364⟩,(R u38 Z2761 38),Z3866,(R Z5568 u106 106)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u12 12),(R (R Z6102 u74 74) u82 82),(R (R Z480 u2 2) u12 12),(R (R Z480 u2 2) u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7261 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),Z5110⟩,⟨⟨(R u79 Z787 79),(R (R Z6744 u68 68) u74 74),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2143,(R (R Z7795 u116 116) u122 122),Z2143,Z2143⟩,Z3456,(R Z5265 u84 84)⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2396 u102 102) u106 106),Z3699,(R (R Z5380 u86 86) u100 100)⟩,⟨⟨Z1401,(R (R Z7106 u74 74) u122 122),Z1401,Z1401⟩,(R (R Z2883 u24 24) u40 40),(R Z4752 u86 86),(R Z5616 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z147,(R Z5735 u106 106),Z147,Z147⟩,⟨Z1492,(R (R Z7150 u74 74) u118 118),Z1492,Z1492⟩,(R u63 Z3025 63),Z4815⟩,⟨⟨Z671,(R Z6220 u82 82),Z671,Z671⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z7352 u94 94) u122 122),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u63 Z3266 63),(R Z5156 u100 100)⟩,⟨⟨Z941,(R (R Z6817 u68 68) u122 122),Z941,Z941⟩,(R u108 (R (R Z2289 u100 100) u106 106) 108),Z3542,(R Z5307 u84 84)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z6978 u70 70),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R u49 Z2515 49),Z3767,(R Z5421 u100 100)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z5783 u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1511,(R (R Z7186 u82 82) u118 118),Z1511,Z1511⟩,(R u108 Z3116 108),(R Z4886 u106 106)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z6618 u116 116),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u104 Z2007 104),(R Z7611 u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3299 127),(R (R Z5202 u84 84) u86 86)⟩,⟨⟨(R Z992 u24 24),(R (R Z6860 u68 68) u116 116),(R Z992 u24 24),(R Z992 u24 24)⟩,Z2345,Z3614,(R Z5336 u86 86)⟩,⟨⟨Z1303,(R (R Z7024 u70 70) u116 116),Z1303,Z1303⟩,(R Z2669 u50 50),Z3832,Z5538⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5958 u68 68) u74 74),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7230 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3196,(R (R Z5078 u86 86) u100 100)⟩,⟨⟨(R u79 Z750 79),(R (R Z6727 u68 68) u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2089,(R (R Z7720 u94 94) u116 116),Z2089,Z2089⟩,Z3393,(R Z5232 u84 84)⟩,⟨⟨Z1093,(R (R Z6889 u70 70) u74 74),Z1093,Z1093⟩,(R u38 Z2362 38),Z3661,(R (R Z5363 u86 86) u100 100)⟩,⟨⟨Z1371,(R (R (R Z7051 u74 74) u82 82) u118 118),Z1371,Z1371⟩,(R u38 Z2769 38),Z3875,Z5577⟩⟩,⟨⟨⟨(R u15 Z524 15),(R Z6134 u74 74),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1774,(R Z7266 u82 82),Z1774,Z1774⟩,(R u63 Z3237 63),Z5114⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6748 u68 68) u82 82),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z7806 u118 118),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3488,(R (R (R Z5270 u84 84) u100 100) u106 106)⟩,⟨⟨(R u88 Z1216 88),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3710,(R (R Z5399 u86 86) u106 106)⟩,⟨⟨Z1409,(R Z7114 u74 74),Z1409,Z1409⟩,(R u104 (R u88 Z2905 88) 104),Z4765,(R Z5653 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z5764 u100 100),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R Z1497 u94 94),(R (R Z7168 u74 74) u118 118),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z3063 127),Z4823⟩,⟨⟨Z689,Z6242,Z689,Z689⟩,⟨(R u38 Z1932 38),(R Z7386 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3270 63),(R Z5177 u106 106)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R Z6826 u68 68) u116 116),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,Z2313,Z3560,(R Z5311 u84 84)⟩,⟨⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R Z6988 u70 70) u94 94),(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R (R Z1287 u73 73) u81 81) u121 121)⟩,(R u49 Z2596 49),Z3793,Z5510⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5787 u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1515,(R Z7193 u82 82),Z1515,Z1515⟩,(R u63 Z3126 63),(R (R Z5063 u84 84) u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z6664 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2064 104),(R (R Z7641 u94 94) u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3318,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1046,(R (R Z6872 u68 68) u118 118),Z1046,Z1046⟩,(R u38 Z2350 38),Z3618,(R Z5341 u86 86)⟩,⟨⟨Z1307,(R (R Z7033 u70 70) u122 122),Z1307,Z1307⟩,(R u49 Z2701 49),Z3849,(R (R Z5544 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z6025 u68 68) u122 122),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1606,(R (R Z7237 u82 82) u122 122),Z1606,Z1606⟩,Z3200,(R Z5083 u86 86)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,(R (R (R Z7731 u94 94) u116 116) u122 122),Z2107,Z2107⟩,Z3399,(R (R Z5237 u84 84) u100 100)⟩,⟨⟨(R Z1100 u24 24),(R (R Z6895 u70 70) u74 74),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u38 Z2366 38),Z3679,(R Z5368 u86 86)⟩,⟨⟨Z1390,(R (R Z7079 u74 74) u116 116),Z1390,Z1390⟩,(R u63 Z2815 63),Z3885,Z5583⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z6139 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z7271 u82 82) u122 122),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R u127 Z3248 127),Z5135⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2210 u44 44),(R (R Z7817 u118 118) u122 122),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3495,(R (R Z5275 u84 84) u100 100)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6920 u70 70),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3733,(R Z5405 u86 86)⟩,⟨⟨Z1424,(R (R Z7120 u74 74) u94 94),Z1424,Z1424⟩,(R u49 Z2929 49),(R Z4770 u84 84),(R Z5669 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16712 ok16712)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 7305793435686459179020) (lf 90117)) (node (lf 1319069) (lf 1117005970372755534) (lf 1098981670956924988) (lf 1319069)) (node (lf 47834057990151) (lf 8855446056262632734764) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 1044957720505810986) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3293515) (lf 9002857866071852417044) (lf 11476770955)) (node (lf 4094009357) (lf 9150368766067990708240) (lf 127550597431376) (lf 4094009357)) (node (lf 100949364644900102929432590) (lf 1135012667535818816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1044942878508122180) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422740499) (lf 3375485) (lf 8560181054193896308774) (lf 3422740499)) (node (lf 1548473) (lf 8264961085922410414108) (lf 1548473) (lf 1548473)) (node (lf 103367511432038939215052822) (lf 105015306608690) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 1044953867785855064) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 136347495235619) (lf 8560136028093227171896) (lf 14698111123)) (node (lf 68723570860077) (lf 981890277923356712) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 8117396129536604045320) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597579) (lf 3359007) (lf 76973062357004) (lf 1597579)) (node (lf 15302230148) (lf 1008926176385433690) (lf 972885277557784644) (lf 15302230148)) (node (lf 7047159879) (lf 9150449847353957941294) (lf 7047159879) (lf 7047159879)) (node (lf 66528037642343) (lf 882810542673657912) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940491) (lf 3424599) (lf 7748542319452104507412) (lf 9731940491)) (node (lf 131403384938639) (lf 8855364976076177129488) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 1008919572671791182) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 1004421477447696454) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1243008891726479364) (lf 878287698908119056) (lf 9002812842170206535722) (lf 1243008891726479364)) (node (lf 101717107957927) (lf 981870486714220572) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 882810539452432392) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554777) (lf 134155384815724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230805) (lf 1135001672419213347) (lf 9002902921859335503928) (lf 121506572230805)) (node (lf 12953559213) (lf 1080981565829988392) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537232) (lf 945837291984273428) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138689183988937637950) (lf 882780299124572168) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 6567806583544469602324) (lf 13221601413)) (node (lf 126456052375686) (lf 702640712344371216) (lf 9003056050843736145988) (lf 126456052375686)) (node (lf 12101532535098593280008) (lf 8855301946572114755638) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3473761) (lf 8560262109091584475156) (lf 5301985295)) (node (lf 4362444841) (lf 9150593946049359642640) (lf 4362444841) (lf 4362444841)) (node (lf 133605092909203) (lf 9298276019115222040654) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1099000918181838922) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 882798992701292586) (lf 12282159251)) (node (lf 12953526455) (lf 864785690750451752) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 990866691188293640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 7453151213295266594824) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615890572) (lf 878304194132918326) (lf 9003002001051137835064) (lf 8117414157133615890572)) (node (lf 1581247) (lf 8855220876281263800364) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 1004403883113906214) (lf 827459) (lf 827459)) (node (lf 9445859000902036996286) (lf 9002956938666584981512) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8560090972305744085012) (lf 13356032135)) (node (lf 96218878664843) (lf 6420241635954756255760) (lf 9003056051943247773766) (lf 96218878664843)) (node (lf 13624713357) (lf 8265069188806141919290) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44531361882121) (lf 3457393) (lf 8560118003799113007142) (lf 44531361882121)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 9150566962934502342742) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549875) (lf 134155384815696) (lf 16980549875) (lf 16980549875))) (node (node (lf 828750302433935496) (lf 95660598951971) (lf 8560136024794692288562) (lf 828750302433935496)) (node (lf 94905178124557991190806554) (lf 1116988373152940072) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1080971125435793466) (lf 9002902924058358759484) (lf 1269911)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 1089999768121016514) (lf 1098983323579875366) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018097) (lf 747674509326467084) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 90119) (lf 3260685) (lf 8560172032700990390284) (lf 90119)) (node (lf 1319057) (lf 123158389325908) (lf 7969885260326791331908) (lf 1319057)) (node (lf 1035945575865442498) (lf 9298239971626505338924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986798631) (lf 1004403883919212594) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476885643) (lf 3490127) (lf 7748515297854340235284) (lf 11476885643)) (node (lf 12684992683) (lf 7084387473004291375120) (lf 9002984000946279481426) (lf 12684992683)) (node (lf 1071978770998051014) (lf 9150548936441364922432) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 107759388057668) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3506557) (lf 91266713518118) (lf 10134659219)) (node (lf 16443187349) (lf 8264979100320919928860) (lf 16443187349) (lf 16443187349)) (node (lf 119311441649815) (lf 122610042732607) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1098997069152944216) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 878297596391964716) (lf 882806687403638840) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1135012667535654952) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 846758098034458644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606779068) (lf 7231970428395444469768) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1044912086612508684) (lf 872488965)) (node (lf 56628540203047) (lf 1135026965952036954) (lf 1098986069003206724) (lf 56628540203047)) (node (lf 7047094341) (lf 8265105211006091182126) (lf 7047094341) (lf 7047094341)) (node (lf 66528037642281) (lf 122607895183416) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 3391835) (lf 9002920916466635718676) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 1008885487811330064) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 8265105228598277226574) (lf 1728595) (lf 1728595)) (node (lf 17181843694) (lf 1044957722384859206) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537312403) (lf 878297594512916496) (lf 7969822195638356869162) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8043744272225569259548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 891787499385962504) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 7231754255613330292744) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682645) (lf 878304193596047406) (lf 1044936275599687736) (lf 121506840682645)) (node (lf 139101174472877) (lf 1080987063388209192) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471083827036192) (lf 1004421474092253204) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105567) (lf 882780301003620360) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3326259) (lf 765693305882492948) (lf 1105927)) (node (lf 7046766631) (lf 774698303698042896) (lf 945864778902536262) (lf 7046766631)) (node (lf 12175328519692063694914) (lf 8265069186607118663734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 103360469008444) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3162467) (lf 9003001981259928535060) (lf 13892722831)) (node (lf 7583834157) (lf 9298275985030361579536) (lf 7583834157) (lf 7583834157)) (node (lf 1089990970752647314) (lf 1117010363385823316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 122610042732624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 9002902914162754109482) (lf 14429905047)) (node (lf 16711688377) (lf 981879282806915112) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439131) (lf 1044957718224109576) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 666607518889443336) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 963877534855512118) (lf 7305793462074738245692) (lf 778273)) (node (lf 1581121) (lf 819749695819005996) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 1004411579695415334) (lf 876611) (lf 876611)) (node (lf 8658067553) (lf 9003056017858387312648) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 828743700665794580) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 774698306382430224) (lf 111057922818122) (lf 102816082649227)) (node (lf 120959836651660) (lf 8265123232001670463546) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788191944845590572) (lf 1004413780731969604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79724190736521) (lf 3277173) (lf 7305757421183091310630) (lf 79724190736521)) (node (lf 133603213631667) (lf 8855211860285916020764) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972254741) (lf 9298167937122211463254) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 990907373118521426) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 972878685320429704) (lf 107214866432040) (lf 945853783786258482) (lf 972878685320429704)) (node (lf 102816351084699) (lf 100061195714600) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 945860934504169484) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 6789203534629336137736) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237135) (lf 107215269298240) (lf 1044938474622943292) (lf 1237135)) (node (lf 680003) (lf 8855364991469339918380) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1004406082405629994) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 7231925394598193938444) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 7969885229540465754124) (lf 1106053)) (node (lf 15100813457) (lf 136352529055828) (lf 9002902928456405270596) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 7084387489496965791790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 105015306485810) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3195219) (lf 882786898073387028) (lf 15944059559947)) (node (lf 103365704237196) (lf 7896071233846752313360) (lf 9003002018643323879512) (lf 103365704237196)) (node (lf 8781650092016033906830) (lf 8855446067257749012544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1099000917779185732) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3408255) (lf 9002983976757023670310) (lf 14161207443)) (node (lf 2007189) (lf 864776895999770652) (lf 2007189) (lf 2007189)) (node (lf 8191327264458147414166) (lf 1004384089891045384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 1044957723861254236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 107213927120940) (lf 8560172056890246201400) (lf 33537050976269)) (node (lf 106115557187741) (lf 1117005965339246632) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 882810540257738772) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 7748479262460251439112) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 6936723450620822208532) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1117024662070427760) (lf 9002956971651933814852) (lf 88859811120682653817520134)) (node (lf 7046995977) (lf 8855446057362144362542) (lf 7046995977) (lf 7046995977)) (node (lf 136905372803303) (lf 1004421476508172344) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11611021453) (lf 3178845) (lf 1044916484390387732) (lf 11611021453)) (node (lf 3154485265) (lf 8265105194513416765456) (lf 3154485265) (lf 3154485265)) (node (lf 50033618214931) (lf 8265123242996786741326) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 111057050402890) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220741) (lf 878307490117713936) (lf 846770193803214890) (lf 1220741)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 105012487913480) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185305) (lf 9002641686692668473352) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572181645) (lf 927848737299611694) (lf 8117513249515194957880) (lf 121506572181645)) (node (lf 16980091037) (lf 1135039055815114792) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942040) (lf 1044957719029415956) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056415) (lf 7969885227341442498568) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 6936777493816350752788) (lf 9597689991)) (node (lf 7046897705) (lf 864770297587630096) (lf 1098987168514834502) (lf 7046897705)) (node (lf 14698537163) (lf 8265123229802647207990) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 990895278490615868) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3342691) (lf 6936741474914936373286) (lf 13892706439)) (node (lf 7583637521) (lf 837755296490520604) (lf 7583637521) (lf 7583637521)) (node (lf 64327403610195) (lf 1135026961187029076) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867109) (lf 127556167467088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10805747849) (lf 107212853379100) (lf 1098971775352045610) (lf 10805747849)) (node (lf 33539064487979) (lf 1135001672419213352) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 860268902083624972) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 6936723444023752441864) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 1116999922186387510) (lf 8117450201319434911804) (lf 188431)) (node (lf 8657575993) (lf 8855274919476792344620) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 972868785353195558) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 7231790286609372577804) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1138699) (lf 3227975) (lf 9002839851673342902292) (lf 1138699)) (node (lf 1053944578930204810) (lf 9297933711458680799248) (lf 972892974139195472) (lf 1053944578930204810)) (node (lf 14765555852) (lf 9298239979323086733370) (lf 14765555852) (lf 14765555852)) (node (lf 7584211023) (lf 945863686705791044) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724123619464) (lf 3408249) (lf 9002857875967457067046) (lf 79724123619464)) (node (lf 1515699) (lf 6862972507520915324956) (lf 1515699) (lf 1515699)) (node (lf 64327672045589) (lf 9150666044325327929434) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 115455969452114) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 113262784528424) (lf 1098976173398556722) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 1135007169977434152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1044957718492545036) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329235005) (lf 801715507710803976) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 1080971125838446656) (lf 9002956967253887303740) (lf 1826959)) (node (lf 1728707) (lf 1080958476085788716) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 105014769614890) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 828739302619283468) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 945832893065330700) (lf 1138823)) (node (lf 417827) (lf 1080981565829988387) (lf 8560199085085080240196) (lf 417827)) (node (lf 4765294601) (lf 7896071250339426730030) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 972882534818578482) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 3342675) (lf 7748524305053594992660) (lf 9887652997285959254020)) (node (lf 7449468971) (lf 9150449830861283524624) (lf 1099005860212736104) (lf 7449468971)) (node (lf 62128917192783) (lf 9298239982621621616704) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 945864779774967878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 107215269134371) (lf 7231925411090868355114) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 9298023790048298139676) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 860285394489851912) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 127558314983528) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127537679366701088780) (lf 1080958476085461027) (lf 7748524324844804292664) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 131948912214056) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 846751503984590856) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1122437) (lf 3260715) (lf 7969741118750436147220) (lf 1122437)) (node (lf 127005875298439) (lf 6346382602065745772560) (lf 8560280149878373056580) (lf 127005875298439)) (node (lf 7047159817) (lf 7084387493895012302902) (lf 7047159817) (lf 7047159817)) (node (lf 131957033582820) (lf 105015709368376) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 8117513229723985657876) (lf 6346382602072256233604)) (node (lf 7583686697) (lf 8855419019271705673744) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020455122562727954) (lf 9150593980134220103758) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1004421477716131914) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 981891930814890000) (lf 7305793452179133595690) (lf 1237139)) (node (lf 66524816023593) (lf 9298275991627431346204) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 1004418174752014344) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 6789068426640514777096) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117288054694580748428) (lf 1008913530592428078) (lf 8560262128882793775160) (lf 8117288054694580748428)) (node (lf 532543) (lf 7600842279266732589100) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 860280998456541222) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 972852292208951304) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 801722102901522452) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 1008885487810969616) (lf 9002983994349209714758) (lf 90068884532267570048622626)) (node (lf 14698504331) (lf 8265006138411358617658) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764498567338) (lf 122608163848252) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9346855575561) (lf 3260781) (lf 7231952430489609371686) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 1080949679992406044) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51132995624981) (lf 1117024657037197396) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 7248535632) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139157) (lf 1080971123422527516) (lf 1098971775352274986) (lf 14564139157)) (node (lf 94902964506261946789871642) (lf 927837185984806952) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 1004393985764278284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 7969741112153366380552) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 107214866645050) (lf 891816085681651772) (lf 1319063)) (node (lf 1153027620231151800) (lf 864785692092792876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1044940128051331110) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 8559955859918876213260) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 5033271307) (lf 3162443) (lf 846758099175309332) (lf 5033271307)) (node (lf 3020251149) (lf 783705505637187600) (lf 1098997064119550032) (lf 3020251149)) (node (lf 61028197556295) (lf 8855365002464456196160) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 1004421477313478724) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3506553) (lf 7969876236634862157862) (lf 1204243)) (node (lf 16443220147) (lf 6863008536317934354460) (lf 16443220147) (lf 16443220147)) (node (lf 65426781003799) (lf 9298276037806919712880) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130803) (lf 990910678095855704) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 123158389325864) (lf 7305757431078695960632) (lf 10537361547)) (node (lf 35738222026797) (lf 1135009369000722472) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305051) (lf 1099000914021089292) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 7453313342881852227592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 8560280145480326545468) (lf 6509830173)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 972882534281707562) (lf 2007269) (lf 2007269)) (node (lf 3293443) (lf 846753701128798220) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 7453367388276404027404) (lf 155653)) (node (lf 10805813393) (lf 1135020368882270286) (lf 7453376426261984362564) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 105014769844266) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3359055) (lf 7305793440084505690132) (lf 13624254603)) (node (lf 7315365933) (lf 9297942718657935556624) (lf 1099005860212703312) (lf 7315365933)) (node (lf 131405532717255) (lf 8043744292016778559552) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1044942872669577284) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422773267) (lf 3391869) (lf 891803992932794406) (lf 3422773267)) (node (lf 16443220153) (lf 9150404801462079504412) (lf 16443220153) (lf 16443220153)) (node (lf 119311441748167) (lf 105015709261880) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1044957723592818776) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 136347495456808) (lf 846777892263657528) (lf 12550627467)) (node (lf 68723570860061) (lf 1008911876090232872) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 1004396185324437524) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 8560117987306438590472) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597587) (lf 3408159) (lf 1098955282677628940) (lf 1597587)) (node (lf 1368103) (lf 1080983770423492698) (lf 990899676335702084) (lf 1368103)) (node (lf 5973270537) (lf 9298023799943902789678) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 882806688410271800) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049483) (lf 3473751) (lf 7969903248337021779988) (lf 95118293049483)) (node (lf 855780147877691534) (lf 9150512881256066826256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 1080977167783460942) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 1004423676470984774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981046450943836164) (lf 107212047712272) (lf 7231952432688632627242) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1008892084881096732) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 882780300131205128) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 5460866824533992112136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186381) (lf 1135001672419401772) (lf 7969903268128231079992) (lf 103914386186381)) (node (lf 12953559197) (lf 1135024762163740712) (lf 12953559197) (lf 12953559197)) (node (lf 106389051217826615441096736) (lf 1004418175557320724) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105595) (lf 7969876220142187741192) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1220741) (lf 3227955) (lf 6936741465019331723284) (lf 1220741)) (node (lf 1035927981531652230) (lf 8264843985735028801552) (lf 1098986069003436100) (lf 1035927981531652230)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1004410481660166204) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3490145) (lf 972858890620960788) (lf 9731956875)) (node (lf 3020234769) (lf 9298167898639304491024) (lf 3020234769) (lf 3020234769)) (node (lf 1089990970954113218) (lf 981902372551442516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 115455096930384) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 107212853018652) (lf 9002893906963499352106) (lf 14429642899)) (node (lf 136902151184567) (lf 927836086473162792) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854496202495295672) (lf 666607517010395144) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270363) (lf 878307492667850806) (lf 1044936275868319800) (lf 270363)) (node (lf 1564859) (lf 9150368781461153497132) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 860290894061338662) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8560262102494514708488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 6936804515414115024916) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 6715389541134645952528) (lf 1098987168515063878) (lf 129204361732267)) (node (lf 14832722061) (lf 1135009369000935482) (lf 14832722061) (lf 14832722061)) (node (lf 110016824881924623630630956) (lf 1004411581708681284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957261) (lf 3482023) (lf 828753598149492774) (lf 5435957261)) (node (lf 16308953267) (lf 6862963500321660567580) (lf 16308953267) (lf 16308953267)) (node (lf 64327672078421) (lf 9298140915524447191126) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980582645) (lf 972892981051457618) (lf 16980582645) (lf 16980582645))) (node (node (lf 972865490509791368) (lf 95662008287272) (lf 882803388868755506) (lf 972865490509791368)) (node (lf 103916399648939) (lf 1135002771930857512) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 7305676339897124077576) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 1116999922454822970) (lf 8560199080687033729084) (lf 1269903)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 6936741460621285212172) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 882782500026875916) (lf 155659)) (node (lf 1581217) (lf 131948912214051) (lf 8117459212916736180292) (lf 1581217)) (node (lf 963883583311200390) (lf 9298276000423524368428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6912794663) (lf 882810542271004722) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3211601) (lf 7969876226739257507860) (lf 13624369291)) (node (lf 11611234445) (lf 9297996761853464100880) (lf 9003002015344788996178) (lf 11611234445)) (node (lf 999912930287337614) (lf 8265123235300205346880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 122608700719172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3539325) (lf 1098969576328790054) (lf 10403094675)) (node (lf 1548437) (lf 8855274910680699322396) (lf 1548437) (lf 1548437)) (node (lf 135804116164807) (lf 118760074371160) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1098997064119607384) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 878301994438541356) (lf 7748515317645549535288) (lf 1286173)) (node (lf 68723570745373) (lf 113255335444520) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 860290892853379092) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 7305757404690416893960) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 9003056020057410568204) (lf 1409359877)) (node (lf 56628003266567) (lf 1080987068958376032) (lf 7969939303522319876164) (lf 56628003266567)) (node (lf 5436383241) (lf 9150548926545760272430) (lf 5436383241) (lf 5436383241)) (node (lf 7584161833) (lf 945860937456959544) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743109) (lf 3440987) (lf 945837291111841812) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 1080943082922999824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 8855401038958056620110) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 122608834936902) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220755) (lf 878301992559493136) (lf 8560118005998136262698) (lf 1220755)) (node (lf 9076653869361651925142) (lf 8265105201110486532124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 1004411577682149384) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283577) (lf 630578719991365640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638221) (lf 864786790262095907) (lf 101162318168120) (lf 103914654638221)) (node (lf 139101174472861) (lf 1117015860944044072) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474265) (lf 990873288258060308) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105535) (lf 9002893888271801679880) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 8117333085738890510356) (lf 2617319431)) (node (lf 57728185999399) (lf 783705503087001616) (lf 972886377069412422) (lf 57728185999399)) (node (lf 12175256455500754599946) (lf 1116992771199762486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 945860937725395004) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222795) (lf 3228003) (lf 1044916484659019796) (lf 11745222795)) (node (lf 7583670289) (lf 774704900767809564) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056095482002) (lf 1008926169741606996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 120959097602128) (lf 2007157) (lf 2007157))) (node (node (lf 10134659209) (lf 878304192388087836) (lf 972870983906623530) (lf 10134659209)) (node (lf 2039993) (lf 1008900880973791272) (lf 2039993) (lf 2039993)) (node (lf 138003542139083) (lf 74774039224328) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 981891933365026870) (lf 7453367414664683094076) (lf 221207)) (node (lf 4362575929) (lf 8855256905078282829868) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 91265841102886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 1098953083654602760) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9731907719) (lf 3342661) (lf 7748461254658811691028) (lf 9731907719)) (node (lf 837765199746654346) (lf 8264916043329066860560) (lf 1098989367538090058) (lf 837765199746654346)) (node (lf 13557596300) (lf 9298140900131284402234) (lf 13557596300) (lf 13557596300)) (node (lf 13429788193594314358828) (lf 107757508788287) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 88520417976457) (lf 3309941) (lf 7453331373773036159014) (lf 88520417976457)) (node (lf 133602945163411) (lf 9150359765465805717532) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610133) (lf 8855446081551400173658) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320413320) (lf 105557411561507) (lf 972875381953134642) (lf 972878685320413320)) (node (lf 138001260044443) (lf 963870381587218472) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 945832893937762316) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558077) (lf 7231925392399170682888) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564823) (lf 963877535526600768) (lf 103361341423676) (lf 1564823)) (node (lf 1614019) (lf 963864884029325356) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 882810541734133802) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 801717704855011340) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8560181039900245147660) (lf 1138821)) (node (lf 15101075617) (lf 138551552344148) (lf 909834882237677636) (lf 15101075617)) (node (lf 5436399685) (lf 9297996778346138517550) (lf 5436399685) (lf 5436399685)) (node (lf 15638257831) (lf 97862910869554) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 3227987) (lf 9002893894868871446548) (lf 24740957921293)) (node (lf 1433647) (lf 8043645186436697161744) (lf 9003056061838852423768) (lf 1433647)) (node (lf 6510223439) (lf 9150593972437638709312) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 1004413780866187334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 3441023) (lf 1044926380263669798) (lf 12013756563)) (node (lf 1098981675520901268) (lf 8265006121918684200988) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798002144061571222) (lf 860278797419986952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 122610311331932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237020685) (lf 963877534184423468) (lf 882806689282687032) (lf 51129237020685)) (node (lf 139101174472891) (lf 1135020364117164072) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 7969840191345168711688) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7231871355800711905300) (lf 4630683653)) (node (lf 100617059360903) (lf 1135039060579942512) (lf 8117540277710028996676) (lf 100617059360903)) (node (lf 7047159889) (lf 9150593962542034059310) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803301) (lf 990893079467360312) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293049477) (lf 3244381) (lf 81371108868116) (lf 95118293049477)) (node (lf 7583686701) (lf 8855401004873196158992) (lf 7583686701) (lf 7583686701)) (node (lf 102158438020456222141603906) (lf 9150566958536455831630) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 122609103142986) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 927848735286345744) (lf 8560136020396645777450) (lf 1237015)) (node (lf 35737953558569) (lf 9298167905236374257692) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885015) (lf 74773166686216) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 6124985639985762959368) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730837) (lf 107214061338670) (lf 8560235107285029503032) (lf 121508719730837)) (node (lf 139100905906333) (lf 1135043453861691432) (lf 139100905906333) (lf 139100905906333)) (node (lf 1013431976714764448) (lf 122605479493652) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056383) (lf 8560181037701221892104) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 7231925398996240449556) (lf 10134560903)) (node (lf 7046766601) (lf 927820693310341136) (lf 7969939304621831503942) (lf 7046766601)) (node (lf 15772278987) (lf 9150593966940080570422) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 1004423675799896124) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3309929) (lf 6936777503711955402790) (lf 13892968591)) (node (lf 7583834129) (lf 864776894657396764) (lf 7583834129) (lf 7583834129)) (node (lf 48933972369429) (lf 1080987063388209236) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 127550328922192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563942549) (lf 963877533110681628) (lf 9003001993354556440618) (lf 14563942549)) (node (lf 67624059232307) (lf 819750793317302312) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675210) (lf 666609717040283660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7231871349203642138632) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 1135014320695902262) (lf 8560172059089269456956) (lf 778263)) (node (lf 96718788228421268288241696) (lf 9150422824656682041388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 1004421475300212774) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7453151215494289850380) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006739467) (lf 3375433) (lf 7231970434992514236436) (lf 1006739467)) (node (lf 1053944579064422538) (lf 6862972500923845558288) (lf 990907372917112912) (lf 1053944579064422538)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991))) (node (node (lf 87970662170764) (lf 3424633) (lf 7453367402570055188518) (lf 87970662170764)) (node (lf 12416606357) (lf 7084333436405832597532) (lf 12416606357) (lf 12416606357)) (node (lf 64327135043605) (lf 9298239996915272777818) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 122609640243282) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127827) (lf 13086916648) (lf 9003001997752602951730) (lf 6107127827)) (node (lf 9224227824150619963546) (lf 864793387331960872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 105012756578316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68726792364093) (lf 6936804508817045258248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627507527822) (lf 1116999922857476160) (lf 8117540273311982485564) (lf 8191210140627507527822)) (node (lf 1613893) (lf 1116987273641623596) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 93464864358442) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 972854491232206860) (lf 1204359)) (node (lf 1417349) (lf 1080981571400237142) (lf 909834884116725828) (lf 1417349)) (node (lf 5973352519) (lf 8043645202929371578414) (lf 5973352519) (lf 5973352519)) (node (lf 16577781927) (lf 1044932977064927282) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997286160605188) (lf 3424597) (lf 891794097328144404) (lf 9887652997286160605188)) (node (lf 7449468967) (lf 9298023783451228373008) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412305) (lf 9298276011418640646208) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194665) (lf 1004418178912763974) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 13086916643) (lf 801734197529428010) (lf 1220629)) (node (lf 65424767508531) (lf 7896134290838605381660) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348821) (lf 860288693024784392) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445145505848) (lf 1099005860212703327) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280084) (lf 1080958476085649452) (lf 7969885253729721565240) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 136347495596072) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 9002857859474782650376) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 8560036929110215540756) (lf 13221568645)) (node (lf 100067236438150) (lf 6420169578360718196752) (lf 990899677409542212) (lf 100067236438150)) (node (lf 12101532535098593296452) (lf 9297996782744185028662) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136355080093924) (lf 122607895412792) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1171471) (lf 3375457) (lf 8560235087493820203028) (lf 1171471)) (node (lf 4362461201) (lf 9150566924451595370512) (lf 4362461201) (lf 4362461201)) (node (lf 102158438020456222074355730) (lf 9298167932724164952142) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 1008913528579162128) (lf 882798990822244394) (lf 1237127)) (node (lf 12953526455) (lf 783720896249823272) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 972882532000006152) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 6936642379230459625480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939732) (lf 1080971124630487086) (lf 972878681830260792) (lf 8117414157133615939732)) (node (lf 516155) (lf 783720898799976492) (lf 516155) (lf 516155)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 1044909887320621064) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 7748434233061047418900) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1080943082922639376) (lf 8560280150977884684358) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 8855301948771138011194) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 1098983325056270396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140973581) (lf 3309933) (lf 7305739406784581795878) (lf 1140973581)) (node (lf 11289920813158002606098) (lf 1116978477548240924) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158341) (lf 1135039055815114836) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 14966161488) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416458889) (lf 1116999920441557020) (lf 7969822200036403380274) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 95663149137960) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1004403881369075724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8560036922513145774088) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 963877535123947578) (lf 7969885255928744820796) (lf 1319055)) (node (lf 9445602264933595545760) (lf 7896071249239915102252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 1044926379995160614) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 6789149493632830849036) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 5033517067) (lf 3195211) (lf 7969840197942238478356) (lf 5033517067)) (node (lf 7315234859) (lf 7895990169053459496976) (lf 1044956066809086032) (lf 7315234859)) (node (lf 61028197556239) (lf 9150512907644345892928) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 3539321) (lf 8560172046994641551398) (lf 1543675923)) (node (lf 1466517) (lf 7084369465202851627036) (lf 1466517) (lf 1466517)) (node (lf 103367511432038939215151174) (lf 105013293342740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 990910671653404760) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 131948911853603) (lf 846777890384609336) (lf 12550643867)) (node (lf 35738222026781) (lf 927847081589604392) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 860278798225293332) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 828737103596027912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346513) (lf 981897981551394894) (lf 9003002003250161090620) (lf 4362346513)) (node (lf 5839118407) (lf 8855401020266358947884) (lf 5839118407) (lf 5839118407)) (node (lf 1876165) (lf 1004421475568648234) (lf 1876165) (lf 1876165)) (node (lf 3318163) (lf 7969840193544191967244) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 882782498147827724) (lf 286725)) (node (lf 12953329821) (lf 117660831105108) (lf 891820483728162884) (lf 12953329821)) (node (lf 127008023109831) (lf 9298167914032467279916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1098983323848310826) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3440975) (lf 7453367392674450538516) (lf 11476787339)) (node (lf 7315234829) (lf 7084369458605781860368) (lf 134148204101712) (lf 7315234829)) (node (lf 113813078204559) (lf 8265105220901695832128) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1044957722250641476) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 3416479) (lf 990883183661285414) (lf 5570256915)) (node (lf 1515669) (lf 9297978754052024352796) (lf 1515669) (lf 1515669)) (node (lf 119311441748119) (lf 107764958093380) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 118760074477656) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 136352529055784) (lf 9002857885863061717048) (lf 14698111115)) (node (lf 35738221912093) (lf 1080969471201902632) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304989) (lf 1004400583371014164) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975676) (lf 828737105475076104) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 873778601320824964) (lf 3490079) (lf 8117540246923703418892) (lf 873778601320824964)) (node (lf 30239724216359) (lf 1117012562409111587) (lf 1044942872669454404) (lf 30239724216359)) (node (lf 7047012361) (lf 8855364992568851546158) (lf 7047012361) (lf 7047012361)) (node (lf 66527500754985) (lf 1004410481391730744) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537246859) (lf 3490135) (lf 8117477200926966628372) (lf 10537246859)) (node (lf 1071961176664260774) (lf 9298086833846011674640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 1117005965339295822) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 1044943978019749958) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678052057092) (lf 774698305241579536) (lf 7305739408983605051434) (lf 1243039678052057092)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 1004410478170505224) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456441) (lf 6789032397843495747592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230797) (lf 1135014320024813612) (lf 945857082321141816) (lf 121506572230797)) (node (lf 16980123837) (lf 1008926169741606952) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095537184) (lf 972882532805312532) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 8117450172732132589576) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 7231889370199221420052) (lf 13221666949)) (node (lf 3825541159) (lf 8855139796094808195088) (lf 7748542346939895201862) (lf 3825541159)) (node (lf 58829979639883) (lf 9298023804341949300790) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 1004411581171810364) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956871) (lf 3514795) (lf 9002983966861419020308) (lf 9731956871)) (node (lf 7583670313) (lf 9150666003643397701648) (lf 7583670313) (lf 7583670313)) (node (lf 981902380672499858) (lf 1008923970718318676) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 122609640030288) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 878296495806578716) (lf 8560181056392919564330) (lf 12282159239)) (node (lf 16711622839) (lf 94563637493800) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 1044940126038065160) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 8117233999950018412552) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 927848737836482614) (lf 9003056044246666379320) (lf 270359)) (node (lf 1564855) (lf 9297942734051098345516) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 882810541465698342) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 8560280116893024223240) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3227973) (lf 7231952420594004721684) (lf 1122313)) (node (lf 102815948431499) (lf 6862963493724590800912) (lf 945866977925791818) (lf 102815948431499)) (node (lf 14832672909) (lf 8043744288718243676218) (lf 14832672909) (lf 14832672909)) (node (lf 13429734148749317144620) (lf 909834889686761540) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435957257) (lf 3178869) (lf 9002839861568947552294) (lf 5435957257)) (node (lf 12550824083) (lf 7084324429206577840156) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 8855446079352376918102) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114405) (lf 972892974609006674) (lf 16712114405) (lf 16712114405))) (node (node (lf 972878685320429716) (lf 107214061027368) (lf 8117450195821876772914) (lf 972878685320429716)) (node (lf 103916399583387) (lf 837769590141796392) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605909) (lf 1004411577950584844) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084829) (lf 765686708812726280) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564827) (lf 1135014320964337722) (lf 972880879511273532) (lf 1564827)) (node (lf 581699) (lf 9298023798844391161900) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1004403883382341674) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 8560054939110678544396) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 9002893890470824935436) (lf 286739)) (node (lf 1843361) (lf 131954482479188) (lf 8560181070686570725444) (lf 1843361)) (node (lf 1035941177349128326) (lf 7084369475098456277038) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927463) (lf 1004410480989077554) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3293521) (lf 8117450179329202356244) (lf 13624500363)) (node (lf 103915460059277) (lf 7600923328666862616592) (lf 9003056058540317540434) (lf 103915460059277)) (node (lf 1071978770998050958) (lf 8855419045659984740416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3359103) (lf 9002956955159259398182) (lf 14161191059)) (node (lf 2007229) (lf 9150422815860589019164) (lf 2007229) (lf 2007229)) (node (lf 118211661586583) (lf 120959097626716) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 1099000919121363032) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944730714125) (lf 878304193461829676) (lf 7969876246530466807864) (lf 15944730714125)) (node (lf 12953559227) (lf 1008919572671741992) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 846758100181942292) (lf 794719) (lf 794719)) (node (lf 1153060609204125884) (lf 7453331357280361742344) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 6567788569145960087572) (lf 4630585349)) (node (lf 56628540137479) (lf 1117015865977405536) (lf 8117513256112264724548) (lf 56628540137479)) (node (lf 7047159877) (lf 8265123225404600696878) (lf 7047159877) (lf 7047159877)) (node (lf 8121032745) (lf 972882535221231672) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731940485) (lf 3490139) (lf 972858889278717972) (lf 9731940485)) (node (lf 3154485289) (lf 1116971880478834704) (lf 3154485289) (lf 3154485289)) (node (lf 63228026200147) (lf 9150548944137946316878) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843688) (lf 1098987168514957382) (lf 17181843688) (lf 17181843688))) (node (node (lf 10537312389) (lf 878304191582781456) (lf 828755797172748330) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8265123215508996046876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 909832137216704520) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238745) (lf 8559919828922833928200) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682637) (lf 864786790463569966) (lf 1098979471933440056) (lf 121506840682637)) (node (lf 12684992669) (lf 1135030259721961512) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961569) (lf 1004423673115541524) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056439) (lf 891787498379329544) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 8560054943508725055508) (lf 4764803079)) (node (lf 57727112241161) (lf 819734300642836496) (lf 1044943972181082182) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 8043744286519220420662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 945859282216828988) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3260771) (lf 9003056024455457079316) (lf 13892706443)) (node (lf 4362412049) (lf 783712100156768284) (lf 4362412049) (lf 4362412049)) (node (lf 51133264076883) (lf 1080983764853276756) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 120952655151184) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14563860629) (lf 878307490923020316) (lf 1044928579018293290) (lf 14563860629)) (node (lf 16711688377) (lf 1080958476085461032) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 122604674187272) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 6567788562548890320904) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 1008913531129298998) (lf 882808886426894396) (lf 221199)) (node (lf 35738222010401) (lf 7084387488397454164012) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892581) (lf 122606687223846) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 6567707499954620760076) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9731907717) (lf 3162439) (lf 8117396136133673811988) (lf 9731907717)) (node (lf 1053944579064430763) (lf 8855211853688846254096) (lf 8117513259410799607882) (lf 1053944579064430763)) (node (lf 14765605004) (lf 9298167921729048674362) (lf 14765605004) (lf 14765605004)) (node (lf 1957999) (lf 107758515519556) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 3252619) (lf 846767994779959334) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 9297933718055750565916) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 9150593986731289870426) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 1044950569250971730) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 105557613084712) (lf 1044932977064804402) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1008906378532012072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 972882532268441612) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 801715505831755784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 981891934036115520) (lf 1098981670956695612) (lf 1826967)) (node (lf 1630403) (lf 981879282807242796) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 7231952416195958210572) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 891789699281633292) (lf 1204357)) (node (lf 319523) (lf 981902379597906006) (lf 7748542345840383574084) (lf 319523)) (node (lf 5973270597) (lf 7600923345159537033262) (lf 5973270597) (lf 5973270597)) (node (lf 16040911047) (lf 122607492530226) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 7453376399873705295892) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 8265006115321614434320) (lf 1044956067077619804) (lf 3154468903)) (node (lf 7583965263) (lf 9298167925027583557696) (lf 7583965263) (lf 7583965263)) (node (lf 7584211053) (lf 108858027147334) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161240211) (lf 3506559) (lf 9003056034351061729318) (lf 14161240211)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1004393985495842824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 1099000919389798492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 981891932693938220) (lf 9002893914660080746552) (lf 51131384569877)) (node (lf 12685107373) (lf 117653516222504) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 8117414143935113560072) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 747678907372978196) (lf 9463472261)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 8560262135479863541828) (lf 127005875364007)) (node (lf 5973352457) (lf 9150666020136072118318) (lf 5973352457) (lf 5973352457)) (node (lf 1117024664621465828) (lf 1004423675531460664) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537246853) (lf 3277149) (lf 1098959680724140052) (lf 10537246853)) (node (lf 4362461225) (lf 9150548910053085855760) (lf 4362461225) (lf 4362461225)) (node (lf 102157552558725185994768402) (lf 9298140911126400680014) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659603) (lf 107212048072720) (lf 846770195682263082) (lf 5838659603)) (node (lf 66524816023607) (lf 9150666010240467468316) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711950553) (lf 122604673957896) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 6272559592575707807752) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121508719730829) (lf 963877534318641198) (lf 9002956965054864048184) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 6715398563727063498796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397716005191840) (lf 1098959680724262932) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 891787500258377736) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 7305712375291212873748) (lf 11208302727)) (node (lf 1400875) (lf 79170474672144) (lf 9002956972751445442630) (lf 1400875)) (node (lf 13893197963) (lf 9298276005921082507318) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1044957721713770556) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 801732000385220646) (lf 7600842263877932630150)) (node (lf 11216124825265393434640) (lf 85767544438812) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51132995625029) (lf 1117015860944044116) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 127558314950736) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416360585) (lf 981891931620196380) (lf 1044928579286925354) (lf 12416360585)) (node (lf 67624059232299) (lf 837765192095219752) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191345281055680184474) (lf 1004384090159480844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 7305658325498614562824) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 878307492936286266) (lf 882808888305942588) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 9297996777246626889772) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 990883183862710310) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 666609716033650700) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1812045835) (lf 3424585) (lf 7305757411287486660628) (lf 1812045835)) (node (lf 1417261) (lf 7084333429808762830864) (lf 1098993765584617552) (lf 1417261)) (node (lf 44535523139655) (lf 7896134310629814681664) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 1004418178778546244) (lf 7449960527) (lf 7449960527))) (node (node (lf 87970662170760) (lf 3449251) (lf 882796791798988838) (lf 87970662170760)) (node (lf 1548467) (lf 8855220867485170778140) (lf 1548467) (lf 1548467)) (node (lf 102762089264516544363790356) (lf 9150666047623862812768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986798647) (lf 1098993765584724050) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 117660831105064) (lf 1044932977333436466) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1080966172666970152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 122604942622732) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419804) (lf 7231952413996934955016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 1135014321366990912) (lf 8560262131081817030716) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 1135001672419541036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908965) (lf 945860936517435434) (lf 1908965) (lf 1908965)) (node (lf 3227907) (lf 7231970430594467725324) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 990868890010124300) (lf 1597575)) (node (lf 1876141) (lf 1117010368419266646) (lf 9002920942854914785348) (lf 1876141)) (node (lf 7047094343) (lf 8265006131814288850990) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3359063) (lf 9002902902068126203924) (lf 86321394720907)) (node (lf 96218744414351) (lf 927820693713305616) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 963883575726997582) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 972886383981690950) (lf 7584194641) (lf 7584194641))) (node (node (lf 46731190509587) (lf 136352529055779) (lf 7748434245155675324458) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 8265069172313467502620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 846751500964691976) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 1099005867393450088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736280076) (lf 1080971124496269356) (lf 8560181064089500958776) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 138546787287080) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 81370236452884) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 7305793433487435923464) (lf 974959) (lf 974959)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 747678909252026388) (lf 10000375941)) (node (lf 126456052433063) (lf 6862891436130552741904) (lf 9003002007648207601732) (lf 126456052433063)) (node (lf 12101460473105837752328) (lf 864791189650931766) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 136355549880550) (lf 1098983324787834936) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3154255887) (lf 3408225) (lf 9002956945263654748180) (lf 3154255887)) (node (lf 7583834159) (lf 9298140877041540218896) (lf 7583834159) (lf 7583834159)) (node (lf 133605361377491) (lf 9150666037728258162766) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1044946171204460618) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 1080971122617221136) (lf 8117450191423830261802) (lf 1499287)) (node (lf 1515703) (lf 819749693805658152) (lf 1515703) (lf 1515703)) (node (lf 67626072694859) (lf 972852292678778888) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812229816) (lf 7231790284410349322248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615939724) (lf 1116999921649516590) (lf 9002983986652628320312) (lf 8117414157133615939724)) (node (lf 516151) (lf 7895990184446622285868) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1004400584578973734) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 74774039101448) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7969795161945964691476) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 1116971880478474256) (lf 9003002008747719229510) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 1099000917242314812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143082815497) (lf 3342701) (lf 828753596270444582) (lf 18143082815497)) (node (lf 11289920815357025861650) (lf 1134992876326158364) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 46734814781461) (lf 8265123247394833252438) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 134148203872319) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14563942537) (lf 1135014318951071772) (lf 7231970451485188653106) (lf 14563942537)) (node (lf 94905178124558541550665754) (lf 1008901980485435432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 860290892316508172) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 981891933633462330) (lf 8560181066288524214332) (lf 1564833)) (node (lf 1153027620231151776) (lf 8043645201829859950636) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 1044957720237375526) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 6936723446222775697420) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597722763) (lf 3244363) (lf 8117414150532183326740) (lf 9597722763)) (node (lf 59927477723179) (lf 8264925050528321617936) (lf 120953527566416) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 1080969471202066496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 1004423676336767044) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3187075) (lf 882796793678037030) (lf 3422724115)) (node (lf 2007219) (lf 7600878299267658596380) (lf 2007219) (lf 2007219)) (node (lf 103366625961301253300994070) (lf 105014501302310) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 1004423677678944344) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 131948912074792) (lf 7969840217733447778360) (lf 14698127515)) (node (lf 68723839311931) (lf 105558753935400) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 747678908379611156) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 7748461248061741924360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830161) (lf 1008919579315667022) (lf 1044938474891575356) (lf 6509830161)) (node (lf 5302181895) (lf 8265123224305089069100) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8560136003903971360780) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 7969876222341210996748) (lf 548869)) (node (lf 15100813469) (lf 119859854393428) (lf 7748524331441874059332) (lf 15100813469)) (node (lf 118211393151111) (lf 9150666019036560490540) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927719) (lf 1099000916034355242) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3457359) (lf 882786896194338836) (lf 13624270987)) (node (lf 59927477723149) (lf 9150404794865009737744) (lf 8117540285406610391122) (lf 59927477723149)) (node (lf 131405532684431) (lf 8855401031261475225664) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 107764958199876) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3441021) (lf 1044926379995037734) (lf 5570453523)) (node (lf 2007225) (lf 837755298235498524) (lf 2007225) (lf 2007225)) (node (lf 135804250415303) (lf 115461539487826) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 122610042896472) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 138551552344104) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 68723839311917) (lf 1116998268757737512) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353181) (lf 860288693830090772) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 9002839845076273135624) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8560262104693537964044) (lf 1089541)) (node (lf 30239724199943) (lf 1117012567442522202) (lf 107759387934788) (lf 30239724199943)) (node (lf 5973352517) (lf 1080959575597416494) (lf 5973352517) (lf 5973352517)) (node (lf 8121098345) (lf 1004411580903374904) (lf 8121098345) (lf 8121098345))) (node (node (lf 11610988683) (lf 3359067) (lf 8560199058696801173524) (lf 11610988683)) (node (lf 1071961176664260750) (lf 981863889644453904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771728) (lf 8043744299713359953998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175186152) (lf 1044943972181205062) (lf 16175186152) (lf 16175186152))) (node (node (lf 10182981046450943836164) (lf 878296495001272336) (lf 828755795293700138) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1134992876326518812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 891817738707189768) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283625) (lf 6936606350433440595976) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521223348365) (lf 878301994572759086) (lf 972878680488017976) (lf 88521223348365)) (node (lf 106115557073053) (lf 1080983764853276712) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095471648) (lf 972858889748545556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 8560172030501967134728) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1613957) (lf 3309875) (lf 7453250299084138692628) (lf 1613957)) (node (lf 2751782921) (lf 9297861653864642740240) (lf 9002920943954426413126) (lf 2751782921)) (node (lf 50033081278475) (lf 7896134305132256542774) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 105015977574460) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745239183) (lf 3539297) (lf 8560280123490093989908) (lf 11745239183)) (node (lf 4362444817) (lf 9298239956233342550032) (lf 4362444817) (lf 4362444817)) (node (lf 1089988771729391762) (lf 1080981565829988436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 118753631862864) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 891806191956049962) (lf 14429642887)) (node (lf 1581241) (lf 963864884028997672) (lf 1581241) (lf 1581241)) (node (lf 138003542139091) (lf 1044909887320743944) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 107214598209590) (lf 1098979471933669432) (lf 270351)) (node (lf 1564847) (lf 7084369473998944649260) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 1004410480183771174) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 1044909887589253128) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2751602697) (lf 3260741) (lf 7305739396888977145876) (lf 2751602697)) (node (lf 129205167038635) (lf 7084324422609508073488) (lf 972888576092667978) (lf 129205167038635)) (node (lf 14765605060) (lf 8265105217603160948794) (lf 14765605060) (lf 14765605060)) (node (lf 13429788193594314407980) (lf 909834883244310596) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907356971112272592904) (lf 3228021) (lf 7231970444888118886438) (lf 82209907356971112272592904)) (node (lf 16308986035) (lf 774704903452196892) (lf 16308986035) (lf 16308986035)) (node (lf 64327403610181) (lf 9150593984532266614870) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549861) (lf 1004421478253002834) (lf 16980549861) (lf 16980549861))) (node (node (lf 972878684649324680) (lf 107214597963816) (lf 8560172053591711318066) (lf 972878684649324680)) (node (lf 138001394393259) (lf 864791188308672552) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 76972189941772) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 8560054936911655288840) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826971) (lf 927848738507571264) (lf 990895278289190972) (lf 1826971)) (node (lf 614467) (lf 8265069181109560524844) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 860290894329774122) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 765688909715030028) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 891789697402585100) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 136347495596067) (lf 891820485607211076) (lf 12953329809)) (node (lf 1035945575395639430) (lf 8855256906177794457646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1004411580500721714) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3162451) (lf 8560172037099036901396) (lf 1155085)) (node (lf 12684992653) (lf 864770298930003984) (lf 8560280160873489334360) (lf 12684992653)) (node (lf 1071978770998018190) (lf 9298140903429819285568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1098986069003329604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3383707) (lf 8560262118987189125158) (lf 12013723795)) (node (lf 16443220117) (lf 9297996768450533867548) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061571270) (lf 666607518017028104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 1044956066809110620) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143888187405) (lf 878307491996762156) (lf 8117450199120411656248) (lf 18143888187405)) (node (lf 106115557187757) (lf 1080977167783411752) (lf 106115557187757) (lf 106115557187757)) (node (lf 778331) (lf 1004406080929234964) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 846751502105542664) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 6789149498030877360148) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 8560235113882099269700) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 9298140893534214635566) (lf 5973254153) (lf 5973254153)) (node (lf 108807751488355205487820840) (lf 972878680957845560) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10537279629) (lf 3539291) (lf 990873288056635412) (lf 10537279629)) (node (lf 4362461229) (lf 8043744265628499492880) (lf 4362461229) (lf 4362461229)) (node (lf 63228026216531) (lf 9298122896727891165262) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 1286293) (lf 864770297789153296) (lf 7231970447087142141994) (lf 1286293)) (node (lf 9076653868811560468630) (lf 9298140883638609985564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1004413776705437704) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 630578721870413832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386137229) (lf 878307492130979886) (lf 7969939296925250109496) (lf 103914386137229)) (node (lf 16980091053) (lf 1117024657037197352) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474209) (lf 1044916484390510612) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056431) (lf 7748524298456525225992) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 765693307761541140) (lf 4765048839)) (node (lf 3825541129) (lf 837748699420753936) (lf 108858899562566) (lf 3825541129)) (node (lf 12175328519691862294538) (lf 8265105215404137693238) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 972882535489667132) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3309923) (lf 6789167522324991524902) (lf 11745222791)) (node (lf 7583834153) (lf 819740897712603164) (lf 7583834153) (lf 7583834153)) (node (lf 48933972369477) (lf 1117012562409111636) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 122610311200848) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14563860617) (lf 927848736091652124) (lf 93465736773674) (lf 14563860617)) (node (lf 1531963) (lf 1116987273641295912) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 1098953083654496264) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 1080971125167358006) (lf 7969876248729490063420) (lf 778267)) (node (lf 4362543137) (lf 837764094328520748) (lf 4362543137) (lf 4362543137)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 6936642381429482881036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79174032212100) (lf 3211591) (lf 8560117993903508357140) (lf 79174032212100)) (node (lf 1053937981860438154) (lf 9150359758868735950864) (lf 9003002010946742485066) (lf 1053937981860438154)) (node (lf 120959836651660) (lf 9150666026733141884986) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211047) (lf 122608700489796) (lf 7584211047) (lf 7584211047))) (node (node (lf 720655664502898824) (lf 3375481) (lf 8560136018197622521894) (lf 720655664502898824)) (node (lf 12685090995) (lf 6715398554930970476572) (lf 12685090995) (lf 12685090995)) (node (lf 51132995510293) (lf 9298167939321234718810) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 1044957723190165586) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 107215269134376) (lf 97863783284786) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1080963973643681832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1004423672578670604) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 8560090965708674318344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 1008913531800387648) (lf 7969939299124273365052) (lf 1564815)) (node (lf 1663171) (lf 1008900880974118956) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 7305739392490930634764) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 9002902897670079692812) (lf 1597573)) (node (lf 352291) (lf 1008923977362178134) (lf 8117477227315245695044) (lf 352291)) (node (lf 7047012421) (lf 864786791604420654) (lf 7047012421) (lf 7047012421)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997286160605194) (lf 3293523) (lf 891794095449096212) (lf 9887652997286160605194)) (node (lf 3154468879) (lf 8855301925681393827856) (lf 9003056064037875679324) (lf 3154468879)) (node (lf 5436465169) (lf 9150666030031676768320) (lf 5436465169) (lf 5436465169)) (node (lf 7584211049) (lf 122608834707526) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161436819) (lf 3539327) (lf 1098969576329019430) (lf 14161436819)) (node (lf 31339772796967) (lf 9150449837458353291292) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 860280996443275272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 127550597431391) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 1008913530458210348) (lf 891813886658396216) (lf 51131384569869)) (node (lf 12685107357) (lf 123151745450024) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 8560136001704948105224) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 7748380189865518874644) (lf 10000343173)) (node (lf 127005338427527) (lf 702640709391581200) (lf 9002983993249698086980) (lf 127005338427527)) (node (lf 7047094281) (lf 9298239972726016966702) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465828) (lf 1044936275599810616) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11611119757) (lf 3293533) (lf 7969939277134040809492) (lf 11611119757)) (node (lf 3154452497) (lf 8265123208911926280208) (lf 3154452497) (lf 3154452497)) (node (lf 102158438002440724053245970) (lf 8855446074954330406990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 972888583004946506) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 9002857878166480322602) (lf 5838921751)) (node (lf 66524279136297) (lf 9298239962830412316700) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354476007638) (lf 945830694914506760) (lf 136354476007638) (lf 136354476007638)) (node (lf 136904835801273) (lf 6567707497755597504520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6936696433977169445004) (lf 981891932828155950) (lf 8117540271112959230008) (lf 6936696433977169445004)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1099000914557960212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 9002902895471056437256) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 7453286327881157722132) (lf 13355786375)) (node (lf 32438747504683) (lf 963849490866176016) (lf 8560262136579375169606) (lf 32438747504683)) (node (lf 15772377291) (lf 864793388674187322) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 105015977803836) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3244397) (lf 6936804525309719674918) (lf 1187857)) (node (lf 1466419) (lf 1008892084880736284) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1135030259721961556) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 12818677840) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14563844233) (lf 1008913529384468508) (lf 9003056036550084984874) (lf 14563844233)) (node (lf 67623924949035) (lf 864786790262095912) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 860278797688422412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 747672310303211528) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 927848738104918074) (lf 9002893916859104002108) (lf 1319067)) (node (lf 869299194305118368) (lf 7600923344060025405484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7969660049559096819724) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2885787659) (lf 3457353) (lf 7453331363877431509012) (lf 2885787659)) (node (lf 4094009387) (lf 7600842263873569800208) (lf 1044953867785797712) (lf 4094009387)) (node (lf 61028331806795) (lf 8265069192104676802624) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927759) (lf 972885278027612228) (lf 7449927759) (lf 7449927759))) (node (node (lf 87970662154376) (lf 3473785) (lf 7748515307749944885286) (lf 87970662154376)) (node (lf 12685041813) (lf 9297942725255005323292) (lf 12685041813) (lf 12685041813)) (node (lf 48934106587207) (lf 9298240000213807661152) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361555) (lf 119859854393384) (lf 7231970454783723536440) (lf 10537361555)) (node (lf 1548349) (lf 1116994970222805032) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441811996) (lf 1098983321835044876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419772) (lf 7305739390291907379208) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346525) (lf 113262784577614) (lf 9002983988851651575868) (lf 4362346525)) (node (lf 125357547602052) (lf 8043744281021662281772) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 1004418177033715754) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 7305757406889440149516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1044912086343876620) (lf 1204363)) (node (lf 1876101) (lf 1135024766928781398) (lf 945863679390908484) (lf 1876101)) (node (lf 5436399625) (lf 8855301942174068244526) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 860290895269298232) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3408215) (lf 909808493958610964) (lf 95117487743115)) (node (lf 131403384971431) (lf 8265069165716397735952) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096337) (lf 981897974504915022) (lf 7584096337) (lf 7584096337)) (node (lf 7584161873) (lf 972886377539240006) (lf 7584161873) (lf 7584161873))) (node (node (lf 46731190509573) (lf 138551552344099) (lf 801734199408476202) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 8855364982673246896156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 860290892048072712) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 134153237332076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 1116999921515298860) (lf 891813888537444408) (lf 86322065875085)) (node (lf 139100906021021) (lf 1008923970718318632) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555800657) (lf 122605479264276) (lf 53332555800657) (lf 53332555800657)) (node (lf 974943) (lf 7453367386077380771848) (lf 974943) (lf 974943)))) (node (node (node (lf 1155205) (lf 3244337) (lf 9002758786880050085908) (lf 1155205)) (node (lf 126455515504774) (lf 7084252365015470014480) (lf 1044942872938086468) (lf 126455515504774)) (node (lf 12101532535098593296392) (lf 8265006136212335362102) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136355549880548) (lf 882810542942093372) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5301739535) (lf 3440993) (lf 8117540251321749930004) (lf 5301739535)) (node (lf 7583686673) (lf 8855446040869469945872) (lf 7583686673) (lf 7583686673)) (node (lf 120410953375891) (lf 9298239990318203011150) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 1116999919636250640) (lf 8560172049193664806954) (lf 1761431)) (node (lf 16711622839) (lf 837764092583575592) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 1004421473286946824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9187586568371679461560) (lf 7305577260705321746440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117414155484147122316) (lf 1135014320159031342) (lf 990893080339775544) (lf 8117414155484147122316)) (node (lf 516143) (lf 8264925065921484406828) (lf 516143) (lf 516143)) (node (lf 942181) (lf 860288695038050342) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 1098953083654373384) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 8117369114535909539860) (lf 13355901063)) (node (lf 102816082665643) (lf 1134986279256391696) (lf 1044943972449714246) (lf 102816082665643)) (node (lf 14832722117) (lf 9298023806540972556346) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930605) (lf 891820491177246788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957193) (lf 3285391) (lf 7969822193439333613606) (lf 1140957193)) (node (lf 12550856883) (lf 6420241642551826022428) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158293) (lf 8855419057754612645974) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 134148203995216) (lf 16712114419) (lf 16712114419))) (node (node (lf 14564139145) (lf 107213926793256) (lf 846774591849726002) (lf 14564139145)) (node (lf 94905178124558541550600218) (lf 1080959575597105192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 882810539720867852) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 6789167505832317108232) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 891816087560699964) (lf 1826977)) (node (lf 1153027620231119008) (lf 8265006130714777223212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 105014501408806) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 7231871351402665394188) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10403029131) (lf 3260747) (lf 8560136008302017871892) (lf 10403029131)) (node (lf 59926403964941) (lf 8855220860888101011472) (lf 1098999263142838352) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 1116998268757901376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1044942872669356095) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3219847) (lf 9002893904764476096550) (lf 5570207763)) (node (lf 16443138197) (lf 7896026204447548293148) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038939215151126) (lf 105014769737770) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1044953873624399960) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 131954482479144) (lf 8117414170323392626744) (lf 12550627475)) (node (lf 33539064438813) (lf 963875879145439272) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 1004393986301149204) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 7969822176946659196936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 1080977173353726030) (lf 9003056046445689634876) (lf 6510092321)) (node (lf 56630687948871) (lf 9298140892434703007788) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 1044940128319766570) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 846753703007846412) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443681b910ca7d308141ee53e784160f729f2d35511d54f8e02c93e1047d1046030861d08211d363a9874d05d94f8606780cb00494f7e00b85d304414f762ec801d047d4f6e1e286ff027a0caa9ecc58d0fae16929ebc2c3058a2a5a9ead3d509a213ac2739088a7ab4f5426f84db21154f5685b84f3245543de3a885810f0d131e1f884c6a07343dc87c84f3207143de27584e7206540de9ea903709e643da9eac4df09b640ca9e9c3c7018e4b629e8c039271a4f3e2e68220a79b184c998801104814f2e0fb837b279305bc0cd53c789be48b2917c4f309be48ba9e2c185018607ca9e0c7cf0b224ee425588a71152243c48288bb113e4f049a753c382de16449dc84ab114e22a448789051032227c0cd93c1838a13fa9dfc7cf0a5215b49d293bd83f2231c0cd881f90c2207a9ddd3bb14920b2452d53bb858e0b4c5a653b982ea1d2c2558540a76f08240b053b58ea60dba2d4c58d0b510fde01d83f6a76716642ca8536a763184c31d53af8cfe19f42f053ad878a04f419353ab82ee00929d4c1f90ada16343e7934f0e264e9e45f88f391ea23ca9d2c58d03f215b42d253a1a74231f29d1cf971e5a06447a353a1990e12ac646539f8c2618da9a8c5fb26a14e76849923709a648c25e9d0c9247a137494544c78d8e131a575cbd3162e2c341bc8aeaa73705e405181b6a7331f6c3c2510da07e443426e90fea3e342048f884dd23ad131e08b84c6a7070fbc32b85e097a74e0c5f1837b17a54e5e2ec801d04810dc61e18370a72b075c0f08160907b192403b85cb04b6234442b883ca727077c0f68160a7230434264538fa7124e3602a8240a717165c2cc84c2a713186c30b87c0a70f097c1b742db84320b6a9c2c20102c14e0e1bf838518b94e061f8810d098d4dfe3a98370a6271f6c989537d8fbe0f6a9bdc3f1098d4de61048168a6ef04f4196537587da18442065373a422487423a9228a6e3184c11e536f8782082c1d283da86e70f0c1b9536d87861d4c1b94fff8cae023413842a9878e0aa27f3c3c1040a0f5a7f1cfe71fc609ec7ff4fe7850609dc7f35135850244d29b5ca4b14a20af452d5369854a4d9e34586870bc14d9610b807704b94d8e9b19235084a48229b1c4310832495a1efc7eb07bd4d8607180e51e491f1e3e38778a6bf04fc28952c587ce1934962935aa6bb00c49ac535b842e01ec12e53598bda0fd2434c8b910d14d5e0eb81e102d14d5645c8814a6a721ac40bc857102d4d460238220a5631874958534f8a521692246c595019212329a6c3c10fd6084c1ed534b8fd6084c1ee5349818e03ca9a3c7df07b94d163e583d2a68716343e984a50b4d4d0610783dca60f01dc98352c78bd64b1a99fc3ed0b361664208473384224c822dcc7eb0b711c9639287330f81210603d825a81ef23f442040f181ee076c078533d85720b3c53a45b98b2a084c2dc533b84124ce606480eea66f05ac91385ef250905ae2f585ed2451059e0b381d902d54cd608b84ca863b0ef418e5333805a00a480253318bea088288dc2170432446a175c025256a0bac195532f8bea4cb6145932b807e0882994c4bf193d4c9e45e881b920a206a992c13f02d14c8e3a7874d0bc14c8606380f4a63f0f043f2834307bd4c761e083dea63705c42a152d18b36034c968531990ba230e46288c2a62f1d2c0ba835ca62b0f0c3ad93138cfa1f02988c59707861d743e041c1818e083c07641bf837e075c0e053038b964c0c334530f89e603f409352f58d061aa2974d2f525d11d0e3a987c08e7f1d0c3d2873ea61b1f6c3c1530b8cc2171c36e53098eda19a2983c02901c20252982c5cb2607235447e88c8a6031db427886dca5ff1a6497ec6470cc94bee324827f0cc94be63b785bca5ef08040b252f58bf6463421491a6a5e7105c8c652f190ca235e47688d6a5df0a5489452ed8ede1b723fbc7f711d21b72975c70902920caa974c5f5237121e643c88fd10c54b9e34d8664a5cb05440a581f2a5c717bc01984f307e94b8626f80ff024d4b7e38481490a25204e46f8812a5bb1c7c39387c0a5b71a0435452d98d060aa296bc7510aad1ab604080b88cd716542dc41a78e461cc43e0419f8ba6067c0d388308647184c191866780ba09022dec66b0b7a199a353c6a70f4e1ab296ac6470cd1418e96a9081060e418a96ac30d060241c2969c75b06dd0426085810903e54b2613d92c8a5a31a34246478d878e0a9a3c5c78b0f461e32967c05f00494b3609e833d02c14af62cd848c90634acc0f947ff8ffe20c2419d2bd106521b647e88788fe31fc443652cb91fa20ca964c0050002192412d52c78ede19a244ac13f03e521be3fb8894908b1fdc42247f38fe621ba962c44d25871fec41d52c18cd24afe43c92bd91fa2352415c8ff105522062fa85fb247d0a8e1e382a28ff71fec440482991fa20a295dc3eb07ed20de42188ed106d4ae6460880f91c6203a95bc143028e009295ac14502820092959c13b027200921eec3c107b94ac60308240a55f165c228848ca55b0e4410283dca557213c4878900a26b0a1413c9134a5534aa426684e123154aa68c684d5235d4a9e0ed81e303794a9620b8431085a3ec2951c7ab0f4605ec1b852a1a54227c449882bf135d4a8695089bb057624f2950c2bd05a624a294fc05900ba07ca94ec4cf09c242e294dc1ff07a5) (ReplayFast.packedGroup 6 0x51faa52c7af289d528e09f8516a9430154012549f8bea18eaa4ec7e9268151ee0b7947aa93705dc0bc8024a8f70e0ca3d5347841e4d1aa4cc7a50f5a1e22a4bc80d11b9525638087c0a9270814a48c7e907b9523e3d382a8a91b217446185a8a90305eca40548b80620262a44c7510af61e229b6c25f289e078c9b6548782de0dec0ce4679870619e2a42c56f0f92169aa41c25f0f461e9c1b981e3289d520612f947fa89e1ebc1b9547d82de51ee3a4835ea8f317dc95d48958b322252a3bc7e7278951d63f486aaa8e723a442d547190ae1502a37c877118151b60968129004951ae467946991421402a33c531264950a605d81cd285151960be9436a8c71f742c19412a8c30a8c154868704e1517e0f192d6a8bb07a40b0545b84c61962a2cd2b50659515e060848081571d742ad409f8156027c01246f58a420fec37b81370a0119e63a4816f077615bc3e481f90b1a22ec45e884f103623a41af835d033606743bd8779263601dc32486b301fa199446a92cb01ee232412d82db0dea19e44665455841203b2a29c13d06555146063944f84be1e32411c81b1045513622e846aa8971deca24c81f1215511e0ba8542a88b076c0f48162a887015411f54418cda1aa2a1fc613047d50f62c185b6a78b081c9e2543b82fa1562a1cc7470a8550de2288558a68707e49a15423a84611faa1ac45125a150ce2289431830e1d742ac542f8f6a1452a16c0c9285702c4079542986be09543c65427819203caa12c0c70f19508e221846ea6874d0ca10d3270339507e063940aa83b4c642d3541b8be218eaa0cc16f0339505e0588470a82b19c41fd8480a82708442db5411a75201baa07c1710e8e12ac2a0540d8ba215e4261540b8d061e32a04c68d0f19501e063806ea80b17cca01c6110c7550062fa93b0a7ff21bc43353fd8e8e15029f8c1e902d14f5e47488bc87bf0f041ef53c58b0a16da9e1c86910494f0646688baa773081498e53a980a2014c0f9539d84164c720eac1d511a14e1e340848ea6ef1a0435153698e8e22e29acc7c90ade16929a7c2a925b21a2c31b53458d060a9299ec855118d4c6e3bc85eb0ef54c4e2b393c2907b085c41e42eb878a0baa0cfc03d033d4c3e37893c0a6130f149bb5307878e4da2980c52927514b169ea939ca5371f3c9a749178bd64c0248ac5eb2611244e1e193f092230b049eb490f8b2e4f12482c58f2771240e3a7931291ff01ec96248fd878e4e1a47ac2d1267923b61dc934491c70f8c9ac48418c9a2102462c27f260d22e62c7931a915b00cc98742d984320b6212cc21704b1097610b825c84b7085c12d45a78b1a169a18fc3bd063d08c610a8230845f0854117444d87ce11321adc3bb06b50b7610c82dc90c30ee494d43d387720f4a1fac3e307e912de1f484b688070f9420144b387d212ca25dc3e9097512d61f484b48a87163c2a1447f8b2611fa29fc58f0a7d2086430882090bf218442f485590c221520eac8c503a92076462881c911323144444857918a22b2007c857001d203642b880c9093215c42447f991721fe245bc8b9116d223645c888c901722e440548979172225a470c8e311c1221e471888690ef238c43b489b91ea226a450c8f5114121d647a887491d3241448148a9920a22a2428c90510a1233648788cc8ffb243c3fe48a7921e229a44ec90f1139220e4878882909f243c427484b921e212a46fc8df11d122d646f88b4916723b4459487d91da21f241fc8ed107d201e4768806911723fc44548c991fa23223f7c8fd0fdd223e47e888e8f43245c3d0490d92221e82468c9150f41233e48987a0919b24343d045cb919a172a465c8cb0b95232646485ca904f23442e54825919e172a0eac82503a9208641381d48ffb20840ea400f8ffa003a3fcc7f9001d1fd63fa800e8fdf1fbc007436187760d821acc3bb06b10d761dd835c86bf0eec1af45418b1e150227dc59109f513fe2c884fe89fb164427e45018b22140223ec59308f912062c9848088970f9c225444f87ce113a224c3e7089112e61f484b88b4b16342d245a18b1a16822d1c58d0b454a76274929ca7b307fc9ec53b587864ed21fbc3eb07ed4b5e2cb92d6a6fb0f049be43df84260f7a9afc59926bd4dfe1e1937ea7230fc49c8536f868e4dba9a1c1fd26854d6e326935aa66b1b1c99a52e387c64b8a98bc3bb262d4b661e392d8a7f717cc95d52d387864b4a152c3c705490aae1e382aa8923166c24845538b2e154a22ec3ef08b9122e2cd848a8913166c244448f8b36123a194c3c506510cb61e2832c865f0f1419744c387e2130a1bac3c306e90dbe1e1836e86db0f0c1b644cb87e2132a262c3f10989103e1f6840e8a2f166428b45158b321452289c5990a250c9e1e2832686570f1419552ad87864ab2206c3ed081910261f6840888170fb420544c987e21322287c5990a1d14462cc851087b30f041ec43db87820f6a1ebc3c107ad16d62ca85b4a7f31a04957455b8b2e156a2abc5970aad15562cb85548ab3165c2ac45b38b2a16ca2d8c5950b6116de2ca85b688230fb420853db868a4f6a9c5c3f127154b7e2cc92dea5d70f1497553f781ea4fd602c823e854f08ec1208617054d208e41181d4902b22e440a8124914b2314452484d91ea21329f9c6830d494fc612f836ca7df082407a53ed82f606da9f5c86911d5)) (q (ReplayFast.packedGroup 6 0x378417a8dbb063236fc62f8d1306ae37642f3829709e63714023c04715d717ec95d43578636317c6898d57061635ec017830d1bc20bd46dd83191b7e17d41ab8aeb052d344e18c8dbf031a0f141e08be3178e33f619b8b4098bf355c18d830b1af600bc17a8dbb01fa0c346f086b30e16317cab08357861a37840c685ef06ad317e18683190f561ee439d85f51bc20c2c6bd8aeb89e63714571c04725750c6e6ab83191b7e06341e181dd03ca0f141e08dc30636317c1888d7b036e06445708ae315ca0cd41be8aeb0dc62bb262fc18d1aae370c18d83191b7e07740f283c118be35ec0db819107962b9262fcde1031a0c646df87ab0f72010c67e8dd90e761c4462f4cfd831a4cc262fc3c307822c660978aea86370a1c6ef4319831a0c0418382f1060a370c6f08dbb1af60c646ab831b06af4d446e2431b83220f8c27988ad1026219c9ae8dde863300fc1838de10602370c0c687b30f7a1eac9988dd90d4a377c3c2869b0ede0a0c604418d8f660f0c3d583c7078208740c6932d051e36e46ef8dc3063236fc18382f11bc21e146dd876f06a22de460982b518bd0c660c6828f1b8608749968db907861ef43d583c707820f2c18c82fd1b760d446088b7305721aa462d43199b860f2c6ef87b30f7a1eac1e383c11bc21e143b78c2317120ae43548c98831b086c10e82751aae344c6bd802f163236fcaad8dc3075e0bd418682891b7637846ef8db90bd60634aa982978d6603f440a81d5866a55820c6c5eb01fa355c0178cfd07860edc1e283c70782557c0c6818f2aa6558c5b98b6716ae2e241ab831906360a6414b876703a9558e35980fd2ac6205616d8815108d558e19b9561824a4f9436d555f805e5544aaec80910260482aadcdbf1af6355c0f781dd03ca0f1c1e0837703220f2c0db8ad315e60adc0798a3e9633344c6bd8d570f6607740f283c707820c041838dc3036e37840c8955b15a62bcc15c8b1527322c646ef555b9bc2370c3d987ab078e377c3c2876f15ee0ad456e4b198ede2c62689c30b1b860c146df83110796344caad8dc31b7e37843d987ab078a1ee41e08ddf0f0a1dbc62283371936055c39e555b8616370c1888de10f661eac1e08ddf2ab31e143b78b889a27355c0f781dd0782344c07680df049e2942aabcdbf1bc21eac3dc83c11bb21cec1288711170d55562f292e6aaa713cc95d8dc4aaa301dc04c536586a219249b2554f808a51e2aa6c08104d5552e2819380aa93140c308840eaa8f1ad408384b6aa8b011495d55438bee0fdaaa0c6b30db554fe2f983f6aa7b1aec9c8553b878a0f1ca9cc055047554de1dd8749119953a60ed81e329d11dee3a4877aa98b00949f094c4aa6b1f9ca0955338de2149438955318422547e3f3866a914707842ad489d827e058a443c7a50f6a1a920dec0af040606f23c9c0bf1146227444388bb09021e4ca8f552f84160f5a967c1f32a124b3aa96c1870eba155a9ebc7c927ad54ae3f1873caa53030c0628024aa4f05e40bb952580da01ac012543d841a1f74a1e54d382de1d241ae42138426534aa91c7c90ac2169aa90c3a707b9547e0fe84a10b51547615494610f4e4ab2a3ec38b04ae51f2a8dc38b07062f420e0c20f018e07043c687a72a0954662b7819c83830d1c0e055178ade2e720e0c1c10102083c1eb83a1071a09c4a8ac5cf2659544e1a487e52639512e1c1944aaa1f4ad401282e10655540e1728370963f127c2498b1ea84307e40b8856307ab50842d241c18382541c06387a70552083ca81950f07aa0d1c1eb5511832a065c7eb51dba3b6473c20b91f487ab0f0410787a92a120fc402a87a507460e341d083d52a2201b4012890f027e04f4a89937aaa23542402a951103e604fc09e84cb2a27175c9c6550f8382541c06387a7055201543d487a30f4a083ca8183c1068e01b41eb83a3071a0e84a8780552a2207cc09e93d0aa23022413881890baa044ca298240aa1f3ffc2ad8089030209c42ee8024a5e746e4979919aaa1b052428b550b8de21c5aa84c115022207caa83c20f2a0b0d1c98e55038f1a0a8c3d3868b263a0cec9c65501874a4d1aa7fc3a3068e3f9aa7ec34702c153ee0bd8397036d53e61e1817b03e553de0bd8372a9eb1e8c35454f38fa6197c3a385610ef532f667a8493197953c634680d3091d536609b94d895471d2ca23463f8c7e2b0424b8cb88c7f12842498aa28c7b18f42e6863ea9df033c11982a8a9bb1a34a6e54ed8caa09c2a64d4c9033553ae44388c0a9d302dc0db54e782921452a72c13f0a29538e16882cb169d4f5e2d293d70ef153869f082a8a9bf0fc41f78554a9bb034c15454db82f606eaa6cc6f70639535e9688fff2811116622c81850ab1534622894d0a8d351a444254d5830207caa69c7eb0b6d53463d187a7299f1564a66c1e32579532ea24819ca9932074429544b82de1d24a25819c9047208c0cd54c7807a02e2a62c2610f19530e1dd884f0ffa0d7409982d7065553060b88540a97f078c2ac483ba6aa20eaa3fc61d00c2103a1c7c38f28fd50260699408a97b0254406886aa97702bc99c54b98eb6099c1b954b7806e4ea401254b5a3ee41ec27991cea9674f5c2d254b183c603d2a1bc751286d52be06180f2a95b061c1b854ab914222faa54c8a91179529e1a0934ca9071f6c97a547fa906097c1ee81d703b6) (ReplayFast.packedGroup 6 0x35c2ac1c49919994d4e0ac8e558e764eca6b8c4151d51348613f8d208997176c26541238b32165c0918eef0b3635c422e801f098935c60918eef0bb64e2a091c1231ae23c6423184611e223a142f684d51caa36c407f80331ad20fd272accab0b36165c0918d7108c2020c22e85d52b063a1476a8e4782ae10ac6a44a418b2a165c5938cd10ac6335a091c1231b6204bc5204e01857a30ba520c1231b623c645208f111c0232ac2cb8e4706163952723c773032e2c9c2558b2e9c03048c6d88a410f621ea4abf4a41824636c478c88111c0209fc32483e9148206cc72387610f023c742f5845f0cd23a1446d84db10d24d72723c5950b2e1622520ca410f621ea41888784948316542cb95789023165c2cd8577811a195c22e41239e3200bc07f811b1c8e4d4c7428a411e3a137c09188111166117c78e808f0f761ea40ef81e70b363c440dc876d0aee3b543518b1e9483046c04781f103be079caa18d4908be3c440dc8ed501de13640708a40a6a700bc07f83e909ba4d4c9ae4e478b2a165c0c5819303223c4472a8e471e3a1e042c44e4783263c4401780ff09be117c7238e84ab1b00cc723558b8b32166c217840b00ae3522ac4c8f30e35561e2cc85971ac956162cc85970b36102420585d500321172ac1c5990b363c0c27b84091d514f969f286dcab03104c7545579825e1622655c7bb0f523b543518cab2af155fe1888782a6a74d4c091557d89e6137478e957baace3bbaabcc5950b32166c654849519c932ae24f85990b36124c65555778b2a1664abb85250a5a14ac66255779e0634fc21b8ec8aae316642cb9334aacf1aec9c55335821a13126b2c3f1266935666b284111ab1543602b840a9643158459054138eba061c1b953cf8c8e37662f68dd8a6d7082c1a6931ca5db16342b586d325364e9c38b52c187324dfa3a1c7db0e853c7e3f194129daf0d3c1384ecb809e08ba752c7370c75396e40988089b874c146e14e578ee22c9a725c0e1013538f603c80948e6b1cd43e04e3982fa156a715c0790c8e1132696cd2d032223ac9aa92e09c3f0c8412047ff8ffe209a702c7ad0f4a380e37387849bff022c0468372907f1c24a86482d80f2191c960844c84cb09940c1836c85ab08bc16a883f1059379e3e88d8b87a631ac38b4c3b987637aa6c3c2951081360614a8af09aef002c16e4259852a09626b9c6490cd131ae42f88fa961f31ac6368563161d357646f88d890930b74424882698770a540c64c398bde00cc61c886b07e930e607e8d5c95f30f0c1e283c1187230ec1c48af8902b03f401988149ad321ac6aec8170249354669888db0cd107566b982fb1bfe2c6417a82f11aee07547108d871c56380c70f41d59aee0bd46b982fd05f637fc58c81d51abe38fc1ab8ea51bd507560ea8d511b160d5c7528d8083ab1eac3d987851ad207547018d5c83ab06341e0835703aa379c3b7824507962e220eac0ff0d6213cc019818d078e0f0412282951c0a07545ab4e05878a0f1c5a94e039a5a37d669888ea9ad335a472583571d4a37d26bbc2f105ea0bf46bb8e5b1c7a0d5c7528e049ae735cc1788e3905ea395c1ab8ea51c050d5e14583569d4b0f2c0c68245078e0f0414a8b569c8f04944098e1190ce4b8a6ffcdff0bde17ac7434dff9bfe17b417e8f1e9bff0bf47464df18c9219926ecc3f525e219926e2c4db07e935161c18c389a6321a49714d2d89be1ac49764d2789ba0fd2690c6491229347e03c853b089d346606f80949a2f0ac41638c1e91ff236c4059552831b559c1e183c7031a0f1411e85d504760064139953b2ae21ef43d593cf11fe37fc68b8d1901621a946f880e526d523fe0c6953b2ae2371447f8ea51a8a107c76848ff91fe34660c693cf078e0f141e1823d0baa08ec00c82732a7607740f5829106160c040b048ff831a4f3c13a8dd92a7655c46e287bd0f5602c414786a51c22349c6908d191a3e11841a88d311a5a11d447f4e119c8e4dac0728e109c8f0f0c7238e871c7e094c34d835116e9391e3d983c30f5611943c4936b01ca3b5c7238ecb0d360d443b98c70a6d70f1c1e0825326d5559e0c6953b031a55c46e295772ace3512abbd571031a371421884191d4955d6771957381fe0492ab8c3c5031a0f1c9b8556f8bb609caab6c72d0c6955ae03b80791bd6553473253cf878a0f1c11d8011279d55a61a88bcca79f0f141e393cf0479559e20b84311a4d559659d82bb1681312e1998c4aaabf1514261555b8d764e026ecc3c3078a0f1c11d823d00363762aabc08104e5554e03b8094aa9b0f0c1e38de18cae02341394ddf8c922322326c64d089937662eb82ec9aaf179c3598d569b8b0f141e3861d00c2090a6e1c6990cc936fe2818dbb80ae103a6dcc07b0c9a113a6bdc69b1709355e38784eb0db5344e35d86e896330f0c1e2831b822e1b1c1764319808a4fea0c6c18d063600fc998818d063236fc1e187ab0f720f046ec8d131af60c441858de10e76370c3888b189a270c646df8d131aae0c341e58dc29aaf344c6ec83191b7e1eac3dc8de10e76179c3888de1031a0c6c1ab8db9063236fc3d987ab26a237146ef803309e60a5c6dd82f51b861e1413e876f1815344e18d803f0632063411085f92aad317e0f581dd02c10d5e1e183c72a990c6e6ab831b050a377a18dcd5706360c2c6bd802f061a))) (q (q (ReplayFast.packedGroup 6 0x3b9a387c6b106222ae47864401aae2100473a44afaae2179440884af0daf37b43b28e75042e09fc32483e91b8639ba257c8110dae37ec25781591bca1c4440346d787c655c42f282170c922ae477383111e1a136c9ae8863119218143018dd2895f179440395711bee0f8c2ca859709b64d7443388df0dae1d843b78589036637a2006cd2f02461794408870f001a37f46f683e32ae237dc26a935d10ce237c43f86b1095d21fe40888078622381a257c76d0dad003613f82171a5e048c2f288112ae2336469a88071cea0fa425788d50019201e0918d2f2ae2336469a85e5198e201c1888ef70d6a21fa69acd350245201e01883e30c9209fc10b88cb11924c0c40388632aa215c49ae4cd98c92085c2f28cd907c633446eb8eeb09b61ac49e1935c99b3192413f82170bca39d43b28cd91cf91c3e69781230bca2044387957106222ae46f68e750eca39f4748821704fe192466cc3e90eda1ac49814ab9882e10c4ac281571a551c3e408812315721c3c6fd8e791dfa33461f184ed1a424bc49ae4ab995720c447864cc786223c5255cc123062210b47484ab3824600146d995851d5610942108d4d02ae3c1a50cccd1082e3662257c6491192100635a86b11c1a0bfc748400d9d1637b432492e6800b17fc00681230f761ea435280290062009cab88401000a34e4ac58e9b083a3b12002ca190bca00c40038001000a166473487650c8e1a6c14292e711aa21b4464844f095e12b46634a19804e2baa505c5990b2e2aca200caeb1d1500362ff957102461eec3d487b7001a100436586a51de63aa478387390e1e134466c88278d3e3b6a3fac30b1cb110062ff800d080112c61858e5c88030c44790400d8bfe003409187bb0f521a944139571157212c434d84008963191c2f2828525ce236c4058e3d01c63b12200c64700f20f9c2f285950b32165c14292e711aa236c46b886d101638ac2278e3d0132038c0c585890ec228645058cc7095e12c420093030fea17f4024933f1d2d28662f28599095612b450c93031a6b18143018311141d2ae61888ec0904f1eec3d486a5024600342ff9571050a209c75a869b011e07c42cc81df0b2e3acc07980e31565209e09185e52ae22ae44138d2f808a2baa413c64700f20f9c36587bb0f521a9409185e50b32209c73a87650d621a6c97388d510da23242278a0b0956286255cc64700f216542cb886b10ca203446b80990cd2062c3b0858895672aac55c84ab1565347e18b8dc69a1310c420b84291d2e562c69a482782461ea43db88271d0a1ce2413c42d276639e47868dc51dcd17fe4138122801b048c6ee85ff1b5a366c0068ccf9b2a333c6cc8cd1ab1610c46884ccf882e3652592c5990b3618143018d7f08223662512ca25199d00366db800d0245289666a8563164900362f3958f1b461ac426b8a251b32180c0064a258b32166c20485fd001b00343238db2904f367c20e8d992b1610dc68845ff9bba209c68f8cd11d5255c409187a90f6e1ce42ff9571144a14ec21c84211a72562c74d4a258b2a16642cb8ced0a4233822ffc58b0b2e34247868ee70a76289470485fe99a3209c6ee8d1f2ae234bc6684e098c8e3c1a6f1c41d1d9133462ca85990b2e33447868ef7099a378a668c1230f621ea42cb870f1dce135c29d878319a23c1a697c70b2765347e0918d1f1d523ae268fc439084234bcac58e92880312c420087ee90ff0bec70e47fb802609c23b4c2fb060a3822006c53b07ce347c43f87fb10de209400684b88ecb16642cd86050c0618066e384111cc517fe26b853b0d62179c1f38d1f10fe1fec46f886f104a1b5c25984b90bfe180430187650ed204d4a354dd38b32166c6e984111d41378e29d8ccb0a46330a507c5990b36378c2088eae904f3774413802700622bac73e48279e2a55c477586b10246375c2f38ebb00f20f9c3d485990f6e165c78986471d521ce477e84d10e1e33246678a0f096213dc4138e47001d3aa63d487b726a53a160ac873a9baf16642cd86050c06375c2088ea29c8f3a8c02485990b36102a6eec08f08de17dc571472f8bee0fdc3974db1811e11ba6b8c7131a9323cc4674cab8d624f94970449da74e1c6a226c057267d048e24e8e850f761ea42cc85971daa1a8c72395831e22048c77784c52716006c2eb933f2b01048e78c849d1d0a32ac2578f1d1a92048c43188e3006635c46d881571e05048e78c849d1d0a17b40918ebf0c8e0f9c2cc859b10da113423a8ea90822015c6ee933f042a17f44644f1d893a10ac7424f119c8e048c75f85950b36111cabd8ca09c8f1274742957d1b6255c477784cf1c8e3c0a24ecf1108ca1eec3d486a31daa563c7778cab1e3a12ac0918ebf03e216540ef859b2b2232846698475093a3aa4ac98aa8ab231eec3d486a31daa563c7778cab1e3a12ac0918ebf03e2077cac884750932126c7548aab2b27562c07755918b3655ee24f8ca29e3b563c777957b1e3a1ea43db958309be13446d893531e05560e2cd8597193e165466587bb0f523b5435195829e23563c777957b1e3a3c640918ebf0f621ea42cb8f110f06135c29d8cd18eda3342ac7c5990b2e13149c580150ba24aeaabdd57b0bee563c78183f72a9e1cbe9c9872f2765563e2fb8cab03da077c28c84f71d52562caa28162ab1716642cd950c8fef1fdc4334d71ab16) (ReplayFast.packedGroup 6 0x375e306860f0f81374e10295209b9f14a49764dc98de60c726e2c25f2825370e040807d0f1937062d394eb090136f60be85569b6f1ed43d786c9275d32de2ec85d30c692a86550842b083e4822550cfb108263e8a54fcaa1153e125c2518cb6953f2a8454f8495157d36ce327845c9543128424f8493154136b630a840c9b37016c0f94d85892e31da6c1c4ed09e6431a6bfcd9b1afe36142128d829aff366c6bf8fa1083a3e9a6cdcdad1b0a366c6c14dad9afe3e726cdcd85086e48126c1cd83244936162158d849b1f363c20b84132505363e930842924a1361e302822e9b0b10c420c924c9b0710dc20f920c9aff35fc7dd84171f5935fe21484131f650bbe17982ef037535ee1d693309af34e2494f82409aeb166c06481f29adf158c2d2487f8a4621fa6adc8b3112535662c6859119cd355e1d493469aab1a142f04d4d8af2114469cd4d10b6e075c0ed85591a6b1ebc95e4d2f8d7a1ba2690c08104e1243e104890f2a4a165ca6a4d158fca4daa688c21101e5336e1b881e1064d3366064820f2855334610194ba999f08141ed4cc7a566058265ec34b02c9323e28d89052952168a605c1f903352c960fe849b2a452ace0fc819c918b07dca43487f8f9e542a397c6b305b501c603884210e5e378c038482789ee551a403c41d1cdd1cbe30f84b102361cbc30f84b10236209cab388c500e239d4403887e941f0c4439748c580e210746e6487f884a3492413c41700e1201e2fc84a90f7607b40f387b70072015418382fd04420cac08c9397298a08ea3fac4e509b23b9a3dfc1b70ecb1e142c44071808e01c443f84310c0316642cd86008b77004495d44af8c3e1a92038d58b1b92015403881ed0f52077c3db830705fa0c3440383db0656391411d87a90c3e09441e58eab27e635ea226d355024101c6ac58dc900aa283c03885cd0072088425788070c3e12c403885cd05e21d9407e86b300720884559815f1ba6355c47288e701ee235c16e844d06a237ba257c61f0962046c6e48a0f0bce0cc438885bb0626561c3fa83e90d62137c36d88e511ce235c25745bb8f7e07c40f687b705ea0a2419582a6895f16ec722844d1bde12bc755444d84ea20447498eab0c8e4b1a038c61f089a372402a88c50eca561c41387f5100e12c401c938d28860a4c17e8a0f0e221ac417082e3164a179c26f86db1cc623941f585fb26a24b2c01285e104ea01c4130864104b637ba592c6b101fe17a401984dd2ac123162268dc900aa07b43db82d7118a2c3e1958240957303dc10c88c905ba190476b4a19867a4e32409cba909262e3a3b2c5990b36204a2ddc5bb008e1d922ddc6030c0a28646e985bb0862057c43f4ab38602391250cc61f0962180c30285190b7617f408d81ed03be058c462c33d1189209eac58dc900aa387a2ddc61f0b7612c2409ce0f082236f22ddc1ed03be16ec08d81648feb16642cd8dcf08223a6a2ddc61f096216ec08d93928b77209cac386032b163a6c0ab8b2515661fd407f85bb0c3e0494409886714321ea43db95431ca92ace301860509ba137c3b29543141d1fd601386050c06562c6e480550c3e12c401780330fea1d949a88a0b816201ba413c827141528661fa8764941707b43db832b0c0618142fe9393118b562c9c68dc8904f181430185fd02ae21fc41384371d2d21fe2cc859b1a56104468a48278b32166c20448078b32166c71384111b811fd62cc859b1ab11da610b82771b0d17fe040826e896317fc200c123080212c41828d090f761ea43518465024616543db859b1d163894737869906221cec748871119791c3e21084171cf112c60028d55060a12c236bc647119112c66ad8d7502461eec3d487b704a21a9434d83110e7635e43888bae895f085c2f28dde88031ec43d484012afe100425783110dae3c8478a877309611b5e36b876d0ee21fd236bcf130ede0c2c72944af8802001409187bb0f621ea40ef81e70d4a12bc38786d71ade3c4c147828b0d360f747298dfd06e6326463883cb06a21da2387c7bb03e21ea40ef859719e61a6c6ba828f05160f743c68e01191d1b5e36b869b104d1b5e2ca86d6895f1eec3d486a502461edc18883050e76077c3d4931d095e1a6c7908e3b0e22302c1648c9a895f12bc2ca859719e61b5e67b855f19b512be7898f151c6a1a6c3888cf8880336b46d984af1b6e1db43d887a90f0600146aa84010dae1c3c2b18807015e36cc09187bb0f521a9434d8c09158e0b0c5d848079b66048c3dd87a90d4a1a6c59b470f9b66048c3dd87a90b2e1a9434d8cf28daf36cc09187bb0f521654352869b19ed12be0918db30bca36b459287b10f5216540ef81e70b2e0bf41868d8506e206ec6c7878904321dccab38b0f1b460d441f486b51b0620446cd864705064c0a200cdad1b6600146aa81230f761ec40f887a903be0a3c14580b11b1e1e243c686a507ba1dcc34d8c99186e0aec56340ef820e1ad4424400d832e0262002c00502460034200800d000a20446c18ab31b5a03bc6db8cd11a42365446d85fb07ee202c6cf88c51a2103be0918ab3001a023c3dd81f10f52077cab38da314323654aa186a31b3e3444077869901c2282a200c45f199d00360918ab30bca00144088d2f001a55c420086d702462acc0028d2f001a10b42574401895e10b420044afaae212bc200870f1572)) (q (ReplayFast.packedGroup 6 0xc148658dff11021ebc3d382cf05e23b6c1ee8eeb1dad3b6e2798bd89a630b746988846843f17d48fe41778bf2087c0bb8edb0bf6187c3da87a70e7609ec141869b07b23ec41288b85175e0cd43888b6f226e04f4701832c9f630a0c8bb842922f53b6e2fc8eda9e3b0aec5e04edb8d361e9c30f87b50e76301c34d8ed58c5a2d3210fc5f91daa05dc7d882770f5e1e9c3c283d9043e43541288fdd1c0644b210fc7a70f5e1e141ec85d30f7a1eec16482cb05660b1476d8f1d14a22d5c0bd94f70406031c13481f3043e4aca7d8c61f0f6a1e9c39d83d92402460c38882511e232ebc1648b869dab05dc30f87b50f4e17e439d87af0f0a0f647888fb11daa3f747ffcf1516993f76124825121c53b562fc861f0f6a1e9c39d8f110f5e1e142e98e0306e6060c0bf8ed504a2094c7c2803929413ec60cf8fb10c520b3c5f14fb196822d441be8b3e9e2348048c1871104a22d3a786c1d703c603b2779c203036d3bbe3d38eef1de63bf617891169de71ebc3d38f111e393bbe76d8bb107022dd276dc2c91e3a4fa45c4838116e537fe3d787a716a237fc59f8f0d1dab2d446ff8b3f03ae05ec1ee8ef29bff0df41c18b4127d22b2a32dc057081905de0bb8fb10d3e1ebc3d385fb0bf21e1432d8283169a067c60482491dde1dbc21490fe8cb71ebc3d385f90f0a0c142fd85cf1bfe0a1413d8ed50cb609247ee82f11db5196e13d82850bf61a7c4be897b1762196c77e84291fe93bf618285f90bf6173c2f182f11db6181421491d7225e41cc8ae8d210d6603f41a788489db740c487390f121a2434c9718d210d6603f4431834f01ee0b7276ac5fb1c0610a48974dff860a17e42fd869f0b9e2d3412482531daa40c487390f1006613cc97193cf10ca43ac46b82f12aaa37fc3248fff21a13b563d787a70bf21e1460487bb1db63b540788f2701c629b276dc3050bf217ec3d787bb0f4e3b547cd8f3b1f123b6c01984f308c63bf27d8c69f0b9e1ebc3d385fb0bf20c143c28fb1207a09dc178904f222e34847ff846aa22f1ebc3d3837103ae05ec1ee90d5058232641c58b14a1ab2ec41c38b84a09f413c8ac9141223e4b8c35980fd10c621ac07b881705ba0dfc456503d8f5e1e9c2fc8785060a17ec5a6819f04920d3c777911721fa40f497182f110c6435407b915f8d6603f416e4eef8b9e3bba7d8c5fb08524752790c68d1b59380e2e785cd1c053c7616482cb1e320f741078a5f071628da78ccb8907162b4a78ac627169d3c4e5748f1182f63c3617883709e0f10c48054f03840603b277ed3cf1f193bde07e872e9de72d44565838916813bbe1788eba9dcf0b345f04edb9f361db47ca4e1f919a23bc38b4321a45210c47df419f98122f44773837d27d22f820bbc177033e0c84141828120410c867fc828523d5067e0cf87af0f4e387c124910921da1a6c2fc87850641387e2e787af0f4e17ec2fc846b0f0a387c1788dff8f5e37fc1b7837104de061c3468db2833f173c2e6819f1d7e380e14f823f003209ba0cfc5cf0f5e1e9c1788ebb1c06067a75dc7af06de0dc414f808904dd067e2e787a71db6387c0cf8ed71d760a7c1364ed787ba4fa477382d1041e3b0651c8a65070629c275dcebb0d3630245e8837d17c13aee8b7914f06a23b5c5e8419f84a617347c79443053e067a70fcb4d16a22cfc75d869b27d247ac1be8b4082ef1e9c15081771d820d3c70f8ebf1de60a0c87682491ddd3bce04085e3221218142fd85f9244e4a1418282f107c642cc8b780fd25c61acc55c88629ddf178c87691eb042a18142fc869b23da0c14178897d176241e48af865b01fa1acc4244e1f8f4e0a847608e1f0f5e1e9c75c8b4d16a22b2c34d91eb07122d0417883dd1dd7075c1b84ec18b9e348475f8ec11c3f092488490ed0d3617e4190cc090ede442a150c7af0f4e380a0bbc61f0b9e17340bb823f0d1e510c02c8061091611846bf41778b9a1ebc3dd87a7053e0a840bb836f06e653dc1908e1f03ae01fc754801101ea02e20bbc03f1db61e9c14f8ebf1d82094c3d787bb02ee067c773869b229e3ef476b833b1d513b9e574951b18113b5e34d82cf2ad245ba0cfc2531d7e1ebc3dd87a723d63e3c34d8ea9067e18b460341779db60a7c75f82a10ba61ef43dd80a51dae067c0bb4edb8ba217341908e1f00360bb20bbc1771db63d920bbc7bd0f760154012815b027254240bb81189db73ef47b6869b06a22f4276bc7af0f761e9c7c78ed5867a3aa2760ceb91d753afe75f828304ee453a75fd1eb04f644c275dcacb169a2d4459f869b070647aa75cc0af27764fa45c28a5105962d02077c3e901dd32ae26f8caa9d6b1ebca7a483d84fe20f2175c5df05d5323e2af8c8e9a4f00cc6934dcf8f8a373a696c5eb1a59392e0148e4a8f27125c3c94eb383f25462755c523261d3aa6a9d938e9adf07e46b7474387861d0a749c03107e93a162f692d49cbb179497f4e5984fa4d9272ac20b29f9394e1cd94809c8f1254a0a4e458ace503a71dc58d2535378e13f8de29c6b1fa498e4d7b807235ea713c38329a538760fc94849c1315f4a1b4e07841a519a700c57f28c937f61f1935c9083085c42048618fae21826fdc0392661100608d84009bef03249c34def8fbe4dba6f4d14d052a441a6f2c1d703c603ca6f1c0770c92096a6efc70929cd37762f8872d2761) (q (ReplayFast.packedGroup 6 0xadc5db5487aaca0b1c1588b56a90b0b7c9755481a29a10c489d546f8f4e4e761a3939ca8d704dc27f54698f4e1ed41a4873aa77b4ef42d34fdd94de0b147ee5467a64e1692a32d327156550de5d782c31589508e795901f08624012350c49f0d4150762bc85b0a83351a424054158ade0e247884143828613225f3c49f177e1a3424a8be6a757363c91452c185be4b029b1c1f906fe5062952c5590aa606049bd50d38fae507443050d18fa616a2054c07f0ba602a49d546a18c4e1a8278ec1d10901345e9b192a4843f345c10f8a6d1e3a2f825e0d0d125ce434c5f082b51781503e249915c8d4314b435053e7892a31da9e1c36903e51a863e986a10b514eee08981f2a22737a434e9113052a45529d3c7730ede4702663c5d3198d100e3058402a71f061c0bf84c8a70f05241965015883240528a3d1552282105c8a34ee7a0523b9c805525f9f8e48fc20c925ea49f3ef49138419249d4ae60fe852d0b524ae40734ecb8c163b2a9b7c3491db54dae425831ea6cb230c44485a10b5215740e39422a2df07dc1c488eca1a34b9c8698b4ca07b031ca2a4f21aa4e07ca773c417202937fe1d193e89af335e4162903c9af328dc1658aca961f3bf48b78b4d14da0adc5e04831922237fc5a68ee714d90a7e20680cf0545067e9a080611e4105de14f819f0f4e05dc9ce891125ce031c75c41ab970a0cd45b7417782ee067c14f8b0f0b9a1e9c3da81ab122203ac07492e7006a174c3de87bb1af23b5c8688081106135e648887b50f4e00d42e987af0f763aa402a80a12a1d2c3e14f819f161e1e9c9ce8d789fbb29741658bae9af324441048fdc961f0a7c0cf8177161e35e29aec4f3062e1acc40a4b0f8f6a17343d381aba63a3b6c1028efd03b200fc05c81ab05ea00645874d179a2e0b2416582b314e93d3e9ae8f8304923d3a9aec253048e43826bcc19f053e05dc97389110ba61ed401f830b05ea0824a298d78a38701fc8e1405380a6145a976c62716c13bf697682cb05660b1452549119dfa244416482cb14a14d560af85b8a5cf4b9c16482b3058a2d5a9a9c18706e94b9e9738b85055e2d7a9a0c061047d4cfe63c849319214c661e98c6b0e354c3e3798dcea54b3f0c9528fa2a1a3078c86882a2a5ff3edc7e484171f554bb69768a5b055a29fa976c2b105862d7a68bcd17152e0abc53f52e785820ab460f4efd9dfa244452d52d58d36489a94fd2d5253d4b868478d8321994b5634f869d21954a7e859869b21614a6e3d390eea4030c8c0f951ff8aba1e0a8e1c1a3017145be8b782b905a229828c0d2f111c545be52482bf167545760ff8e02a2b30be419551378a625392896c881059e2f5c1fd8bda910322045a1511fa8de16a2877c2110cd543461b2808928c122061fd8b46833f22040cf81770bea17e42fd87a70f6a0c041858b4d0e76301c86891c5232241bc2798bf091030a7c44087a72739220614f8881033e05dc2fa85f90f6a1e9c39d82f519b643bca299117066e0cd45a050ef8d3a46a26bcc7bd0f5e1eec3d38161272a35e48775117978e0b3c59e50f183f21272877c1e92566020415141ab83b606ac35682a2a1d70fec2804a6fa9c629ba869d0d3057a0b3c59d50d396820ae45db48818bea17e40bb87a70f6a067c180873b238622046038b4d21a30ce49ce8be0910317d418085f9253222042f191c30f4e434476d830b05ea432c8ba803309e6558c14b8b40a1a31e9c9ce8dfe833f067c14f87a70bea17e43da873b1daa301a7eecfdd209f07a40764f15884a10c49074f11a7b24c644304e038fae5234430419f8bea17e43d387b5053e1cec0cf8e031db7083c98e4e038c4e336e5f182cf169d067e2fa85f90f6a1e9c39d819e91c31d2c9e0429f860205da10fc21f057e0af4533421f976e0b4c530419f9e2a0b443148a6e82ef05dc10f819f11c209ec14182850f4e0f642e787af0f6a17e42fa873b23023ff48998d21010209bc14f90ef048a380c5c28f11066a2dbc16f8cda9c070a0c76d48e182ee087c0cf88e0893b14b424e85a891c31e9c1ec87af0f6a17e42fa87850e7623845f08c09180e380c1e5876f2389380e2fa918106722d32470c7a71c061e9c2fc85f5209e0f643b791c5079617e4470504f8bea3b6a0cfc5f9033d40f61688a389fbb173c2e687bd1e1a03b46ba80c70d1d3ec6379871a81371bccac440978136000404b4f19a7864b8a789c05726e93bf616382c31709380e5a88e03059e4d045f24eeb89362fa275cc20901e537fe6ff8a67059e29226ffc2d105a62d020cfc7af0f4e1e140cf4d31a74e16a20cfc5f50bf6173c182819f050a0a0c13d8ffd23fe474c83f91331a420bc41a791610d6603f4698419f860a17d42fd87af0f4e3ae44708eeb1bfe0b3c604819f07123c4a777c17b06e13bae8ff91d320fe13cc5f88edb8d3a47a275cc7a727cd380e5a882d114e123862fa8be117ca1a748f4876f2505087e0bb821f0bf223842fa91c307961e9c1ec87af0f0a3b6c1408277205245547019113048a3ae478c4edba3860f2c3da87a70e764a645f28be30da62f6276bc0c7054523863d787a70f0a05dc10f88e104ee0a042e785f51dde40a48aa82c51dfa3482470c1771dae087a350c8c111c21a8276bc7af0f4e1e142fa92991dae30240cf82f106e2075c0bd83dd15d20e245f04ed78bea) (ReplayFast.packedGroup 6 0x1ed409e93f706592ede29a9530976b0d2c1744b47968e2edc5da82b503fe1f5c37b8bb90b5252ac4cb4bd789260fec5e6cbcd0b512f563068638976f2f5c2498bb6979b53aca2b4bc7867a4c225ded4d3290d2d1e5ed8b47056a2ef25e2c0c1092650625dbcbb717ae2f6ca5d8bc685d30ba4576c67f02ee18ec3534ae19b1e4eaa174c2e902922f0438ec34707bd0ba6a3782e902925282174d46f2b3214aca378149291a31aca379599029205dc38e82e9066a05243da8bcd1d762ed24d2c12b02c10ba60bb814918d651bcacc871d05d226940a481ff05862ed43798dcf1789269633f867d029205dc3da8ebb15d90ba60bb81490e3a07fc3e787af0f4e0ba457089a5179a1b845ea87af0f4e47fa5eacf1106ee1e125dacbb5056a2cf25e6c67f0cfa05240bb8aed8bc2262415a895e934b19fc33e89a515da15b4788837706f656145ea42e982ee1ed409e833d1d760cac17493af05be231c4a2959310be0dec430471d8cfe19f43da898f0bc23aec5e38cfd0f6a19fc33e898f0bc23aec2c6866d0e3a55f45e68be50dc24a6a5e6c6d31c3d1c763da867f0cfa263c2f08ebb178e1bcc5db868117ae03041df87cf0b1a19b457281f90ada4e9457088bf11762f9438e88cd2b2a2f6c5e6813f0e962f7425e851707f2124c6e04ebb867a3aea5e2d58f178956660a4954698d705243d3939d178123b60fb838911da31ac5ef4e1f8f8a2edc5e68bc7077e1d243798e1eab2f0e8c9a5559587325612aa3d5471689561633e87af05ce5612ac9c98d275d13f61fd84fcab230764289558f815e161c35384712a7e03c24c9c3f107da20fc4c954ad85ce52b2ac4d32b044200e407842e98cfe19f417493af274a25120a2c32b0652051411f557d82f60e5cabe4ae1ab12373c3798bc7282a2b82aa3d54717b156265ec941515cd5616abe836f030609baac1c1e901e956060f480f2934b26942f0557f83ae0f72abec67d0f5e0dc41b982e704de00849d754498ae25122abdc203019255a605780f2aa1705ec1cb94c985be0dc294dc7af0f4e0ec43c2512daa6e1d241c1911792021de2701c5911c8a1d1c6aac8a91219336e17a878497f715c4713838302de53225f4c60d0c692f9e3448d5497c708343354be185ce0dc25efc7c50da61c5a4cbc13721d51c76479871d0d96542a440c6272ac92136289850f028e10323eac3f107da143a399c99f0bc10c7e4cb85e085d326442f041498d0605dc3d3946f106208240a48be105d2300418f8c070a6a19aa18fc68d0d0605245f4946f106205dc5f082e918020c7c5fd83fb0d1610245a686391daa149419c9257233a057c39942e98d0626749b3868d17d21a2c31c87a70cda1ed424987d703fe0ba45fd852107f616a445f88bb1142220c37a84811796074487586f12ad2301a174c1ff0fae1a343418be9092626749b38b4d0d1618e43da813f0faa301c76a8339093a1bcc1748bca82931a0ca37883102ee1a2c31c868d02920c7c204884d225a0b3c3158bd7092a4932426c68b0d1a1a0ca37883102920c7c20481770c72213429a929a909b22045a1849519b63b54926431f84121e9c0e3c5310cd50526701868302ee1a2c31c946f0f4e1ed40a482cf038e2f8c1a5884c838f1a34a378149059e2f5c5ef862b05262f9c34181770d1618e418f840917b644b40e3824f1f6600e41104e4785c60caa0e3c6f10a5a1f4c24e871b038e23e44448e46863f51bc0a482cf17be14b43e9862b05262f9c70186831062082406387bd0f7604fc44a957b222e0cdc3798fb1093a23bc0e281f910962b9418f94f902f2088ca30557b827e1a0ca3788310f6a0ba6174883f0d8e55c619e9452829351bc1498be71c061a0c0bb868b0c721a343d387b516822d2c5a181ff02921f545a3852121a222fc45086f5222e55a61a293db0d7a1cea3eac7a70f6a04fc29987390d76144a0a4cb4b28de2d040ff87d505262f9c701868302ee1a2c31c883119b63b5429690d1117e22ec47988a72aca445c09e82e9169607fc341868d168a052429b9568aacb0cd47d84e03a8de1a1c34581772aca1784167898e969315e42a9484d8dbe1cea0a4c68702920ba441f8b490d8e0ddc97583311c050ba6343868b0d1a1ed40cf840d1dae0cbc00c82e904e11c7637b81370f5e1ed4450884d0e393aee171945296931ed40a4883f09521b1c25e832f16923aec2af8b3f0e9605d42a05569969e2d1c4408ed50a4a495a76ac6271da9536695b85148e3b13fca6c84a905ae1b2238cc71d0f221c62ab2c95f26cd29be5378c06aa8f0ad45dd548da91a2d2aa91c3f9110204fc299851482ef53d40bb552186fa1d24a8dc6d30ef1534e2ce94d309260ad45eb551981aa07caa7ec1f9147d53d62fa86a6a1e31bcc3e790f0a8cb51942d141438a2a050c28754e7810a09ba5e2cbc529ce0abc1568b88a9cf308c1608b62978b2f145a882b517c9538e93b9221082e492aa6ac55b03c2145aa69cbb909262efaa5dc0c1283304dca0c54498ef251240cd54b3a9661deaa0cc3fb0dee5062a50cb4f17c60ad45e1548d977e0ad45ef5197a352465c20b91889b1f363c920841d2421521e2498b42a87718b422053f7a8864fda2c0c581287529863e785a885870b0ca438a6105820ab453a4a6194ce0ad453054878586292452582af14a10b0ea4382c3059a))))) (q (q (q (ReplayFast.packedGroup 6 0x57ac858561387de0fac23356118d76130a946d28d248143ae378852521d5583e2eb8fe4ac1b01bc0288057091d565ea3b80b7015e565c418560b867a08f2b04c05700dd581e5cd8627173158161d9878aac070d241ec56018766161c09780b7037d57fe1d7878aabfb0d2c98455fb8c6618c4991407180e2048aafcc20d0a6a57de3f1866aabeb1f8435555f38c2218e2af8cacd15b20af456955ef84a2092486c556d8c1a55b2568c37d15a157b61d0934aabd7421c20b90968c2b0fb430a5503811a3784a81802498b32b4c5c4838316e52cde1be8b3696132c2462c55b18fa61f2464c4d8fab6a56c266dd5eb0f5e363c1d782090522336c32880f31bca031c0618c7aabd702c46c755ab841204bca9381b6a32f465cad5919108264672af4c24504a2441aaddcb61057a2e1a696c02f1a593aae2af8eaaa6331f3498c4e478e06391aa56c75d2959515e33d94569d771c0c75d432d8eae0cb22c0c7510b014e1e3849386a68318749a052cf87da4b3a424c2191091568e3d787a70c1a56ec3c2405380ae014a6c7d5a31bf6363aaddc6e72b75067e30b819e8c2b18542f055e7848a094488755e59436288c2558a0ca49b4934902842124494936216841524994ed69da9366abc7015c6d655e1882a10b4213924cabbf4b149ea84e9099e42f2aeec41308524772aedc3f5116715cc4598864abb3022c2a88188abaf2d54566837b16ad4a3694684dd2199575615a82cf184d574e1d2949caba30ebc9cc55cf901a573646e85bc98a70cd45b44c3f987e0ccc19c8c52ab9746e412490deab93185c11e55b5ab6a0ad41678c30ab8f27841bd895898c32c741bd8c60ab6356c45c155b3ab662e12ae2c60d23eb17d431c4cdb8f5e1e9c17e8cda9f73469c7bf84372371324e8fa8fb8987f324c19b8c3eab872e0c5b68335175557060ff81f915a54986218841924c1193603d864c979f2f64573837b179d4df610783a526f956fe95993b6a0e32d6c5be82bd173141ae832907109b641aaaded5bd09e613748da55bda32a137c8c555bb8dc618eaadcc1f70de256de19c924aab472bb41a595a286130c240b155b599220ae460e55b396ea0dec56c55b197520af45ae529ba53656c44f882b9135d56c616782b513754a6e4bf8965057a25ba635d29b18d603d46ba8fe4ab4b528c29b42a18f5e1e9c3c282a10dc24eba0d5c1ab175d52068c48f7b086246a27b2d4811ec23d9c2148f64a903520421b95a4ab5f56bc7cb8f8908523e3aad7d5af086e10c48e655afa3a610ac8f455a7a56605a27e0c4cf09ce3f02881c04d0096440a6c7d5a71b1e4a6c9db55838d8e560aad6d1fd08624752ad5d197085210748c355a98f7a1eeca8484c4a17342e426d908ca7cf05c42b18c0aa67f4cfc24f93e6ab4f0c041838b42ab4b10ac89f55a38f4e1ed4371873a98db11442454b0998da0df41c48b0898db31b41bd8b32ab4302c423553b5875e097c17393b4ab3f1d1c0b885690a814cf60588d1098e70ebc3d787a70f0a53ac37093669673387499e947a961b2ce41be838916192ce659c837b18e5567651e8a9aab371b4c294856b27ad56667f880df1ef508c60278230947b28f451f8383151130ce6198ac0947b0df41c48a3cab2b14c40b25593872a0dcaac7c1ff0b5156163d787a7051e1e12a37d46f00494e763d7939d29d64ebaac1c117099156067c38419232955f60979384aa8f23343b1871297cb0b7c5f28370aa471bcc19a924aa9d70ebc1504403809e100aa6cc1fd0f9e128424e50f1892643c2a6ac40700c5534ea6994d905a65352a69d4d3157d30ce61982bb1925536664882bb1861535615f8c1c954b124c5524d859b0a2a52a69ca7d057a2a52a59c7af0f6a5352a58c3ef07d611aaa55c4132335528608b883ea91b15bca595487872a0b7c132546f8f7a1eec08793baa8cf0844a13511fa23e10fa64ac7d107a531665898c59070632527e3cfc70d3e1a6c7de4fc79f761a747e354378192122a98cc7cf0fa23242925c7d1263147d68fa842d08723e228fad1d3085e3e5a7dcd1f5239e10c47c94aa195423ee49108419249550667dc9221086249da5f4c5f117d14eae30a8408a09f0764827468f8b9a1a3a62dcc99162a0e0c62d539d875e1b849cc53638faa536294dc1d92b0547fe05880f098f70a441b882728d1f173c3474c43991231eca0c8c42a26b48f494b841724b93f8e03f807d03e52bb657681490f4e3f8c341939d1221294e52c849314a53f9602d840c9fc72bb43d3939d05853c7637883fb1e3a14027eec62d17093bbe328826e95db05dc5768eb380da0882576c17715da1e9c104932b2a0e03b470fc0c7178137062b68f10934b4acc4d280249b1f0c2c1888b4299fb27d44f389eb13d225344ea87c50da6164c378912c98d7075ca584be583c20caa5eec1d92b01214e2b7947d17ba214c142881d26c52f761c5947d25561dea470c58d11c235ba5edc3f12a5a28a25e6c56f28ce3aca5dec27b1fc92ed601f86ac968f44d47f14b438f5e1e9c3c2432d872e0b9c77742c1865a27c4160897e865b0b14164896e85d33f74a1b414985d2052468a954702920ba468a8c6b0d020b0c33f8bb7291a2ef4104866d0f6a149c5da832d16862d1c09f853329ca2ee632d8168968719b43da8b4116762d0ca9181ff0fae2f32196c2090cfe) (ReplayFast.packedGroup 6 0x33742d58cdf0fce16b610685b68b5716442c785e30b563384661858f0b1a164466e86d3287a338a2d5c58f0b1a164466e8f1f09462aba043c5930b1e16442c6808708c616b46538cdd0b5621ec66f84a328ce2aba43dc58f0b22164c96d8ca68b5b164c2c8858d0af211446544087810e117c2318cb30a62164c2c7858d196235840718ab701923ae2043c531196621ec2d68087011611742f1858f0b1a332c21584f309b632d42818d36996b078c24786810ae6226465a45ad9966178c2c7858d0b5a354c2158ccb09e6136c69bcdb51a6d356e3da84830a2d354e44c85731966164c2c7858d0b5a32c40ed8503091e1a0465ac41317aa3a9a043ccb30b26163c2c680870a6232c2043ccb50a06021c0f787bd091d021e6598cb50a0a140c1f785e30b1e162c2c681f3010e14c466584f30b16104c2158d971a520434a5b4cb5996a32cc43d83ef0ae622642f185930b1e162c2c684631aa6136c7768d071ad614c465888b708aa356c28b92b7006e413c69b80e1156d356e284848503e5354e2c7858d1a9714c46654cb58bc617bc2318cb509b63bd4437886725c60fd40188d52996b32cc65a85e31132163c2c68da109e6332c297841328063a6265ac5730bc63bb46d784db1dea21bc7084cb390f615cc44c85e3196a32ca6a0c42b1a8d32d62a5854507de164c2c5858d0af215f42288ca1197613cc26d86d31dda3bc46838da1197222dc3b787311c9a375c17b86c90bc132ce2a5854510f60fbc2b988990bc6164c2c5858d08be15e42be84511d0634147398e89194232ec26f876f116e1b4c6c98e4119720bdc39886c911a7375c2f048b78c1e1c042f0487b88ae21ea446c7db0d5121ee2f185930b1e16342298cb10a5e160c64f862f99661b4c65a4573916e15ccb3c85e31a9610a43178d611e3610a468286990bce164c2c5858d08924afc43d886d086e1dbc44588d51a4639042538e5d006a06d406b8275017205740a78fe28c5f22dcb3e96790bc6352c21486990bce164c2c684371a46057c6ad8e230e22094431788d3111a597245bc89915c515ce2b988b711320fdc6a048b7886e22642f188b709e20fdcb3748b78bc6179c6a586990eda3a3c45a88b711b223ac9854573acfa59e42f18d4b08521a642f38e7b0ae61db473992bf1cce10dc6918dbf0bae3c2cb38567d8852226420e84371cc259ee1fb8d28acf310cc2148e77113210dc1fb8d3c9a97352c2148e88acef00fc05c5675883a3982b39c4371a4559c62c785910a0654342288cc29a8310dc6a0566faa8a343a2bac8b50ae959b602092ba9a9722641fb84371a9559ae3f185b0acd336ac2758efa9b4f138c2788da69ab7015c2fe840f1b7e356a44cc5fb11314afe3238449257e1982458c44911623a3ab33c4090cb634f42818d36acb3170c3304f1b88c6399a785c4d709e239ccaa58d92913322642f1444b8b26163c2254e8f8b1e16347474ef58b1e164435884b2913317342fa8ef5085610a421384131a8e3c047538dbb0a063bb42c886b10b1e136c2598899102e055c6d780332ae53bd62fa85cd1d06107421b84331cc2348c73b8dbb0a06356e739858d02ae057c29985311b26388c26f871119a915ce2c785910d62135c2b98d5b096515ce2c7858d0eda135c2b94ead810600926a7c58f0b22136c3588d4f11c53a3e3b685729b6b055c6d04d4fa7fe12ca224c5930b1e191c224444b80f2112a2f1d6591b6a599c7478033085610a421384131a9e3c6c7858ead0c2236ec2818ef509ba598c437886707ea178c299863aaccf2bac6a784371e3659962f98ae295d700ec57556638b1e164407f84b4916321b4458565b821a0092b2cd65b1d1e0114b2c8f0b257617cc2198f1aacb3055cb2c56618a62329ab2fc7e70b61597607184a6acb359646a7565bacb2353c21381571e15596621b842b1e360c6474742db8d6a0b6ab02c5872c09595e3ef83d8acab152426484c50e025392b29c06b26f1586e299961aa1a707fc869565180720154037564f878a1bfc3e0461d80c21872b26c20d0b6544e631986310bc13d8689c913f084a3d82813d0072022105c813461d8c3a1032a76c7050a290d9e1b394ecac8f1a0c96c96470549592e2ea85cf0c75480690092d881970064065824125b11afe36186bf0f81592638087c10d86145ab23c0cb04e14aae9ba86111fca018496c435fa5560d7ab22c7c52c871d24a3d92ab0ef1590635c86b70f8158fe0fa838b01260672b1ec7470aca1dd29f3c7e125e938c61b881190eba1d5c2614e2d87124f9a37dce311c5a07ca37cc6fb0df2178287bc7d90dc643dab1dc7e506924ee2b1cc3472c6558de8d791bd09b64632a95c13d041a1bfc9ed834502ca0bfca9551378e1244dc9a09635867a4e1ab19c2110fd64c72b18c34b0c7958be0f4848eac5b1f9c355562b8fca3b6ab14c7d303fa12942d456278b7a525c04b56258a1a017c207561b8dfa14529fdc04127f5565eb118b5f14b60aec5c24207ab2e161409794772c3606fc1d182071a2220c2103c2070b0a565c0f1812f03715606ac091a0ac47588c16982bd1495588e5ab82bf14a15886a3f82a90d1a4eaa0bcc7e30a6a16d2096c12d02520f1c9f081f302f251b2b0fc02527c20154154561d970e29741698baeac370eb4b0cc12f037d585e1f783eb08dd585609e8160abd7)) (q (ReplayFast.packedGroup 6 0x4af425184c5080a333431a8c6a913b021c2f1858f03b657dc33587e70fba1b0c06487398b56128c6668cf10da633ca361c5930b1e18bc64f45ab954e2aec3698abc8983021c44c85e30b26163c2c8858d19ba32c42d58407080a142c36181db03de0324066848501a62adc61684a319d61ce4260846b007a00d444e44c18b1a163c2c88cdd07e2162c01284c1021a17846658da7120659a42358589016e0ac45fe4739a576163c2c6859119ba011401d889c8d87164c2c7858d19621ce495e859119ba16ac285840507e2021c2b988990bc6162c22985e10d86332c6358639196633b43f087c12c9e2e941e3818d18a208946164cb38b1e1634665858b0da614ac6778d0b0fb61afa635ccb31e02117c2738e828e73163c2c6859119ba16ac28585931962021c2b988990f4e1a046658bd50b1e163439c8f010a5633b22d5c58d0b1e164c658859119ba0fc404385ab091e1ed4a7245ab8b1a163c2c98cb10b223374043889903d253b428a87b50e0212242c0c4530bc1021e2c9858f0b22163404385ab0b0233746588c6b0a061224a1b8681156e128c6754c6b810e16ac2c9858f0b1a1604658859119ba288469c85731132178c2c58bfb0a0e101c2028cd1257a078c0ed81ef0192033455b84a319d635ac63593231b6935ae2c9858f0b1a32c46b58d93257601040dc858719de1b4c67687e125b5364e6c98e7309e636826c9c4db1b2535ae2c7858d144251b243dceed09b6137c43d4cd18b1a16042d5858f010e164466e859319622fec2038509144234e42b988990bc61ef43408ceb09462adc6ea8d751ad62cb4a4d803919a135ae2c7858d0b5616042c98cb10d0233ac2518ab71a7215cc44c85e3031635aa6eac2031ad7336c635c58f0b1a2cb467785890ae239046594bfb8912122c3da81e90a2d16062c085ab010e22642c8858d17f637541f88ddb18d635ac6744c6b8b02021c635857d1c4531ae04385810b562fec6ea8ddb0d021a243de85910b1a140c6df8ce509462ac41048c6a9bb716442c692bd0912078c2818e0919d137565fd85810b56021c44c8dd5196a0fb466080870f5e156c2c085ab17f6375465a84870f7a101c28485550b1a376c251857d1cce2b0a6edc0870b021a042d58bfb0aaa16342be8cf69b27137c6c94dd58aaa16442c6857d19d12fee2c08d390b56021c44c81c90b2216346ea80ab1bb6285c29b8c67069639743da87af0d121a045f38e390ab633943648b2b03c2078c25182d709162ac45fd8dbb02364eda72ed2bd0912078c068855b081e1eb43d186110e75376e0438dd51132160465a83ed198216ac69c85810bc61b4c0438dd5196a1ebc72e855b090e1ef420385090946376c733c181030a075c1f68025015a243c99c4e5d8d0216342998cf49bb716342998ac09bab178c44c8573010e16ac69c85811baa0fc46ed8503097a39365f384889bb716442c68ddb1c671224a1b86811562128c6724ddb8b1a164429b84c727b6313c1a5947f1c66184470d8e37062e376a719c5910b1a15242c5840f0022006402d92bd27f21ef467292cf094608245584dd5839216442c69431196615541f88e230a0651fc308853718ce36fcb1287550e460d2cafe957d0ab24e546278b2b023615c45fd8e33062e3752711c48909161ebca5f45558aa615543d794cc8b03164c2c685ab0b2232a42f18d390b0232ec3698533197102ae0c380aa8b0316ac04385730afa16342c985810b2232a428c879f039250c42998cb91bde31dc630924b1c230ce45c64dab8afa154a69cc5ab0b1e163466585ab0b2616346508899010e34e46d5848907da33026d5c6810f5e1ed444c80870b5634e42c68a0919a62f9c25184bd155252cc2ad86c90192101c0eb818528de02b499c8d9787ee11aa6b5c4bd17cd34e62d585910b1a331269bcd4d195d16aeafc85310bc616ac2bc858f0b2233842c18cc30da6338a2d5c5310b56021c69c85310bc6164c2c88c9d0b26164465686d31ad632ba317c5930b1e18ba660c489257a140c20281e30eaa156a65ad4b30911329655384a319991d563aa87590bc1234e34092bc810f164c2c888d31a6e11440438ca5195a163465485e31ad632bc3698c9c994b16442c685932bf232a2469cd3708a2021c44c85e30b26365c7088e230a5e35ac6528cc111a613b426b84f10eda32d474448d39b2e164c69b84511c4614bc6528e1108ae021c44c85e30b1634346d58ee911a61f9c31e4e239c22365c69b845108ae021c44c85e30b26162c2c68cb90e6232847118d0d11a639067748dab89b6137c73d83191b55234e1f788d29c47164c2c68d3708a2365c65c8ca11c221cc422b83ef1132178c2c584ed09ae13c465a8d051ce6234e2a784bd11a538466cb8d3708a2021c2b988990bc638442c9852f196632926cbcd3708a2021c2b988990bc6365c2988e118b2616346598ca09b2f34dc2c6859308a214c438580870bc6365c65d8751261a18f26dac7db0f81365e2c684510b261b4c6504d6b8fba1d443c14d37810e16ac2988d369aa73a9c2098e829a6f163c2c68ccb0b1a163c2f18d3719da1b4c67780870a3215cc6f78d5319153586064848e9aa716342c7879f03921e2c1bb95b7174934de04385330b5532d61fb83191a1e368420f85031b2d32ce78784ed09e221ee74195451b5d16ae2c785910b1a) (q (ReplayFast.packedGroup 6 0x590428586e883031bf4043851309920054a3c86812c1a1ce20acc18102b2071c246450b8be21a8a246c58f0b1a032455b84a325b633aa0e3c15903b6071a245c48b1a823a0a241c7ad0a1612120c0c15903de162c04381812c8207a40f184511c1212241f68405090614cc37e87c10a261d642a384879146119a241c0870bf21ba222ac8d51be1101e0ab8dae830305640f480870f6a1a2434284870a2a145c1f886bb03021cb4451852e83031ed40ac81e9090e145c04386bb03c6382437485f7113105660ac92af091a056422a8c6d080e142428180870b5e1a045f487af0906156c0c0818503ae02ac2aa8e390d1a0fb42c6857d004a04c454e8c2d2a4a057c98e94d2985b058472a8303161256ba54ec58d2a86119499d8e5529a516be299848c891710a4b3944559a9a05660ac8455257a16bc24548a38bee17822d7c685010e17e430a445587de05642f1848d010e16bc22a8503091e2f9c44cc5f10a5d224e2f886e88bc71a24202848e8a5f354c214967488ab123429881590a5e021c2c7858d19da04fc6ad848f080a16bc22a83c7031a553467f82951859115604381590b1a163c09f8d5b091e1014246850707de162c3e086530bc217c43518ceb0946189c55b8e831dda1154104842b09ba22546a38daf02165492297c3ef010e14bc247840508a61b942f0452f87de1b945f34159891a14bc04385e30d761af42c7858b0b1a14c409f8d5b2c820f140c68d0119f6314418b81591a05178e04386bb0b1604fc6ad96411a0e137426c8d0508be3432297c48d257a1a0404385d12ada163c2c6870119d614bc04385d12ada224c04386bb0d7a1abc2f14893810e1744ab687010b1e33c43168ba68e03021c35d86bd0d5e1a7c2f1c58f0b223af470d8eed020e12ec449887d08923c5a246c087091a178c3da870110f71aec9af47018f6a1f54342808702861c042fb86148e03021c2608be68bc7021c2c592bd091e156420285af09820fbc2c045af87de17dc2c0448d891a4aba2acd6410d761adc0f58512891b143c043848d0d761ed43ea8be68a1f021c2fb84c18be212f625e8e7708663a0a25ec429084e3c02246c7b50b5e143a043c087091a12f4a0e848d097a15e42608087091a12f445187e70f46178c2c985b303ae08442ac87011946128c54e44c1810e123425e887b0f4a228c44c92bb0af200442d981d90a2a13042064c6b8bae10142d5487b897a12342c9859110f631ac3f18d4d195931ae04384bd283a123243dc4bd091a021c2f185930b2221ec63586d3194216c4335857b03b64abc6574ca18bc631ac36984bd091a164c2c887dd1a6d31ae2c98591193a228e25e8d4d091921ee25e848d010e1e9ca0e484d83020092380c70109ce138c2688e7b0a8a39ca380ce7709b613b477285451df512f60438899097a15ce64f83f70ae6106c21a8d288ae73a7c20f8d3c897b12f4260c0870ae622643088f01098210d443d44bd8b1a164c25e85911952021c44c85e3081a0044380884d0dfa32e42c6859319424aec2958ee509b639da380c40d0022196c043889909524aec3809667085639da2d5cbe70912123c22d81e929da178225ec5ab091a228c25e83f1113231ac2288e4c993f327c73b84131d3d327e20d84271cc131ae246845111322b8c45184050b56142c24683f11132130464f8427157618e4682858b18d618ea64fc4c11146101c2d5848d097e0fc404388991cee10ac69e8abb257a0334012803508d531ae3f087550f812aee3408bd491471234043845118d6228c26086111b761ce2451c48d08a231ac04385731132228c7808611157531ae2c8858d1c65228e44c841b086a59ec2b9889911462aee2dd840e9147184443dc3f71a8d16ae24684510b551ce63808e77085634f2380c435084e348a2d5c5910b1a16ac24685731132178c380855b03c64af43408cc517aa21ea380c48d0b2216342d58a170ae622642f187af0eaa1224308887b19891b0e0f081e91a6a156a2d5c48d010e143c2d587b50b5f1ebc24188a30a2516ae24685ab03d24aba2d5c0870a1e123428987ad255e12160f184850ab5123604385930b1e16442c6848d0b56337465886c30b5e1c0428980c90f4a2adc25186a919d51b0e2d58087091a1b0a380c58d0b56163c043848d0b2233742c98cb10a1e10145108899257a16bc28987010b0116be2c7858d0b5d143e288850f03d21ed424746c38b1e16342c88cdd0f6a4d7a2d7c591027e33722d5c58f0b2216ac2d7862fabf233822d7c5910b1e16bc2d58ce30bc61b4c66145ab8b5e123404385731132178c36185ab0e7218bc202887b0c6a2276106951e8e7357dc37e95908d871ce4043848d0a26076433587e70f4e57dc2d981e90a1e16bc44c85e30d86101495e863508be130239cc0870b26163c3d287b50cd6076c39c92bd193d1ce6043848d0f4a19ac0ec851107da1c1437e87010b5e22642f185810d8516be04387dd0b0616c22d5c20d2bee19ac3d287a70fba1454b1786c28983021c2b985ae891b130444e80870ae622642f1858b0b5643bca98946304221e9c3d587e30b66542436184c9091a175c22f86350b5f3c042138e828b57130404385e30b1e16ac2d887e30fce1f7439c45ab8982021c5f184c10b06227404385731132178c2c7858b0f4e1eac3f185af0fce1b0c2d59509091e) (ReplayFast.packedGroup 6 0x1dfc24492bd03021ba4243850d03c6076c06487e50e5613040e78cf709462b0a260ccd309462aa20e7c58d065a056426087a3010e1b2c3cd81cf03921e54285811b05fe0c3ca2483711611142e241816489832cc42518a42890b120c15781c702b21e9c3d18087090a5344228877f257a060437481db03d2556c3958164890f1f843ed86e8890b143c241c32d055e071c0ac87a70f46021c3cf85910b1a146439494d108a238043bf8489257a060437481db03d20334281954b0b9a33145958ce719d24dec6df8015198e395419888ed19090cb66a682af865a0aba22dc20f07ad0abe2c6858f055e116c2418c8b06722e92241c58d0b1e0564157870b038e021c3ef87e919de1ba467584850be2189c78b445b865a05642c7858d08b6120c67787db0d3a33aa241c45b055e121c47d885f11de212c19681590f46163c0e481d30b1a12146458483192912160ac858f0b1a1fa467584a30cbe2adc66c8bfc88b70abc243832d02b2021c365879b0b1e074c3ca858d090a116c67544858fb61fa467784851915121e04386cb0f3e1e5438b84330e2912163d188ef11e2212c474877709070ddc1c4837d165a31a4951950b05ae3724628445b8b1e16342c88cdd055e1c2c04386910946189c55b80c91e2e178c2f88634865b05642c785910fce1fac1968c8319be128c55780c905924cf45fb432d82b21f74157870b038e021c37485310a1d0abe0e38159065a116c157432d82b20cb40e387a7010e163c2c68a2119da1ca43f08ceb0a1e128c55b80c90bc6160495e445b86620cb43d28531027e08340b2939126bd0abe0ac832d038e021c15785312bf21f7428786e8865b163c2c8858d19ba1f8c67042af82b21eac3d387a3010e163c2c5858d19da1ca496e872b1c6e10cc71741c782b2021c36586bd038e0abc3f187dd0fd60cb428c85310f4a1e7c2c781c90f2a16446718c8319c2116c6c585910b1e120c641432d82b20abc3f587dd0fc6071c04386bd0f4a1b2c3cd858f03921e542c8832d19c6320c670964d0aba116c202848386620cd4a298c4c88b7163c2c8837707120df459492a318c910163bc947319290cb60ac82af0fce1f8c04386bb0ba2175c3d387a50a2618d40ec81e90b664af422f84bc855f071c04386bb02b21e942c785910b1a33749af858d038e163c0ac80870ba21e7c0e48729055e33ac19684a32a862adc95d804101e10abe39487db0fd20abc645432d8b1e163467680870d7617442eb8ceb0c6a189c2458e831dda055c66584dd1b5d0abe6778ced0a32332c75d8c510b5e0cd45968bdf065a23ec634885f06fa32520e3c0870d7605643d387a308a20606244848525790566043858d02b206040e382af0ba21ae435d86b708b62fec20286c3090a144c95e868119a655b4380445b830205642c7858d08a2332a157c1c7090e120c22d82af17ce114466042af8b1a06040ac8087055e121c2f8937719a6114404385f70aba1b2c3cd81cf039216342bf857d08d62c8c66b808f11320e2c5f795a1172e0b44554445b8a1e071c24384830b16116a241c3f107de0fb465a445b97ce31ac2d587550bc2116c95e81ef09061f02243c181090d10162c78404855f060415784878b1e0564202c58d19950abe0e3808708a2155471183f10d76101428182af299e1d6424342af810e1a1430a88a30981071e0c085910b1a05646624181830205642c785911a9a330a0c0c5311a9a16b40e3866b03b2035c0ac80870b1e162c65286810b06156428581810dd1071e0ac858f0a6243bc6a68aa682b3071c2d681590b06071a0acc591055e05640e3858f1a9a338a157c1c71a9a0aba2d7c33511d90abe04382af0e162a743748d2f038e0564365879f0f36163c2c587950b224f142d78571041a19ac28c8be92c821a0466f862f0946320c5578cd915d92fa63cf858f0b220f041e2818d1a02320c626831711d92a760ac80870be217dc2e6848b1b7614ba317c3890f8e241c479890a8b5f163c2c88d4d1651071e157870b02b2021c2c785910b1a33742d7862f038e2cac54e86e90bee11442334a9d8d721aec6de41c78b221634674858b0ae234340e385910b1a163c66e879b039e07246728ce90d961144a19855518ce1aec1c186e9113217dc6d8490b8c4e1c4a317c1590b2216342d78ce90b1e337404386cb0f36073c0e4862f0bee17c49bb8ce50aba11442bf846b1656023c44c83770706319c17cc1870156131c17c4899a9961f1a317c2af0e16021c2d781590b2216342c78cdd0dd21ae435d8451286a156c61481e327f2339415c8b9e8b5f163c2c6859102b23374043857d0b1e16342c88cdd0ea2114495286bb0aa912360c382f98eba0dc2157c48d0b2205642c682af1656356404386e3069633a42b882f90b5e0e241ec8c848b5f05642468d590b1a16441578b2b010e1b8c6748571142e1b7c3728be70b1e3374365879b039e07243ca877912122074228819d257a03240718ab085f316442c680870dc633a4365879b039e1e541bb82f90ef24f6c48489011216313c40e884f10be16bc64283a1071a2fe4633963f28fa2ac40e08c288b5f07243ca85910b1a0f4c1998b9e855f12342c681590b223564097963b190a16bc1d6839717f2535c1578c288b5f08042c7858d0b2233740be857f037512366a681590b1e164431741c78d02)))) (q (q (ReplayFast.packedGroup 6 0xc2c3c28e4f03aa35b41ab81b11bf20c141a886fb062e2be20eac17309e6369426d8ee30616393c3b78b191c3217b414381d51d6e55346fc8d73106639620eac17309e6369426d8ee30616393c143876f1632386435985ed07c6063410a81eb03ba191c416930308e60c142fe860b17723a720b9c5ed07c60f0c1e381d51bf2378475b864706ae35b40188dfd00f2218c435886710da205c46f844f1c5611cc0b98da50c8e06341158e19163255d2115c0f7042a1acc07e88c90fde08b43974173831a085468583b705f6386435988c90c16181430486071d3a3bfc7898d3b0096003c08381730db61b743e287630eda51c446841d5909a36940ea8dfd113208ac70c41d59b4a0fcc0ea8c391c31226607e80331ad121362f6818d11320fd414a92c925962354426489990ca235c426c64904f64b1c1858e4e845719242f683f307c6063410a82fb163207546d28ee3006201dc6fe80ff0d62218c3f792cb119208ac6f1484b8416057c98e4835a022104c803482b8b3252523f1c33b04811e7e2eb85d10c751e6e1d494908f2b031c101c2032ad11e3e25f85168eef1f9c3544759818e4cf239cd4eb27690d660b78358865b0814196472b8d6203fcab04729872a371238ac0372cb51c06368865d0ee91b0e0f083708d731f94b0146b78fd20f6232dc75717c118be10795128bc71fa476d45b786760f5a2d9d5bd20d516beac1883e85b7041c16d45aba3a6473420e91c88b1717b42f485ef25310f561ea92088b0317542e786348ae74acc79045599bbe4d049c34141878a05049dd85578dfe0caa2aad49b036d14be9d786a4844f089c3f742298aae15540ea8e0b1abe08a461d8deb0a5e0f0c1e3828f1c7e0d445aa45578aaa07547058d5f045230ec6f5852f1d0e06343d983c30f560f1c1228e21051e38fc18383511d1a1e143b78c128aab08a4297818d011e0a442aa8245060238822aac2291bd63a1c61d8de3106a20ac0c68ecb1cbe08a46f58e871876378c96588d50a5e192413a87bd2aaa143c74042298a5e3a1c3d987ab078e0d5c1148555051238fc2ab83111d1a1e143b78b628aaf0ddc1e181dd03ca0f1c1e081b72bad155611483571abe14bc743818d0f661eac0ee81e5078e09147108289060a38fc6c881b7060e064474687850ede2bda114c18d0f7a1eac1e283c104520ad415c82250d523102114ce8706ae357cab5852f04ea1ecc3d583c104520afc15d82891c7e155446d880b0aae364418895591d19155e01781910131155674383570a5e09d41e383c31bc2399432382891c7e07740f283c1258e16f47468761062206dc62c42299d0e0d5c6af852f051238fc2aa82291c1515561e183c506360bf417d8e711d1a34b46c842298aaa14bc1448e3f078e0f0c6f08e651d0e191c1f38275031a08543d987ab078a155c1888e8d0f0a1acc3b7930304522dc22abce3f078e0f0c6f08e651d0e0d5c6af956b0c8e0f9c2978275031a08540ee81e5078a0f046c881b7005e03f40c88e3d100620343f788dd044e199415e8afa8aab14bc1448e3f06ae357c74381dd03ca0f042f58e8d06220c1c6c881b71c4206441e58ad28a5f1ef43d583c707821aa45e0450f8c2217d431c863b0a1b1f84354450b8e5a506a284c67b2975127629687cf0c5a0cdc1128fb1093a23bc0e2936a897b07c42ca81df0b3612f2283d4972aa113060219330891703cc24544bd81e62a7a245c6a9153d114622880471cf9121e3968536890b396c09241d38b32166c0e944838e5a5692228c59b1d9e3424209842b02463a8c7898d4287ab496426d9252863b03fc26f86b109710abe9a080d30c39084e2b781f927ad07262b394c082b31e443c784ab09fe1504454889e810f07e41ea40458b22163c2c98159008a0724b308045039214c402285790392056404395f9042616442c98c75193a14643cf8cad041a50f410385b7195e2c6c3d2838911da16bc2b88331188e394409e915883a7184420441c9808a021c157831d0af2074c2fb85b30b62075c3f18d1303910c7604382af0bee01140ac85930b1e1644653831d0b06083433595f70f4a21ec374431dac9a01120e9c7dd0af616c20e4c5570f4616c20c2c1851099060601a8eac808b01140e482af0302021c0e9872d2805074e2c8858d0b260564654804503920abc2848503030227f42c78cb1010e122c32d85d703a61eac2438729153e1ba4487857d28bd074e0ac8045039216342c9848b0cb6175caf1859119520abc28385030302163c65880870b16074c37487510afa1f040f292d683a705640e4858d0b260abc2c88533195107260c092bb07ee01040788159008a060495d8011081a175c9ba8dad010e2a7c24386a2808b06042b9818115c6164c2c68159010e011422881810b2232a429986e91bde31dc65c85190b1e32c4365879f0392074c3ca852f0c3e1c4c477884b0906492c1bb8c61030e4dfc96082d7063a3122241c1590b26163470844518d761adc36f95a4865b0e9ca4842af82b21ce425e8f13193d01160ac85930b1e1634658857f02b2164c2c7858d19620604157966d02fa4aec022832c855f0abc238432d840206e2157c181016e4caa0e7c30d05fa0dc20e3d4cb0ef1060604385f10bee17340ac852f0cb6122a0acc4830a1e0564242832d055e071c3d387a3010e1634a6884511c02) (ReplayFast.packedGroup 6 0x15c1f688131922173c39783c10b7222547f1890f02da02a4012950902fe4d7caab851902be212c22d87c30fbe0ddc6588ca50162189c6f48b1b16751cbe10480f318b62d5c641809f0e5e37a4768955702fe2252409c209019203cc409820901920f0444a816d027e03cc7f185b9011e01b4487949b004a54240bf935f0a32057c425845b0f861e9c3ef8377257a37846588caf193d32c656c8ba928422e9a64fc49f22262d72648cc91193d32be65296070c4e2b645d48ca78ada021a652cbab17662b6c0fc8bcc993f082421f80c901e631c438a9341102702c462d443f98e21aac28787152682015c03283f92a1a10342e68813193e2e145ab8c8316f612543979457110a21d421f8ca38a562df264fc057193e103255bd22124f213cc85645b98a6216e2409c06d18ce328440995b50a620fdc55b8aae902718b42ce852d1026441c93b824502be46a2650cc970572308264fc5cd192301b4633ca9d04411fb685a84dd24e91aae28786ab0fda319cb164c7d81924cf23f6c71507924d0462d86ab00da015c1f680b1267a519c06195292a1a103429885cd0baa18649af84bf08ba365a355c3c904121c549a0806507f21fb43558c5b1b1e07fc3eb80b1191631f4641852d0b52447c45d862711062d7ca2b9427171d322ea1388128d57143c63386aa990756ec5d74c7d8fae07fc16782b5186a31de296862d223d1fb61e48715268231c462d80b10fd931d61d782908fdb0f2463887150fda4d0462d820900ae03cc06480c3081a17342ea83f7282e11ac2be845c98e31a9c287c7150c7a319c2874c6d81161172634c6190dfa36ea38ac71518d21f846338c6d0d5531a668a8c6898db1844635c5331b7531a663480c917820824a154c698e2a14cca86471598d218bc38a4c698fc21aa4633c6812bc51c56104805707da319c07980c92a1a03cc0618bdd0a261c5465e48139b1e124c99f849f184a0ad44094c6781622f0262dcc5b17813196a0a8a3698c33f8ca8c4aa995520f7262dc83115da2132537c58908e10ba61748a6e98ab2e1c5bb837d1765314656382cd193131363d2931c98930b3c5474c47859a3242192c325278531063d186c8966f15142c44b0b98b62cdc585838918e12cde1bd8b36987729b47758c00985b076c3d3878c906737c4419884097f337841ca950297d31aec26447418f6a1e9c3a0469f97d21a7c96a4be9a44a1a7491f4ac5ac3a2b1416882cf15312b1656282cd192d2aae5558be917312fdea5a8bf720e6139c8404bf789d213ac8eb4be9859a31f25f0c2d105a62df25dcc30105212e968c584d123292cae84984e321192ca613d82950c92361c004825a96374a0413d914c963337f401894bc960b0c041869115048a471257cc28325f12b8e0718191012d144e37e8512956f2adc57c8ae309ce40e4887830504a2437a57ccab715f243ec81c83052bdd2be61228249232248d418284eb211d2ade55b8af9048a09248c8830724812be687d90ff060e57ba55bcae3156e13a4887911104a20c1c86f4ab7956e094457c90e5060a40fa57cc311060e40ba571c2450492234e4698af915c60c1c8dc84e920dd2be627384f321812b8e86684e92525234e182831111a52ade81d831122292a761a38a9c955f575460b82b918f92a9e55382b7056a2a3a553cc17059a29e253fc8f5154e29fa554c1db05512a9e15b82b5152d29fe53f82cd183d2a761d0952e94c30e8c7f348fba5de437a469d1b909ce4712451c24921b9227e52883351499226614585fe84bb0d446bb825c88234d04958940925d61042426c0c7055120e606488d28f6704fc37e85330a251d8e0fe8a608e5f189c7ee4667827a199a37dc5452b051b6e10596148c13099c3ad83748c0f0c2c14843b78bf208821abc6330df10b662eb85d10c69096635d8545099108b637f95fc844f0b7c9ed41d584fa19a4419935a836305bc1c1819c8133026452f82d31711026616782d1153500360068e1903aa06c472780991df2003470c8b191dc61ecc3d581dd03ca046c0ca84d903760bf478487871cad06c600682f51c3102660068e1901320bd47274099813208a42328d6d1e0a06c4784800d1c322c647718d2d03ab0bec6d241b1836200360c681eb0f6607bc3d581dd03ca0f143dc83c103aa393c0068311060a3c2437d873d062e3c143c2876f18aa311419c8b70801b0754727818d042a1ecc1e187ab03ba07941e283c71b4a03f41168ef90376065412c8df91bc20d5c75b8f050f1235b41f38079050e1dcc017800d160a2bdc113880284b306341e183c705b108b604c822908ca36940ea8e4f03ba07946b681b7032208b40ea825885b30d446c042599e12393c0c687b30f560f141e38f050f0a1dbc56e8b05044a2bda116c1dd03d608ae1838164801b01e400641d583d60774185830102c905ce2768e9281333c140b98f09013206c617e8e18813305cc78480991bf206c441c8845061a393c1a8818d03d607bc0ee81e506220c1c6d286fb01fa0c5c16c41b1813237e40b98f0903620c3472741b18c92063413e835104b1026604c803106ae35b204cc1731e120c440d88e4f078e0f0c6f08eb71b4a03f41ab8d6d050e01e40c88098836305cc1868f088133557404c417382e6136c7718b191c3213cc6d284ed1df21b2c0c681eb0f6607bc3d581dd03ca)) (q (ReplayFast.packedGroup 6 0x275405589ed0b1e233c45090ea997331f41f883ef13aa02ac4f68171131a27cc3e28cd1059626bc1df8c0b0b1e1e8462689ef142e208465889eb1c0627a2658c1330a21322e1f782cb135e0fb44f3857313e250dc15f893098fb0fbc1f8874919613136605898d13e61f1466882cb135e0efc1f783f10b1a07e42b78cc10b4a22ec46188d12a6e32c2605c2cb135e0fb41f7866d0cf612244f34a17859626bc1f683ef017a0304498943713cd2636afc89ef0ade07e43e482cb003a0fac2ec83ef07e227a44c680ab13aa05bc1c18749191627ac28d85a527ae22ec45e884f1036389c60582d70236137c27993db0696462c12189c3062e40da4c6c9e92bf227bc1f889ed199a250e2b781f90f92146c72294a90b4915ce1f683ef18f90f76047846a85974f7c16583a787d60fbcad0434399b65142177c3eb07de02bc2c3846e859732e417783dd074e0c5400e85d90596090496c81db0ae50b2e1a194ff12b22a741658944874f32e41ee83a729fe25221d3ccb906760f741778343074e250c1058e3519bd24ae54e8944874f0e9c65c43dd99722a741ee492784160d0409e8c4d065524861f683f10b1a16442c989fd13f214c4669451187da0fc429885108ef70fbc1f8817102de2654055898c8b4f25a4055897687bb062c0108017017252c21d4c9cd107e285a1a1d3df068657b449d4343868624f43f492f48687338c49081f90d1a24cc2ae86710fa612642d388bb117a230c45388e919f624fc3f28343124e0ea449683dd06ee580a1eec3f107de02ac49c94f312820e4c35c43a98fa615741f8837f075225042be8939126a24143d989368753197c3bd43438fca1a34499859307da0fc41c7892d07760ea446886eb07420d0c1ee892b03b21bdc28b893699f71f4c2ae8ce3124207e434689330932169c46186710b260fb41f88cff125a0eec67d89270752234437986f11a0324ac41f893687530fbc1f887450e921d2c4a089390fbe0ea4abf855a99ff0e3c4938cfb858a248a678c1d707b5338e34689330b2615741f783f1074e24ac1de963b127e1f3c3798ce3127a19c424c8ced117623343a28e3912721d1c2c3894099db1f3c29685a099c71fa49568ce327d10e9e10283a699d7082c71a4ce38bba0e849cb96468fc70e94b2b42ef99720bbc67145b78b6e28b43e98a308b6f1f343e78a2a85df081400e85d905de09041d3c3a30b6d0bbe1d3820500421774177931d07ae1e9c1c887e285df0e9c010951d03c608142ee8dff07460bbc3d392a30fc709c415243a7816e374c3d38205074e0f5c00e85d9254e1f8a674c7e50742580a3f1c7e3055133961d086b699c732e401080172c2e2a7405c4ce1929220fc4a94cdf85a2256266ec6791c39336666c85710ade282266cc9510ad6255a66bc25f0521334e09f85108fab1bf43ea4cd187da0fc437986f1138620fc4f54cb99972174c2ec86a727ce18ea666c7b313d5331e2ae85a31983149c4f44cbd8fce4bd265cccb912dd05e61068178997327c41688930996b0e0c3bd4cb387de0fc43a88daa994b15fc618468d8d1a3292658c9d50e8e02ac4f64caf87f61bd42908792994b0fb41f780d30921328665082cd056a24a2650c9230576259264fc3eb07e23246943923309b64a42645c3f10f65320e1f885270a56147451687b3142d120e3ed87890f5e1e2ca4c86a507da0fc42414c7d8d021222638c7ad2b4930c60be94de983f24c44c782b1135d2efe4a88b3bac322efc4f48b3b016e2f0e1638990977f524c0578935016e28341658990967702bc49a41bb840204bc0dd455785be155a58dc9c7107e28121a1c34307b114be2e685d70c6214ba582c7471c8a1f1436988a7222d2b7e1d0833b0d6d28e695894dc912b14b4a0a484b95ca0b3451c481384161fa41a0931c89734ffc25c47358e6a2eac2958b968e6b14b42938b9a8e5f0df4acd436b893e2ce204ec36b01391c5609f853319790dae02b80392c12031c1b594dd1b5a0aa21b5c3c700ae00e4b0480c72c42082444a83ed0c3a4ac4a0480a9067a0224a87432583e60c941b587350aad1afe02b850e8d572c3c2dc82c28c331afc26445b9841615ce3f49504813b015c04e850f807201ba21fcb5d05762e0a064c39b27d902a630c87091b75027638a93410d5631c421f80c90152212c04e850f153a4cf460e450f98b61cbc5df82c5186102764258813015210fc0648c7100da082438a93412b1601941fc83ed1636316c1e0850f058a127c2dc8adf0ae60e8c04e95aa8a1f4d0438a8c711636316c42588130152143c3169501068e30dc22d8b050da6309a58dc43f19b2204c2ce884b087e31c4355820900ca0fe460f8b1b0b7255ec579484b902602a421f8c710d56082438a934100ca0fe415c884b18b631f4ada9319163631dc0fc957b16292c6e0588c8a909702a415682b9102631c4036850f2682212c31682210b9a0d1c6dd938717960cdc11290e09097336421f449d8de61272409c0a9087e31c435587151942204c61a82ad19b2301a409c43f0e2a1aac63880a919420b1415c8cd917851cbe3f5884b21dd16e60fc87d30c4e14b488f40a9887e015c054840f0412032407980b10b9a3aca054c43f18e21c549a080a90f4a16e4a838c5a8b730824a1640a9827e082421f80c901e6023c63886ab00da143c38a93412b16) (q (ReplayFast.packedGroup 6 0x15cc50085230bbe174c3748a350b121d1c6a3893f02da2c9450e88bf117612ac45088a70a82072c27e4d4787d60fbc4e8c0af08d5226e1f583f1243e13cc93a416d87da0fc441f89d10e8e08445168a110abe15cc5008523127e2c9445d88a7113615040b6817513c604bc22383c3042215cc2cc801d07da0fc41cb95a5040204fc3d281b725ea318244dc573140208445168b2511760ef43a387c9025e15cc5008211145a1634508852307d60fb41f783f1088e226c26f84dd243a484423c88cd14171bacad2489b9422148c223857314020844516858d07d60fb41f783f109ea569437588cd08f2421426d90a88423584c2c18579144e14441088a1c8fd7136c20990b489eb0fac1f6909d09b6420a108c21128ee256c5088a350ae2177c2e986e90ae628041f583ed07e212ac72288ab113613d433583fb24aa13cc903466b87da0fbc1f890a1215611d484c44f5842215cc50087e71422148c1f683f1023613d4106866b02ae0fec924842b1f5d1d6626d902284231d6400787eb14160844a82475994621d64164899e8eb3282c5188759057a26f2505c3eb07de11acb09893f0b0a28c4010801701720b4c5054d4385a624fa6a0c62d066e536238cc5230e2e1c643798ce28f37082c3cd4d3b8926127c4ff4d3993fa12545154d379bde003a0e8c8bb110622fc45090eb07f6074423e4d358f9e35ba0dec3ed07e21bc40de4d299a52127c5194cb187de0fc446695370e8e32c2696c5d30bb218ea694c4930ae6280a691c2bf14652f5e33d8bd69a1b057c6bf49c98de62722685c3ed0d1a37dc94d4d0784ea4f7a682c3a9198e148c63e86271ae1340e00787e927710ea61f683f10de21bcc1d44d01872e536a50ac5910b1e285267fc3ed07de50da67ec383279127161f683f1138a20fc4fc4cfb87da0fc4680487f8f9e148c1f683f10e2e21fc0dec6f30379338e31389ce99c30fb41f889a7107e26d266fc3ed07e21bc43798ce099a3148c41a4c83942a20fc4e54c4d882e1c4a269c4d32459307e266908893df27bc4dc4ba592ae23144ef49f3974a139c26791b4906f1ad441b49e7840206dc3eac1e102c9148e60f85190faa148c4f389f28a47146c2918a1093e728142948a1c8fab307c2ce85190faa14844f94c1f9906313428c89e7183d320e6418a08999b10cc9064cc787720efc660c2cb137132e61fd94569963288405589de99170afc49d4c7d8ce219cc4fe868d1371313628e85252bf2284260fca050a5657e450e4a1785a60afc50b4c0b8b0e255a064c5df0ba617742ec895713be0c7c100812f0191285e16589b4941757b400749f58d1a26ca4f9cc83140927c63ec86e30f0927be15e8a2a93db19cc4ff49eb93b602ac50a49e98e8e1f2c3bc49e787da0fc466949d5859626ca14bc02f052d20de083835105ba20dc9ad4835906a023ca584835803a246441a93df002e282a4e1c333134d20d61f683eb106a406a4d7c70b0c75264e2f4869b1065263ea7184130852495a25dc5910b1e12ea4b7d5e5094624da4a6cd15001d24c6185816692330fac1f68aa091831f245e6485186ee0f2c00787e507b1203e4ba83fb12e11ff61a5863a8d874b2c9ad432985be0ca419387ad0d851a86339867114021a344de46358f5a1e8c39e42318c1608c2223c3eb07e24f5491b83fda18a1374944439f8f5a1e120e2c419201d06f64e9883f143d066613f867881cf0ef41df89a68183124c2d188bb110622fc45082cb07da0fc465980c1136e289c33d8f1d142a20fc4e5849d12ed030600e85d307d6176400b83ed02e203040738635023f01bc6bf40e7801e174c2ec863b28e9030600787df09260b2c6ab811f018226ec4c489bd0ce21a84142828328c9030624985a31176220ca2b83fb01ce030431586271309047e3ef86a881cf0fb41f88a31143620fc4e7849d12fd03061598edb1326267c19890f11315003e07389ef07da003c1f7943713ce124c16589af018219ec660858d038a27d41df83f11966047c17789ed129a158c0fc85a31176220c3fe848102660fec4f5883f0a2e270c37e89f3093a25ba08fc1c513ea32cc4f6800f02da05c40ba894d13aa161c1cf81bc81cf003c0e2946313e9003e16592a107d60fbc2358931038a27d400b80212c26161c4f48691011e02e42b9827513ce07144fa858313de21442be89ed0b1e161c4a6817103ea157460582cb135e02f41df891907c20fac1f68cc7117622f446088830ffa206c407848108fe066407383fd088e03ec08f8065001e5734927498d8a32577a428c4a5093627c42b989e6838b07144a682cb10a22634a58485190a252c24c6c0b7183d21460e280af1299071663e82cb135e0efc1f583ef131a27cc66887c5181631344f781c519162434428947d131e285c0fa95a11261285e0e2898d13e61f1463e8c0b059626bc1df8cd1189a27bc645890d10a2389c16b87a102de285c1f783f1104204cc65889eb026e270c65c89ed0af2154c3d693dd065d32e616589af077e26344f98cd10f8a31f46058c4d13de322c3d081c502de285c4108cb919620d3c0c587610ad233f265ccc4d13de32c44f581c5070626344f98d4d13da15a458289e89917163c2c989ed1a9a279a0e2cc4d13de07144f58511827e14420e2ccb9038a322c4c689f30f8a302c16589af077e31f466883f107de) (ReplayFast.packedGroup 6 0xbbc1658273137e0f7417689d304860d540cd811b221a08944c3435587d60fc41aa83532232448426d911c87bb02f404d82ef001e05b409b8a2f03f2148c3e780fb0b4a22ec463885f033a1d141f783f10e9628a42ad81d706760f741bb83d687bb02f404d816d142603ec09b8a2f03f2148c3e785a5117a206c1f683f1107e05bc2ef85d30dd2066c08d8537088d0bbe0b6809b017a04dc51781f90a461f3c07d85a51176231c42f819d0e8a0fbc1f8874b1452156c0f081d7117a206c1f6837b10c24f2c19a83310236274c0b28297907e14da0cec7cf0b1a06f41dd88cd02b226fc165837b10c20ce44c341598cf619cc5018573146504de0b6809b017a284c07d816f052e06743e687d11466003cb098579145204942918159026e204c4e9429787de0fc43a2874b169228a20cec16d0776026c05e8a1301f606f41f683ef07e20674501868d0ae635344df8a3317f62854514867305de287a0cec16d013602f450980fb037a0a5c51996130af228a40ce8cbd137d06762c983bb0cf6234442b819c852f164c0b683bb013602f450980fb037a19c446888572c2615e4514819d920a04962888a1e817b02f407dc55d2c2502f605e80fb03f207dc0fa8a09001e58e449a40fb8906248405e89f705620e0c0b687c50e9205bc1dd83dd13660b2c14b866d0ce219d4092885501f650a44104125817a28340b687c50a46231c2d28cbd141103ee1c1816f103e21540ce8cfd28f601dc01780fb04f2096c41d8124852f0e0c3e2874902de0eec3d0912d103e217c42a86d1033a33f48b782971c4d0f761c1874902de0eec1f583ef0cf61e8440f83dd0339120e05e83b38d1a33fc2b989b3126a0afc50640bd8bbe174c04d86e902da0ecc1f583830da60fc48f887c50e921de4484881d07de02f400783a127bd0ece3a4816d0f8a0e0c36987791212207408d93cb001e0d1c185952e813732cc04d43a789be226a177cd551209026e0b8809a856305b41f683f109f907268028759203105c61f583ef0b06119a04dc16d013605c451081c9132a0e9c158879b001d0ac649c82cd12ed07263e7852307d60fbc0e4893908d60bbc233808f12aa15740b7837f010d072616382cb056226da0b8c09b02da05c41d4874b0b1e1f6c1a783bb07d60fbc233846b0aba161c04781c90fa22e9440c9441119907261f783eb08ce161c2358021002e003c3cd95d3017105c62b981710392148c0b689510ac627dc060837b1e220eae19c8972818307e429183ed07e203041d2c7b52b4a33420e4c58705de2cec49a83ab07662f0c007417182e2161c66883b1090505c62af816d1d561f3c2b9874b0b1e1f6c1dd852307da0fc40b88cdf129e254c41f894903920b2c4a383938cf6233445d84930b4107263e793d9117e22ec47988cd2aca19b425741718abe148c0b68d35117a206c1f583ef1bde003c05ec3dd1189026e0b6852307da0fc42db809b141a28ac5118eab0abe286c41f89cf017a168445f88f31a6e1bcc29183351e221c5c1bc837b0d962674b028958817b0fb41f783f117f634ea04dc09b1a6e0b3c4bb409b87761d2c04d80bd0b1e16dc0b68a0902e228242db816d07d632dc69c86271a0a136c91241718b1e31f41d488d110ae07246059612826712aca3540bd99fe24ec34682bf1371026e2db816d0a4602f40998cff02e219c433989f713623aac2af82cb138a0cd49ec88bf0d2e026a0b8c5b7017a04cc0b683ed07e20e4c24c8171074a13f637886f316350e963a5858f0776148c46688e111762544ac7858716760eac00741718b6e02f4099839309321d2c2c783bb0a46157c2d0817111750e4e67f83bb02da148c4fb8eab138a1bcc47082ef129d04ce3a5858f077605b41f683ef07e224d4755855f126e33ec3798133119a22ec676849917f624ca099c6710ce624cc3468928817b05d43a5858f077605b429181fd094a58a445d80bd0de2323c09940bd817a05b2099c8cd0ce219cc4fa89f6817b163c50b85232c52231c45d81fd07da0fc41c984fd119a1bac28b8133104202f405f83a489fb19c433983a5938a1a3467043938a4658a445f88f3110234da108c6710cf626ea0ccc3ed07e21bc43798c8282db0844516858d074a22ec0b685b714621a8427e819902e32334375852307da0fc40b8419982da28c41c982cb1a860e4c1658199144e1d2c4f18747146a05b451885df0ba617742ec82c906861cca1c9c16d146226f41c982bd001d0e4e4de8199144e1d2c4f18747146a05b45188393057e4d1c49f44fd87720efc16589bc874b08445168a110332289c2af816d0b6e28c429196290b4224fc24c8cff140106660cc8ca512b506665088211145a32cc51a83f107de02ac4f18749077605b451886a10b6e163429183ed274a22ec46686eb02e3569441a416d842228b4508891d0a460f841f783f10d2205b40558cb313c628d43e481710afe256c0fc93a5070605bc45d948d179a213c0cc947a82e30844516816d196628d4508856b0bbe174c37483f107de148c1f6855318e2327a0b6d613144e05b42c3895b1a6e08445168a110abe05c42b98a0103f20e9445e881b09fa24fc166898489fb084451683eb07de5684235899f011e0e1455943a5842228b429183a489eb11d427a43a5a7b2168c007849b074a527449f416d842228b45088a270abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc16583970ce219dc33a88bd11d2246c2ef85d30dd20f841f6847908f60bbc16483dd02da1f1448d83e10da21b34464886307ea3a4c01692b90f2a24d2177c3eb07da48448e4876f241d0b263a387c500660b244f48775070e4f3a164c6d10d9a3c620bac3f107de008c4ec80ab140e163c0b68a130f8a148c0928a090ac2095c45d87470562089446688bd1036229c2ef85d30dd2062c9b4858902e908961dc83bf13a905d61f883ef004627640558a07088a158448d816d07c20fac1f6867708f219ec905925d13661b4436682cb119238b443192e2824b008c0b6852307d60fbc1f88045024a0ac44ec8a1301561f14503874702ea282411289f709360b2449a89510b1211a404780b128420e2c4c842258d1a08941df89b285930fbc1f5849b13a224d20bac511024a284c1f683ef040e25440ba89f70ae650dc50684a3126905d60228a0507e20fbc01189d90156281c3a3816d0f8a0ac42918495141a32f44d983bf0cf6234446688a510b2265c4e381751026003a0bac16d075645ba092c5df0ba61ba409282ef0592104c26e852307d60fb41f8817507a90b2609283ed05de177c2e986e905910bbe09285df0ba61ba429183eb07da0fc426d84f3082610ac1ea909902ae3eba164c3f1082649520bac42b213a055c7db4125824a584c2bf9613024a0b242ef85d30dd205b41f583ed07e205d43698a290b0a28bc177920708ea280c67f85731282129451942ef8da60fb41f783f109be12ac50f8bfb025e13d450141758bbe174c0ba41258592177c2e986e902da0fac1f683ef07e20494177835506be1b4c4ae8bdb0ace48b490584ab08ea287c5fd8a0286bf0fac1f8923d246214ec4aa857117b50d562ef85d30dd2008c0b683eb13ca2774369856524790bbe2ef85d30dd2008c0b683eb07da0fbc1f880ab1c4627944eb86d326e5049616485df0ba61ba40b683eb07da0fc40929231240e1b4c23a8a0319fe15cc4a084a3146504962ef85d30dd2008c1f583ed07de0fc4092937305de162405589d713be33fc2b9892d094a2782177c3eb0bbe174c374812507de0fb49b985790a220d5425589fb19fe15cc177893886ab0fac1f783ed26e627e467f857312dd0bbe25195e4824b008c0b683ef07e21b4c4f280ab1452162425581248593177c2e986e9004605b41f583ef07e20bbc90a921d0da6135c26f89e5059242140558a290956287c09785110b110bbe1f683ef07e20bbc26d841324890bbe2ef85d30dd20fb41f78413248d0b261f583ef07e2485c93684db24dd095e3e785a0840b0fac1f783f12426136c93241c387de49aa0d7c6f3066a1c5a0cec3ed07e2276c41f89c0826f177c2e985dd0bb2277c09b831f05920acc6604137826e0b4c4f78343127504de165800f1372355c645409b99b61aa2011c09b040e008a05ec4191f35026e05e813702da254436985df0ba6026c0bac6e907d60fb46968ae08047008c05e816d026e255c4a88379001e1b4c66c87c50e9205d454e89450702566c3bc81c306bd05d605e816d026e255c4a883790596251c00782571255008e09b81751862008c5048a210aca0bba011c175186204dc05e816d0a46008c5df8a070ac206744e383550746003a011c16d026e177c2e9809b0dd20d3c01180210bba0fac1f783f10da615ac1bc8bd3033a0b2c176827322e6454c1a891fb035e11a20bac55d02da04dc3e287490776148c0ce8175056228244e3858d06aa089416589f7072626ca0bac55d0afe066c0b6813707da0fc417781750dd6528a0bac379059615fc2ae820502ea26dc33d867313f615cc511420586f2003c2c686d30f8a1d241dd852307d60fb41f783f111a2233c4668d71118623cc48085a117be1de43ba833106ee0e0434c8bfb199e11ac3f480af016e30ea0bac37905960fb41f783f102ea2fec10889ed136105d60ba8379001e08142ae87490ae6111c1bb9490888f1fa436987c50a46566c3bc81fd120e242447988c310ae2f7c2d09439066211dc76d893286f31d240ff872e86ab0df419a8f1085df04dc0b686d30e92177c2e9809b0dd20fac1f683a91442163c0ba82ef0a8250e41aa8a2b0ae627f41bc8479242213741eec12f21390de63e287490776148c46788cd11e624045ef95210662340a1aac6d30f8a3412177c3a90da61f143a483bb0a4622ac453885711e624044688bdf2a421de463e8331001e0ddc35b8a2a844b148c3468cff0ae626cc49a8a0d2c5219cc9e0419d87da0fc441f819b8a46056629b8834826f02f404d816d07da0fc4509895d026e20fc50f8207145e3aac6528a28826f026c05e895d044a067404d89d3017a257409b816d037a284c1dd858d0f9e0bbc51481750abe066c45d88a7119a511c2a0835514061a340ac4355895a192c2af819b117e23cc48f83e107d60fb433d867708f226fc1658379066a21fc36a84db2606483a0cec09b017a2574652819c85df026c05e8ca512b9067604d80bd12ba0674112c207145d067604d8a290b1e274c05e895d026e05b40de8a1307761f3c2af819b1176231c466815910be0b2c19a886082b305644df419b8f9e148c69485a0826f0fbc1f887450e9638e451440bd8bbe174c04d86e9069e05b42918023003a00842ee83eb0bb20fc40b780bd142603ec09b8a2f0f9e07e42d288bb117a231c40d885f033a) (ReplayFast.packedGroup 6 0x8c01085dd0bb209d416087e127a6507c3418223272e199c13886ff064a01c439d41258046174c2ec93e70c71047e18f8991128a1dec65340fb929a008a077c06f0a6a2462073c3ed07de125424f943713f90326218914481830e446674023823e056407380c10192008c0b58137145503060608cff019203ec0b58d3b13fe03bc6ab8343001e0af44d840fb892605b43e780c901821d4c073852307d60fb41f8816b01de355c1a180b1073a20d400782110a6e56949b2883f0dd61e9447c87850d961c640b8871281df05ac0b687cf019203043a980e70a460fb41f88cd10a6e569441f86eb0f4a03bc2ae8257117e23cc6f78399001e1e1409286cb0e3203ec0b8c33519c503be064875301dd05ae07383ed07e20e9444680c8818333fc0648cb301ce008c0b6852313b2277c4a589dd13ae15b469a88bf1176228447988830182336c0b5888d13c105ae01180e713be124c0b687cf0a4619c44408f1d0339056606483eb07de161c23341258f6a1e94064802312961d4c0b680e712ae1f3c66f85230f0a1b2c389861f0c4e1a944ac411f81ce148c0ac8125196e00741f5801707da047a092c3ed07e204fc28b81058f6a1e9435440fb83ee05b43e880e70a46177c2e985dd0bb21c4c47c88c304ae273418f83852a4503be1cc878881cf05c4064c0c907e20fbc01189e5015628a408280e7143e12ac0ba812507da0fec92440e78192039c2888a2e819305b42ef85d30dd2049408286d3250a03ec06485df0ba61ba4092810502da1b4c0778edd038605d40b584790f8a164c288819b0e8e1de40cc8901119a1bc44e4419b82ea008c1fd83ef07e227aa0ccc0ef0bbe174c3748125020a05b43698edd038605d40b584790f8a164c3bc8901119a0cf4288819882d70fb492840ef820a05b436987c501ce05d42c980230a460fbc1f889df198e0ea40558a210e8e1de4483890111e632c45ef867b13720b2c19c89788193334407780e706ee008c2ef85d30bba17640b5800f07120e1c4ab831f016e03220b5c0e707e205b41d48cc70f8a05d42c981050a460fb41e4820b059626e433d8cb111de2f7c19883db0f4a5692077c10502da1b4c668819b06ee00742ec81bd0596003c121934d0bbe174c37481250386191c082802307d60fb41f8922924a249d40b5910b09ba085430590b505e603bc8b841bd8a220e24082816d0da605d409285df0ba61ba41f583ed07e206f20cdc377020a05b43698175024a177c2e986e907d60fb41f8883f0336529c0078389037b48a4928927509ba1fac1fd812f12a5066e1f683f1052d039e1f683f101ce20fc2ce819a8333008c0b686eb0de2276c16f945281cf148c0b68125020a06642b58257117e23cc01180e713821bcc5ef833712d1039e291816d024a04140cc856b04ae22fc47980e70de62f7c1988335001e04d61c6952e81cf0fc41f780ab0a4605b40928105033215ac12b88bd11d204d43e789cb0e8e1de41bb80e705960e241c38949131602dc66b40e782da1f3c0cc81050a4604942b582570e8e3344461859d02ea164c1f683f101ce269c33d8a0b11a1066609a816d0a46049408283f107de008c4f280ab1452157c12b88bf11e621fc2ce83ed037a274c41f8198837b0cdc4c3413582da1f3c2ce81750b26041409280230a460fac1f683ef07e21b4c36a86cf13ca06f40558a290abe095c45f88c311420814222813513a60ef40e684db0a7a481423c88d0839b0fc41f7802313ca02ac0ba8105024a177c2e986e924e6226c2c4812f0cd504d61f883ef13ca02ac514852307c20fb441f82df143e12ac92484ff22d20ffc09a8848833305d408285df0ba61ba429183eb07da0fc450f853707f60f520bac10502da05d436982b1140505d60ba81cd0d1a06644dc8cff0ae624ec15f8a2a833307340cc82b18d1a26fc67f85731a4625020ccc16d0f9e07343468105024a148c1f783f10ad6095c45f88f3056233fc2b982c9015606644858a228593008c4f089a9057e24b2158c52302da0494082856b04ae22f447488bf11e61f3c0e681750e8e1de41bb8cd1020a15cc0b6852307da0fbc1f895a50a6e1bac3d287b5107e1c4c5ef849119c60cc419a81db07b6003a0e6c175020a0494011816d0a460fbc1f88a0313ae27f43e280ab0b1a15ac12b89fb117e22ec45e88c30e8e228447988a711d258f43bc8377039a271437882258956074627f81cb27f907363e28523077a1bcc38988d117be1a4c198833513fe1adc0074175820a04942ef85d30dd2148c1f583ed02ea15cc65b8d7f15c2538c0ab83a72bd505d608281250bbe174c374802302da0fbc1f88a0313ae1b4c055927513f612ac28889f8820b04141d989f6820b0494509810502ea19c433d8a0d197a26ca0bac22507e20fbc01189d90156281c3a3858f02da1f14158852311a222944448f1d0a222812082ca1307de008c4ec85df0ba61ba41f5817512a20e5c1648105243a472c3b7921a820b0b24092852302da284c1f883ef004627640558a071412158412b88bb1106229ca1c81cd08fa1d1c29f81050b1e1f141588225119a19dc33a88bf11e6246c1f082ef0da21b34412889703a212da177c16d14261f14158852318990b26504817512a2148c0b6812514260fc41f7802313b202ac503856104ae163c3e288bb0e8e0ac411288cd0cf6)) (q (ReplayFast.packedGroup 6 0x1acc2f5876f0c921b7447292cb01ee097225bc0ff09ba12da33ac5ef09da1db43fb88e28ce71bf439e4671a17e4a74846466d882a404a02fc05f1b3519ae0c3875d072a5322325c08d0cae09ba317c201272a06da2f0c0d10049177e0fe959a87330e641338e0507d917761ba81f3053a4fd22ecc0b301460fba2e9c0af1de516de9a092d10c39169e309861100c600922d0c6a50b0b1ed43d3873a8ae7184c2f8872725ba590432a83ec801f003c5fc452f801e14ba2b1c00f29c1155e0078c7286af003c1ab4181801e06022aac00f0ea9154e00788b6830b003c0c24541801e155229fc00f2c3d14f600795fa8a77003c37c412d801e04b2291c00f28b1144600791388a03003cad344ff801e56fa150c00f054113f6007939c89eb003c4d244e3801e2f9a268c00f121d12be0078db6895b003ca9244ab801e549a24cc00f2989120e00795288903003ca87447b801e51b223cc00f26cd11de00794b6888f003c9f14445801e4eba21ec00f260d0ffe007932287fb003c95a43f1801e4aca1f7c00f256d0096007802487db003c2f043eb8c4e54ca1f0c69d279d0f763b685bc85830b0423542f383f20bca1edc1f9118105b6271816c87a31bcc6a0439d873a4db21e7c5f12ad90ef647a962282eb14840ba41738bde05ca1a0c3410db50ee609d965287671f5cad84137810204da022c0451b390eae0228e6c8753011469943a7808a3b4a1d2c0451d990e4e0228dca87230114709438b808a37ca1c3c0451acd0e160228ed887030114758435f808a3b0a1aac0451dbd0d160228e94868701147634325801e4f8218fc1f927790bce3e4948c85df14845eb42eb8f92214a165c7cb2a410b2638182ea858311c42bf845c856317b433042978fba5222146c0451c91095e0ec83da848704fcb0d42118ace2412102c7510f0d080e03f80f2813f003c104820300d6549404f94ae8407003c07893ef018a027a0e6c7ad0f4a0e3467883708397003c39c41c38f9e3ec20dec6132719067601985ef2ac502a6a3f80a9261106669ea92c5131a0ff20b8caa1033205c421384151f59066e00787570eb644e20ccc1711f3a106c7d04171884610d4217920482db139c268922c82d7138c27084cd246105662b385710ada33ba07dc6812be9039e7fc91e7032641e2011c1f903ee07d454a402194fe565a00ecaab17c2312452a4017802e3e2421291d2802f106420b8f96801f148c01188350a6a003c07d8017059e25e2007cd07002e003c00e89890572257a00ecd07001e005c16582cf12bd003e011801d19d2003a00ec01d002e0b4c1678922803b005c01082cf003a003a010c023004218bc00740218042039c346897081cf005c15e8cff1361008629180170fa61674073958f117e21d41e4802100ca0564058903c82b3005c348929a8043005c1e48691253611cc07380b1207a148c41a802100460fb41f887b30696055c4b9880f20ce466426e843c81cf005c24f84a301ce24ea08fc425230d02fe3f093f28157513c0f18912802f02ac0b580bf002e176401085d307d60fb431c816d232d007601187e502e1005e0ac8017003a047a0acc0230fc200742ec82410a460fb41f88df727a605c400782b5134e26c40ac89b903fe1f5c24985a9117e22843d986f5136905c69b7802282b32edc011411f80de148c48c802100460fac1f68d7f0e6e3dd408f8f76817f007405585d9048225fc4b381711246008c1f887b3017e34544ba8979001e32bc0ac897082e34f4c4b283ed1bee25c433d80230a460fc43d98bb712ea2f144bc416b803a02ac2ec82410046148c1f683f100ca24643d9853502d625fc4b3897512f205c46fb93d312e225940bac67b178905c64918caf0ae625c20b5c0ab02d605b61a5802282d700742ec8241048e00841f583ed21b6106486c415987de1a3441c8ca0826f0a341b341339eee105c7c14125883210c48ce411f88263dea055c52301f602ac41a8023045a4f743468535068a04f407d83ed07e2008400e83eb002e0494099806f018e155c08f85b30e5a465a08fc203023d04ce0928023045a4f7429a8345027a03ec9c286830d1a008c3f0802107d60fc42ab811f0b661cb4352411f8042148c08f412580460bec9ed411f941227dc4a889d906f6503a055c11f00460d141f683f1107e008429185d307d6176405581250c724bca092c02100460fac1f683f102ae2834af285b32332462c3968417236502ae01183ef07e202ac4f08125145604cc1bb837d06f628cc87b89588267008429183ed07de45747888d3b0aba388a092c5352a55047e09e8023068a008429189190a6a28ac506957d023e37044ac411f827a008c1a285572afa571a077c6f7026502fe0118523003a005c5db80ee8043008c4a68021017e248c09282cf127902fe2918017004200740378919023e1a3449083d1079e0cc4011885107de0fc416689710f6614d424b80bf101e25d44bc89730f2632bc2d4896711761bfc44184810f3a1e6428084fb039612aca6185a6824b008c3f092f5023f3284010c3d1079e0f24011852307e2342c010929b0f662edc08f897512e225e45eb8964823f00849ee8023045a0ad44e140218046008429a8cd08043031c1e483d10662008c42885230bbe174c2ee85d904120494668802101e602bc04780b1023d008610480c7078e) (ReplayFast.packedGroup 6 0x12845c64745a7ce4ec23a1c0291a3111ee92694e28373080403584ab03a6030c074847b03711ce60ed945c8e670f1409e81d28e5f1f3c0fe806718ed1c96095813106491c6610480c703a51c3e387849f092a29646b08b8c8e1f2ea452d84931ac22e3a2a9c55326c5073616f838d03991be69c1846a86130c240b445b58fba160c2da41c78ae2071a37bc20d027e565237ac3250555017602e805903a512de35884b6876f00e41db46db8dfa14cc39e46198c321b6c85e84ed21111b6e26a84d72125186685c90c88bbb02240e942138e920e0c1094005800a177202fc00500bd15ce00285728c1700146304601800a18620d3c005034d050600281408ba30014b24412d800a04b22cdc005240116660028fe28b2f0014b204595800a504227bc0052c9d133600292e4897b00146eb44b1800a1d0a245c00529f1121e002950888ef001423b4451800a4ea2200c00512050fa6002938885b70014754424d800a1c92118c00525b907ce00293148213001408441e7800a1f020e9c00503e5071e3e2951a824705bc3a481c681ff0ad415b8a90812b002c0018094800b0014300812301fe00140e9859b1e26104c21381571d41048e002812301fe074c2cd84b11e26104c6cc4123800a00cc07f81d30b32165c2cd84130852109ca868ea102461bd475784f325c630e44358e0f102e3594ab98e9a81ff079c118859b0b32074ca8680050f521edc25881230066105c9d9815f0e76559c74d84dd01fe35a437b41ed89e656320f3c00503ce367c11881d302be1bd477084f30bde00cc71481ed0f6e4ecc385872b1d8a561c70a832b0df220540de83171b99079e0f382319d92001420a8231024610b4002423183a6166c7898e9683e30154a1f41df8712434a0acc12f02c900163dd87a90d52056422881df000a119425e4005800a07c4764400583be00140e987a90b2a16643db85372a7e057c39d41f183be074c0f8953f024507c60e9958b08423a5a0f3c15703a5077e3dd87a90d5239bc2cd81d32b16398c0ef8595153e1b6cad08dfa83bf079c73787bb03e21ea42ca81df0b36122a115c5d70ba218e2038c5211991013e30588c8800b074c0f685950b32077c2cd9567049a39d40028d6303ce39a4183804f1e26398c038851909ee05947378475193a32a41158529195901c6027824d0dea39e2027c24d03a6048cac588071cc50016ab3824d1cea074c0f685950b321edc2cd804f1cf201c46ca80051e26398c27b82ff02aa0b6c1958e0d1c4a211c0de88971b8e209c18b8527189d08ae0ac84510b2a165c371957880e3013c08d81ed03be08aa027c24d00e21bd4002802f009d01c603c8077090d013eab3824d1cea03fc0e9958b1cc61bd4038804f02be3894091824b042a0fa43fc882f04620c5c200424daa86074a0f3c15908c611420e9c1d302b211443d887a90b2a165c0f3830b025e1d920f3c1e72725074e12681230dea074c02384cc8ad30ce4586440185fa3832126c1df03da079c30f840102c1079e183824d060a0c040f3424d8e1e15a4091815908a21eec3d887a90b36119418083071d16390c69287851d221dbc23186a31cde39a434c8bb1049a32fa387c5690c03342409141e782b211443d887a90b2a077c0f385970f7d093612684750c0115a62b487bb0f521aa431e45698e6e0d242b4815908a211942fa81f103be03b43dd81f10f521aa431c80210c260aa22b4c1d3099b15a475084cd0246074c695842f1cc5133621684cc8def17a469346db883a048a16dce2503da1edc1958e0d037a347c16d45698ad234fc20c8e788ad3108c20a8d248ac3184c31c44cb89961172266c70f0b32166c73c8e630872543469244879cd220446f643038dba171c9634163902e23720acc56902c605642ca85990dc614da0b1c4cd0ac20c0cabb84cd0ac20c0c0918163090e1c64387958b1d41158624385610b2a165c512430f8672312a181c3030ad205642ae87b103da1ea40ef8789061e1bd40b244cd8ad21b8c0ac43038ad205643d887a90aba0c0c3c4416383da077c26686db02c6550c2b446dbaa9e15a2266ca0f0ad1121e2b485950b321b6c26c84cd0dee1cbc24385f72a8a36a2397c6db09b212c237bc6db09aa13643d881590f5215743c48569061e365236dc7b102b21ea42ae87890ad2559c36d8e7509de0c3c6d146db8ad2559c2fb86db2a8a368a36dc5692ace283c3fa45698f521ec42ae878302b315840ac8569148105662ca859702b21b6c2af856516651b6e2cb859502b22cbc2b58b2c8ad315842ca85970ad22c8459145698b2a165c2b785691995158636d830d0dee04bc2b0827503da1ea42ca859903be1edc29b834b02c237ec39d46f78dee0c0436d47198b2a166429687178a4a331237cc6af0d621acc9c58e168def077c09781ed02c91bd639693b28ac31b6c2ca85610dea1bdc2b283ad0762301237bc6f50db616542cb83ad17f91bd62b086db0b2e0eb41d886e48ac31b6c2cb8561075a2fb22b0c6db0ac21bd41d68bf48deb0ec436d45618db616542b083ad17dd1b962b5855f17fd1b6e2ae81e703751b5665d849715851b3e00c806e8d4314a49d24693888a1aa2346c67b0e79095e23c8562839b0cec0e68be506561e8c12b467b8dca1b7c1f644fd8fb613f435445bb85760b345ae440d8c1a17cc2dd840c8cef))) (q (q (ReplayFast.packedGroup 6 0x4d541ef4279819209d435581c100da0274064801704ea0c041db93510442173c35392e71a2a0e349be83df074609b4142827906920bac12882da84f30d24388827885d733d459a8c6f19f20bac61a440f8eba4d4a13cc40f08b6105c815827922ad116e8a182792019103e80b827922910d2622d8349082e3fbc13c9124856711ac23884570b11083e43f820f0566197c5b1420f802e0ddc43f82b3041d0ed605080af004a0ed40bf883883831a9c0e043418fc2168216dc2b316c107060648efd038203c2142c285177a40a2142c279050a4552107cb5516c62b341798b5c838303240e08efc80bf017c20741c18142005c01f830b060213fa09dc24f048a3d62075c05d04750326064813b01d6067e9a2941f2ca104ee06480eb04ea067c09d8d1515da5944152419f819203ac13a8831284a3b5c3da87a70f5e2bb4345868703820b6a09dd4251dae083c576868b263e4e32064c13b01d603249a2413b81d609d40cf80c9054a04ec57640c981d6502413a861d0191067e07582751062509476b819f01934d4406442f785be00120e0c33f0cf61cea02cc059048104eea8981db05461e3430b86870cf651a2075c13b04ea03ac68a8aed04ee0704287427780321c1209dc0eb002e04ec49382f7068104ee07582751a2a2bb400b830b04ee0e3472a82a9027609042e685d50ff60882255c05f081507060e080ea84ef1c94180873881d71a9c13a883104ee031c13a8cdb055203ac42a945481d709d400b80eb1a4202b42e7822084ef09d441880c7002e082407583b5015e3c0c255873327a209da075c209018e0f1c1b280eb03a602b4036904e8a771a0c1e387e10a76079a430c4ef0c31214e30c84f317a520e6172837490571d5c1f64705802220e2336c82b0e0a0fb213dc27b20021084804427b885a19b2064c0c904f622aa3adc75b07d9214680b900d08323cc2412c5450aed1d7e2bb857d08e11b16243937a83470d940d183b48ca72cdc23545738ae6194c27784f12329194e8c784f3238115ce831906509da41b222dcfed04f2448a1a4d12b04f23fca141c4f309e248ca135c4e909d6139491e42698e0e1c0c1f640eb878e09a41b283f103a501fe32981e6802f09d400b807f0bea37ec998932b0026010c5a38eef04de09ac32a964b0786069c126816680ff1a9c00b8275161e4b9c1a3845a802f09d49a883c7002e17d46fd9331265600445a3807f0d0603aca6e9375050623bc47a8852850709d400b85f526560f1c5a3807f0d0603ac998801129ba4dd46fd935105060a0480590151e5d03ae99880430bea4ec49e68613113615cc3f086ff09ee241418987650caa1554362875e80ff09d400b85f526562d1c31c8613110224441a48850802f09d4075827700fe4d44412827501d609dca6e807f26a24cac2e6817705523f9400b40eb84ea03ac42ac3c7007259449e88221018e08d433387190b9e05dc3c6808904e205fc29f40eb80fe09d49a895ae80ff09d403f80eb04ef00e411081770ac60aa400d940681d701fca6e828304ea4d4443088ab265617340bb8fe5055101fe353807f01d60704b2840eb80fe0a0c13a935110c222ac99592b10c3a173c0e68d21281101fe140828304ee0f1c13a93511062215401c93d1013a088411a86670e323b9c8a385cf02ee01fc0758d2090ab0a0c13a935110c222ac9958855256251fc2e78d21067a521240fc81f12163e2c2098f889217107c21591c891374ec419f93cc90c30a0c140889a90ab243c430890b10a9243e13b828322aa4504485c4291d7d23d620c88f4920f0aa40b0c1db03d21c940b0490587fe27c2481c4271f2523d68ef82851fed23be8ea82851fe923867b99177083245e2468d17b1ee610ac8bb48cf840206da460c0472b5d22de45b91d30842472245bc415085a47722d5c5ab2bba47a420b91d8824f4f9409348aba4be3c547d484171f6903267b088ab01923d8a455c41708323d9a412c8532b5a0a144128ffc91373cbc7839028912f05340a981d2904f04bc3174017802e209c8e4485187ae0f640ed948e86934cc400982f106922bb42c082a9155209c40f188509103031c154817708f20884009803928c23c3432d487f96ea2d7c56c8ba905d62ec2430d13304f647f242ad12f04f64752429cf99050a3c9a41fc83f1ff102e603f80b890a31e8c1b8483f81c6037c7c7483b8fb60a843524839803614fa41ad64b04e120be6c284931519209e8ee84311f1503ae06380eb271a14fc0bf8732904b10c47fa481fa3b23e3c20c91cc903b083c07948199d6a0dca40ac67b0b09204e0ae814f03a52046a7a9588901f078c0f48118900f0fc497b41ef83ba07bc07945e3ac56178c31e47f98baa09ca3fac3a108b51e863d0870e8fd71dcc3b892848fcb29f415a8a9487bb1a741ee47c18f721eac39e47bf8c761834354475384de592c1378eef0baa1d4a3ddc67d0d511ede35487b50e791ec631e8d1500411ea652c852114ad1e8699f8d8f056a0b3c2498c248f3b12542498cf68f37125458e47958ca611723c3c22d0c76183c5e341d58c9207523c1d27122d6452c8f2883724cd1dee88490ed0ee6441236ac6d509422a923bcc2b7059a30623bad2d905851d961e1819b03cd121601784851c791d660798de50232120a0c1c1830eab05fc01247538a1a18e23a5ca53092e) (ReplayFast.packedGroup 6 0x50bc22d496f92de464420a919c92e32dcc15e8b5492df10842169186926b18b449a8c9692d324d45c24967a5c2360c277929692cb0af4976495f85ea0a424aed1e7203a0644857495b947253c2499d025032242fa498c93312620b3caf84959a6f606624abc4f318710da61b4956f05d925565d08b8f17520bbc5af492b84c624aa4a9c6ff09011be62ea85cf0df125463839442929f1dcc0cb96268193087414480c8928f0c2c17d89470521253691a90c109e64a4a49fc2d1127d252e5579070928f251c6f0493392662c524a4c65308e1251e2468576904b11ac412847082830504238494589aa4a224a0c757271e0db23cdcb1f0f362cc249fc2cf15290df65838b2706fa2c4249dc93b159524f6af395ca92772d2c5a882f3167d24e649c82b905a22a0a49ccac7056e30da49bcadb17562ecc59c8b768a9f138c247454788f20aa2234c54f0a8e11a249ac62b0c4e2e1a499d5f1056a2bd2498d5f105722bca496d24109e248e2495c23507d923d604e845c8ecb21049618db883b307640db44df8fc21d920d1c4df03450f8600283e0914700144c9412d840204b2141c4eb05051cbe250872e835f1f440d7419d89e606721f5c7cd07d51d7645188f48eaf1d5c3ae492985162ed216dc7cd05b5249e0fc93588d431f3c350492382fe38c216ac00505a920ce2f688328acf159c58249218072319a140c28115c51c063e68700923f0454b2a491b870659120a4c00502911b266979611023113868dd91bd22fa456c33b9128855b138415642b388e2194c36482b307d909ae48d826b16552476100939b100d246e919923709e2422a187c30f187a0cdc63f42ad89ce0ab2408caa710211be62ed86f8902320445be4919a3da473427990789023295415d8b5a8e33462483484f323590c8e191846a8d9f0914886428580261b3a04dc6a7050a2044a9f80b11022026ca9a87e725b61ddc68880c32b4215e46d9409b902202c4353809b17ba2464082832f078a184c6f287188cc73574331491981362044430c2e1013d136626c8861246124466088c2307062bca202c7c50809243e5cd8c5316f914f629e83af13e11d6614789048137026c3ac490ba1be091c7bf48ff8226074a3acc7590162204247ac18d048e346a477cf73048e435a455d17722f6104c8bc4759850a1a9c40881bd27a61d64148953f007220442358eb51bca0234007801b09591a3671e949725f90d5e31887e106ae1a32451c2450319226e5ca8b8b16d205d45ad47178e2e33523acc6a72a7e0bd41858811007235ec5ee94170412194c3ac488d962e0cdc57d48558256059241ac13f106a5392429c85510a5220645191a8906b1ee422d47fb906a1fea43fcb7316ca0cd45bb4855856a0e241bd8c1290a70ad4578837d15ed20e60fb952324961bc45b5483598b20e241bd8b789057104c88047fb95ba2b44569478985ca0db23aec2e706dd03260648de081db1114076475b8a7a4e623a9c08904e51cce5e98853278e1862038c5270a5a01c2142d1ff102103169f780c3018a0a1439c45558aaa11140f3466d8cda079a297c7e10a5d08ee19e823a85e70e0c17947198cce082402e8719047d1cae3ed87888e231a0cae4470591c21dbcac046178c2e149c2958c028dd323fc97d46bd826204ac01246ab890e1322351d1e523b210548e6468b8d7a111232cc733011612b22e8c3c30ba1103ea9684c7081d0fa6111823d031a0fa230bcbf30a5a2fba2ffc6a326ee36ca2f1c56517f917460c188128b43545c56a459b97ba1d62287c2df2ae111ee2b6856b15b9117623d845d131e482420e923488bb578420d8ccc88b71744a7683ec876b14cc9d5436795b62b3c19a8ad286cb52041b28437085646421b2cf7508523e0a1b1c36f03110d262e685d70dd10c8e22e854d08e10c7e045818508b909b62d08500834700ac39541778fc214bc44386a50e7619f433d413796e22e2419a8bb28197032c13640c98cb64e0a04dc7db0135005e0b7831e800b0014064801704ea0c042fa8dfb26620c2c39c8013026e3bf44888d15071a4e7ca3041379bf60c041858c5f2662004c39c81370b720b0c341940b25b20d9c0d39400828315e4a2641379bf624c2076c65907d9001606482751bf60824002801701da0c041858738800b05041a38209028209d4064801703464b9c0bb83c715da160462d94251a42184c191813706ca0d8c00241a384120504064801704ea0d241e380c7283e1a0c2cd808103460d9441a434982820d2c13a8aed111a09d400b80c9015a028422d8eb50036143c1da417782ee068e1e39425026e09320a0c0c90bc6032400b82750692068c0a045a1807a059a0a0c209018e4fbc01a863d02ee0aa46e1853f0c2605049c641a38412031c1e3941f27a61a0c309866703a622340d1417782ee2f52287c5ff0b9e1d4a27fc5f52655116e256837589064fba1a4d2e704ea2042175c7cd0e350b6e3e787c519ed0b161ba87570eb50ab613590c8850b04c427a41f383e620aa13cc4271ef5083e8c691a708563dfa0e0d1931f0a10648cf40c9802e09d406481c104f200d410782c323860f041058594841f070406486a725ce0a1413a80c903821a9c9738d1515da035c04e801706024d4476d937d232e0bd41c683a30f4a514c156870f249a083a156c2c5055a0bac19b8c0e850b)) (q (ReplayFast.packedGroup 6 0x5762162c7ad0f6a1ee433642b380e21c5a133c4d7245506b616f850f0f5a0dba0cdc1ad034a182a051c0a30c5d04ee946922f2176136c847411f871a1ae2064d2ff24c24844212924080c703240bb8063023e032409d872d0e4614d429982c519d618cc318851306fa10243d78681076a066c3fd881f05ea0aca0cdc445072a099c17394ad03ae078cad484ae828f0aec566411f81920b1429e8063058a4cbc14780c9058a33ac09d85130fc21aa475a92db076a23bc3d4406380c6032409d87e10d524b6c1da881880c7047c03182c50336010c289814688131434064419b858a144c39c82c503364b641bb8ceb019204ec29a86310a16018c04d83af102216cc3298572858b03243198568833703246758739013604ec29986310a16131c96c881080c7047c27f80a7013633ac06484ff007e18cc3188759265e4d1409d8513058a142c14785331022131c0a681530fc213d496d840911c2018c3fd81e30336564a162c0c9007e04ec318850b09fe0a3c299809b0c661d64675932f268a144c40884c7029a0bec0a987e10eba166427a92db0812018c0f182c50bb9131e2638312823f032409d87e10d4a1a041da811e86cf19441b3430f861e243a33cc53726ad19c62b88ad68ca3223419c83331605185654d856f147d032606486a68c131f3c69887cf0e25169e43d8a5c8a2723ec28945a5806600b479d43ff87fe1e12260c83f01c60394793419d8fb60a8435440c989821efc289821b0192051e09585630c29032667584c1033a1efc2d3846b02763ad428985f5272a1ce462f92d901920a44ac9830d05ea051c43f809b113e0d9c0fa84fd026e146475a82750d2211c42ae863b0cfe12f43bb87c310f6570c25085a5066a446c4b68678833b13043df8513033a058496c4513875a209a0cec4c10f7e026c27e813b0a32169c4c68ceb0c3e06745288a5d0c12144c51b8e07107106760ce861586160a4417d84fd1d6a11ac238808d0cae37844a38c7b030e4b6c3f38588833b185433885ed1d6a09d44c686910ca22344144819d0d15234639c9395052211ac064c21b01920234007861107e2018a3dfc5f50ad333ac04d88ff0ad113062fa8ceb011e13fc147828b09fa169c75a813b268a146447788fb11a213043fd8367026e21fc0b783db0f7e570a260c4c1120b093c1228f5091f704bc05148efab260dbc17d939491a333ac04d85dd0ff623422eec8ef10a6567415b89108b4f041498445698e721862132c26506da078c2d344c1898215a419b888d1a8a3112059d1810b79028e05980a307e24e12042c0850bb904ce05a80a507e104960a68599298d047e08f812502650ac6276876d0561131e26385b28f7f1f9c3df483388263cfa3b8c4131eed14be9d391c70ee246fa0cec6e90a5d051e419824f033903460a380d0903320cc12782451eae104c7aa419d848a3ccc7a6819d1eb91ea63fd881e85630ac4471468b9e4a091c7ed460994a229646328a5e8a5f3d7c12390ce81a30344a6a451394a228dc1c48a5e823f464408f8f748a2300c46ec443f8c923762158d2f1056104ee09d86a6866b0aec19a8b5286fb0ffcae8413b913a04ea0eec9f32c6d04ee09d868b0bea4ec409dc1670632077404d88190a5e18cc289816713224b64675935702d204ac1ab812f0bb64dec09d855506220bec1858609120a1fec40891f7239e136c8f7413b827620cc1888811049e3f020eec09b103214bc319851313224b64675816726ae05a413a812b06ae04bc2ed867d26f60df40ee918d237646bc408851109b646f20eec7a903ba10fa1bec16902760c4417d830b13e61824482837d11dd20660b3831902e2196e308949e84cf0e5432d881904ce0fb209dc13b121520ce122824f1ea51a2e319852f0fc24f9c08286a926e20514345873c8a2300343f086910b2e1444006871f130e01fc89488fb1066468a43dcb8705762d8237ec0610a45158e34185628ce33e1412390e28c2b3dd412390d889832c34338445b8c56301a153c7e727e509b609f866d08b61ed443d861482d305a4104899104da51520b4c1691a2a0a9a1dcc4391f390a9e260883082d3059c18584c12a5e1bf441884c102d226441dc9379027a0a9c62d46fdaa5e13044c9883089831304353426d814209b22aac1dd173e14745cb41dd8a42149c5ca416983ba07ac0b445138fc2059c09f93250dfa144c36d81dd0d761554a9e49939322059ca2a9379007a02041f8499183b64fc244fc89f14b913062608166931f19e4493498da6c256624c5c4bd07d92626a0c89891f8610a47d14989886e10ac91a4987846219ea4c2c14526e125fe2fc932a8ca300b40198f388463194432a823091ff010c110405d80ba50fa3aac5f32be519c647f8c5d0706326a272d4870eaa0db2269d29d09a6139460f44d3a53a134c3384979a11642dc26a90be855b0ab4135454b88e211ac2a5879486fb25e41be8c810706315a4a4c2c1129125e61be838906f6318a4b7c4dd250d23fe5868b168ebf1d7c23545ff8bfe11aa0ecc1e103b1156e0c2855a8eeb026c5e081491099043e08788fe8e67119c2478c6c8c331dd441844d98e66186427884d892d31ee43d5873a926b24d44b4496792de4bca496c77d0ea21e54237464fa5c2259c496407f8c9e01fa4bbc149284a2f024bac545098925ce24f895488b7) (q (ReplayFast.packedGroup 6 0x28606280a1021e01b400b8209022a03d2050c10f0141045609c8854821f035c04d963081eb120c25682030999028600b820902ca02845ee40e9864e2544a2940d7808e031400b88f4818b03c4062803d02560dd2062c017041203d2061d37f0ff20ffa04fc16d23a1005e062820901624d240f780c5016203a4104809b01ae03c45ee8de501e601ac03681571aea030c00b809f0a6614d468a84ab008e088409d8115021e1f0c3d04115841203cc06180f100da01ac08a414f85ca248a09dc13b0e5a0174ae281a708d2252c36787dc827702ec08ac33f2a71027e00b80c5016208245ee8de51aea03a408a809f0a6212ac023813b10c20caa09dc09b0c7a03c4a9c810fa32e0944122882b21f5027e04d863d018a02c410480f102ae01b45ee80e90a6e043c023809f044212fc2cd82fd04961fd44a541158136031405880f104122f74074809f0eba18f4a9c80bbabd2220200bc0c5016208245ee8de51aea03c404d80d7017614cc29a8d150956005c387879b267e1a3c0fb83f70442045438987cb12e6363a00bc0c5016203c40368bdd041237946ba80f3018602ec02385350442045429984ab1a2a055c035809b067e146411080650a1257041d985a9117e21d409d861f0e461cc422080170f864c4209dc519044204ec15786cb061a0bf4246814e855f57ac2848ae12b820ecc279869f12a904562be94168177011c05d80c5016208245ee80e90136027c08a82af2c661d7431e9197035612545ac82bd16f50abe0588bdd0136035c29b870f04421ed43c74115818a02c404e80f08177031405880e9008e2f7404f82af022a02ec2bc8470822b08243ae40bb8136031407480b101e2055c10480f3008e027415794630a6258cc04f863d017637945ee8519232e06ac10e86c9022a259434b42af818a027c05880f10412055c04e806d00d6379429b8221097e166cad287ad0ab6003c4af422194de11ac2bb8c7482772e5c5c58b7d16b62e54ae087d705dd005e2f287fb029e363c498813b09da13cc1d98016829f363c498813b2b820ecc1098758827725c45ba4115a1624a0c91284f3129503a60af91ff0189031e9218fcb0832498a062c0c500da03a411085cf0276031ca738114827703a429980c500da08842e68dbb0b9e057c6fd83b712d216149a8806b0ba2204c18f846b1a42045668a871681d303140af809b01d20f7c70f80c502be026c31e800508b603a41ef853102ae01b403585190ba204541db93512b1204eca06864e822b2fcc5e78b4517b22b9cadc8bea81d3026c062863d02ae053c0af8537021e1ee4002845b0eea4df476d87a7109a0abc08a80e9076e4d44327865302750456062815f1db61e941e0814f041220744098599095a045404e8516855f12745f7849f17e1043e0368209021e031c24182af2a725284195410faa7601ac268810f04824ac42eb861b0d56145a087d53b04124bac2d7810f0af616da3eed069231213748d246ab841213443554717813625da2d7c5af25d5031610480c5068e082438b449d968a12745f747cf8a92119a3e4c06100491f0e3478bd48f7f1cb431e449d97762f2424e8bf28f734e1c11685368bcb226c5cb458b8b16179492085eb247d17962f285e724850fc620c9096815b17ac6a840a1814202b41f847a98f523dbc2148f6a8f5310dc21591668f3b10dc7d4475d85c20cae193832b0c364fda22dcfff1daa116a3accb9316c60bbc5d144cb8bde1fda045c1150116154426546978c4e1a5c621450996ba2e7c5b6850917191c5e04d9321178103d6a2280f48e271e745c9470383d2046421944c7898e2b021b7c7c90b510a961b7846680b3502c02c82a48ce30f8c1f2920288f711ec3388bac8deb0adc61046c78d72502a360c0ff14f51ae60ed81e90e4a0592155c2ab101e1bd233bc24916510ab628c82ac89a71464269436981120da219fc33f12a5196613e867685b7167416d43c58f8a551a17bc3c505ed15ee104865887b330fcae143d787b230b41eb424b8b6604ec125910c822f045c36386b881cf039c4ae42058fba15ec10241458bae1c0c0a246b9864a1a9623c878c8a4753bc11987b50a450b163d282c4887b4e7c16c843c8d171b4c562466d83fa53f2328cf871eea136c7be45a186720cdc54244e5ab3a28f4545837b148d08e63ab84e504720fb2073c5a101cd026604c8c51176118be45b91da8c1701bc00d85730041014e3608052863f078c247831e8bc310cc24744ab9aea12aa26bc93916c62ec415f8a5e817b475c05e91e086430c8426b842908563f2214fd409053d102eb1080cf01a6102a27fd087216210c47a1429f89fe18742e6829e8bbb0aa439294448b4306540cb8fd488f711ec2044573864a0a8a2b4cbb3175615bc56d453d89fe4d021cec4c30331072e0e5839c8a3b2c2c3fd809905a228f227fd4090c3a10f4b0782a288730c943c643fd93120ff427f842d08723e8227fc3fd244a10bc7dd44d79f5610dc92042658942127c52d41e186da078413244c78ade2b2216dc2db0f921f4c67c4433819a1782190c321250501c6038852b0a3a339a1fec435084e10cc7d3432f835206840e9426787fa0cba0b6d165227a48b441b921682d705b40b584c709da099a263c16b128a48da204c5a1172d0ed6a099583128105b6648816d247a133c945436f822a) (ReplayFast.packedGroup 6 0x170c02b90c7209a423c33a828b00062ae202bd32f0d3a4122027c5eb0cc61b72005c00b06020c1402b9077009e0c1c05c82f120a21acc23090730b4a19d40814057860a0c040058307017200142f5864700ae0874145904300f641e434e866511aa4b2c436825b0c9a0a5423a90310a7a41d202bc3050602013c79d800b007e4d449989073086241fa027c00b007e0c14180806f009e015c08090728207118c83e40dd820641d2005c3050602002c01c80dd20e601bc02b8101820241d2081c41320f104060af841520f50376005804f860a0c04a9f907f00720e8c83a841d20f100a61f2804e80170c14180802920e6002c5dc935080530c041828fcf0016410c3248f3b00520c1c05c82f120a21acc10c80050bd60f8c06f84312aa6077483f88030d2217d406e400b86020c1479d800b20e60c1418080d881bb23242fe863881b310ac83c400b860e0c1405c830105e2414479d800b000a3f3c01480df01b241dc22f907d0eda1e2c0df8de10d6617ac83c80f10d3a2a2c52385bd158e05bc46c93e7197a237c2638ac3277e1b7206cc5eb0d1a1a7483c400b860a0c041a7800b012b011c839400b86020c147e78f3b00520c1c05c82f120a21acc6c48d8d000a0fcc33a800b086237f483f8bf708320cfc83a400b90c621ac07b880d05ba002c08080950206522c06c80dd104509062eb8ebb04810f0600b9650872f006c00a806e86d300743458098869b005c3d840018bde000219ac7750c310cae3f392da8477015411d417f82fe1e22194c11306d10c961f3867083ff07fc00b866c828305044a4430f83c61cca172c3390669003e007864a855f134c4bc426f850e253a11cc5830f15087e7a384291e7906d627284a1161102e605c90b4824b17d42b040b98172049484940b9acca02e40da8f4a817302e486641dd8bda1ba2092c42b08523d2c09290cc836f069c1268168836b06d404e909c836b0494866841d2169066e13b806e824b42d4a9f909300720e8c209909c817310dc85a407da2ce49048af908e807b03ec042812f024a021409794c7007a02e403e830501f613340b4417b8d0e0aba0b2d2d304720ca2042c305051e54bc0b2803d0516021409580212b8a10e2042c17b051e54bc0b280b7010905eeb28828f2a5e0594145803d0c15059635385f505f60a2c01e812b02ca184c223940b047a4f6c9d84165862217d418282fb05160a3c023812b020a018c01e83a302ae4eb49a286b704ea53940a7879f088a4e043bb80710bc2059423181ef061e13820b2c78310221d2c0ee83d5048a104c87c414f8fc21cf207dc0fb002e0f1c1e080208267005c01040fb8f7a1eac35440cd8a5e46148bf876d2305030637285e3180902d605b82c080bf080402f812f069604cc0b240a588ee140202fc201025e116c097805f06961ce202fc0c1014a0334069812f08d214cc0bd83c30402057c07d80b50f46053c244805f06561754235846704de06d4a7b414f825e053a05ac12f014a03040af80fb016a1cec634814f091102d609780a50182057c07d853307861c842cb95432622130c05a814f82f608041cb81bb08c653ea05ac17b08d602d421982e50e0503ee34286891029030607d80a501a604bc23480170e62030410f40fb814a1a041a680fa814b08040978d01072e04bc0f4853302f608040db80b5014a053c19240a5840204bc0bd81b7014a11940f483c3002e066c06a805b0e721cdc6bf4469873653a222dc48b026704cca7d434d8e46137a060c34d018109a62f786dc80db01b4848423f830a13220a2ce0504d10126171814480130024024825b052608fa0a9c93f157d021618582fb10620084392814d008e00740958043060a0c4423495af010a14720a6d4a511f902160a983c7029a0214392889702560c2c188845a88d3008441893570e7e324c4898ac50a3a14ac5a18d170bba018424c445b8f1615f40e58188810b1664042860688131b8c3ad420383b607a410143df83b607a40b243b38c7a4ec403143a3802e58221cfc055073b00d4037412582a6005c09242c9843a086c13082c912550dd60238062867f17d43088ea486570fdc2e68c6a863f1f7c3ed8830857b17c4396822311250ace03c8e85292e522a157c74f28b507662ec81d884971e941cf42238efe1df42cb898a8287050c1ce42219f52091c87e40a18142074a104d551292e35ca101c03702c907be9bd816a80031ac4005800109b612e41fa41d191f2229442b81d083d7083429885b481eb07ac57480f50b722b9207ac017079203d20f5c0171af1049e35980fd024d06e6954918f2362133c8db418d8bd6210c42280f711ae172c47286610c421b620b6c47b081104ee3ed8eb50f0904e604d837706620f2c35b8a5080df005c037407180e20aca094c587037d045600a801b00dd035602880d4821f10bc08740f5800a03d2087c4151f6503d64258aca81e7161c3c540d78f4a3102062c0c52a2224ca062d07b1ff6064c8f940af8f52458a050c5050d8901b60c8900a80d717242e08668802f005c097806b03ca005c2e9806b031a088c1e08017075a1dd2035c017015e0284036801700d6052c09480c5037101ae104809b014201ac00b806d0a820eb41d18e1f01e5028605080f0818b120c19740a1815e005e104809b002e02840f580d70c7a043c3e0831102c9))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0f0400b860a013c0058f490052432c21b90b2809f00e41d1802900160c14865909b02be10848614029860a002c027909b0052430c02b84152121015e182800b009e426c01490c32a7e108c7a4404f860a002c01490c3013a3d2421a90b280530cfc0af800b060a42cc84d841f1e91002e1838305017217ac002800b0ede00a4035807907e6013c018867500f6139c06285bd11b2237c36c870b00ae17d431d879f0c1e1844073815f020210ac1f8410190663d0a02bc30500f20fcc080815f00ad04061838305017201e4027800b0ede01ac03d84e707e6253421490ac818b0314182929e81cf02e49ea90bf0a8a050a03dc5eb0dba4fac6fe404f80f201ac0278307060a02e4005876f000a17ac7ea807b0dba10a44738fd911ae16f4062c6912c6101ee182804f060e02e403c8fd509ce3f5c215815f1e4501e61828079009e011c7e84079808e01e4182807b211e421c0af84371e7901ee182807902be3cf419f9083083e421a03cc30500f200e403d908b0746420c20d908680f700a418383050172002c3b783010bf654fc22f878b1242005c353809880f30c1403c8f3d060a002c0148f4301c61a7422f826f1e8901e61828079211610d484340798052013c18383050172002c3b7830108be06fc3c580f100f2039c06f8a4680f306fc0708a47086a0312035c029009e0c1c18280b900161dbc00285eb05e2171c3598fcd0cd2236c405886900d637f482985fb07ee117c79b905f20b2065c725406b860e0c1405c82f10d6601ac023905280d7171c0028307060a02e42f5800b0ede0bc402786b31f9a19a446d88690d62416c357802902e6139c82f905d00d6557a014c04f060e0c1405c800b0ede00142f582f1008e00a42e386af0d661ac43348fcd20ae414c82d88d511b601e4018886d10d2113c471853909ce130c82e806b8a06057c0814029860a013c02383070172002c3b780050bd600a436e88eb11ce21a446b86690c8e3f4c6fe908480af13fc215821e80530c140238307017200a484284e72146015c853815f08623d0202bc15f067e3d0420c909480530c140278047060e02e4005876f000a17ac17883e70c8e19a446a88db1016015c7e8905300f208643a193031e7a17f404e8a19210600a48194057860e0c1405c85eb00161dbc02780050c8e19a446c88df0db21c2c46d880b11ae0f9c18082f10662015c03c82b300d601ec08088d30e86057c9d1407b8172139c82e90610862057c79b406b85e20c142fa863b276217f44658215043240b202bc307060a02e42f5800b0ede0014323866911b2237c36c870b07ce013c1788fcd043204049818fd90bfa527a027c04f08ca015c18383050172002c3b7800505e201ac2fa932f00f6415c82990411d0a235496588410ed20a4c816823b2682040e79b841920a901ee3b785eb04321acc0609047208a0f9c3238e85260623642fe88df135e1b62035c03f060e0c1405c800b000a0c0403580f300f6030408181d52099040e183830501720014005807b01820c0403580f3007e040c82281d58516005c3564103860e0c1405c80050016015c03d81010852427a080c3e30d6608643b785eb0c8e3a1498180e591b2237c31186d880f70c14178807b20c101ae02b8307060a02e4005876f000a17ac178806b043a0a2c05886a701ca0404060905720a6228c14984d682034114218809912423cd2060c76f0bd619246b988d5259603dc06040e5a0c2429c826808186a20752035c057060e0c1405c800b0ede00142f5830105e20cc4035866911b2237c04090612162423c35986dd11a610ac0af8f468103001418383050172002c3b782f101021acc03d40818bd619a446c88df1346268498186d90c4a2d42035c6410c8e1924853909f208e1a6404088991a42302404d93f3254659da027c057060e0c1405c800b0ede0014180878b009e0a2c997806b0c8e1a9c072909e80d7013c997828b06020c1c3c583050172002c3b7800505e201ac35986a720b2039634e8c0880d700141838305017217ac005876f0cd2236446f804f265e0c043c5828b1346268436e93030db24d44311864e809f0c1c02b83050172002c178804f008e01aa060c6b304b901ae3b785eb00d603040ea835120a613b482f40c1a10a13b4852406ba09613b4822404f860e015c18280b900161dbc00282f100d6013c2de904120ae416446a92cb10da1da4420864d205a0a4c23a934120a9013e3b786b30cb2013c323904680d71a74824865920b1015e0418307060a02e4178846308c2015c82f905320b213b403d806b084e417202bc301060e118c3c58461007e0c1405c800b0ede015c15684d90182193c9979331076a02c407284ed215e42fc0af842b1e890396843826b208a057c1a88f3d01ca2a2a060c057060e0c1405c86b30602118c3c5846100161dbc00282f10c3e040484690870d3216f446a92cb01ee0304822864904b90306145865711323484604848d054e0302080c461060e0c142318057055a02e427690bf0862057c7a2405786020c1c231878b08c2020c18280b900161dbc0028bf50cb2015c14590450852412203dd05308524162035c307060a02e4178805720c2417c8299059265e057c8208f370d3a192401682b080af0c1c18280b900161dbc00285eb0d66196436e88e511ce235c2de806b0cd2) (ReplayFast.packedGroup 6 0x105c02390d8818f001c49e40c38842001c86d40798ede01e205ec0c3018e3d6c12280bc818f094405e40c3849e02f60038f4e81630a1c96340af800e0c4a04ac5db06ae1e7a048c22b0a8e0082040c0810129020e96588290ced020606c8f3b013a037203ec063004101b627680b8809f005c408404b84be0db40f1814c805702443f74029802e29fa00fc2bf1bc500363098984801709541484007801a0c1c02580070016011c7d5400b860e001c025800b008e48a2005c307000e012c00f8437008e4902003c047003e003418095af0016001c015807d0052179c025806d05e21dbc027808322c60864359812709e2488c231921307ce191c040818d016244ea041c029086e001a027c07d0016001c014804b00da0bc402784372009013e235802b0bce1dbc65582870412013c8b1921f227603f437c8825010611344234083811a457c77b834f062a256c139404f8d32573c725400780fa00a42f3804b00da007c006800b06020bc40238f891f421dbc34c80070106236c40580af0502013a057c00d009600a42f3807d008e0c047c4876f1f421a64178800b003e01b4003808311aa15747b586b30432023c231815b1f3e18141f386d6810716f433082870c8e3ca42318f9e800f3dac35980fd0ede11c42338fa5010613c448b81270cb2239447380071eca235c1459659157101f6014804b001a011c3ce92268053012c00f8029008e48fa014c04b003e003401480471f4d00a60148047003e012c1988305060e0bc4005806d074e13ac18091d3244a01f480485eb0ede13c491c802b0d3e118c90c864722ce03f4090866080fb459c359876f1cfe17ac1438e4b1006202440680f711be237403e8ef70db24b1c2de83530de61f3438d86431a9100a6005802b0bd601b400f830105e200a48f4916d0ede049a014c00b005617ac025806d003e0c041788307017a049c3b6876f0052474c232845f015d02f60239166809701b400f800d00160bc405e92e310d6205c456804b1ede10ac8b6404b85e2002c05e806d25c621ac40b88ad001a012c061800b017a4b8c43288d710ce237c279807a8187007c1f980c6817b0c1c00f83f3001a0c82036c01f001a0c1c0238321017a0bc4180800b003e011c03684f325c6219c43288df11ae255c8b0917500f7001403d40bd860e0bc4180800b001a011c03680bd08523e3c7df8f6d1f7a1dbc27992e30d66132a05ec047086201b2057c00b06020bc48b08ffd23c603f40708005090901b600f800d060e0c8400f800d05e202bc00580c301ce065400f830504321acc081815b01ca48ec91f806d21fa118c2db80bc81cb030c07381030016065400f800d01ca48e480490fb08c616dc6bf40e581ce1dbc00582190d660c1c00f858b01f2170c2e2818d22be0dfc07292c681f3030c073876f0016065410c86b30206056c18080f9086e050a07cc00b01ce0654183801f0b1603e42318437244503e600580fd02c603e41f383250b6e43ca0b1c647086e484a07cc21901f1056e183801f0b1600347d28fa11f523e9c7948f5308c61a643b785b71f3e3e7419286470c06056a081c6b30432002c0ca8307003e162c00681031f4a3e847d48fa71e52118c34c876f0c0a3e7c1f3864702b7232446a86608207007c0819227086e48fa081c00b032a0c1c00f858b03160c043b78103247240242319219010244fc00b892882071dbc35980fd0432065430284370286488c231921307ce191c07cc84906fe4c0a073c01f018f003418095ae8187007c006800b06020644ad740bd884a483a058d15f05160d3ca8a8d20809710c47b84029a3f24a5c3b79294803f17d400f86110ff9007eb1885f5003e4cac053932d007e003418082f1060e012c39b879f0c764ec4222860f0052099c3bb83470276011c9a280b1016e207c02bc4e50ff6214c0df404b801a011c0b8401f808e17d4b18834b0f3e11143bb847101ce0c1418382f10602002c00685f500ae58c41a588cf0c76183cad2801f0afa194a00fc5f50c7617f43cf93b101361a442c484c927321f6c00a80f9003e4cc413a82910ec2030c14994dd0f2a012c017810303da02f4063819102b5040e19281031ea63eac7c48fa91f3e3dac10a8af90bd6191c3599304820700bc06f8103017a43fc0c88247146d056e2de812182c60482081c0df0206440c87e822105a9040e06f85eb0b7a1a3446a920321e620a41238eca80970c9442881ed1fbe3ca48058fe920060854123804b045e17ac35986470ffd039e006817080af0c0402b801301120a44998405783c617d402b85db06462aec247405788e211ac2a681e503c617d42a783230a9636cc2ea824d0c75003602b821d124200e40af815b01ce040c0238305060e0664005800d002e582448f8594837f0adc6108c0d07a230720bfcc2317120adc54d414782fe051c51d82b5146d05fe5898ad3147e2c5c1e88afa828f0b340a34143a00a06448e64103802e00e408a9651020300742b1881081cf011c00b815f00ae087401c800b06020bc41838305018a01bc08a965100a2040499680e6820315cc40840e7802e11bc14880e71bc2158c00e40e7802e053440840c584d60a0c15684ef252101ee3b785eb0605003611484e9001901e603d85c7015901aeb04862e80af00e419e93d100de01441a38334809f3ca42148f2c8053)) (q (ReplayFast.packedGroup 6 0x44455a82bb185506e60dc8525186506e60888ab1057630a20c6c5c70ce9035606a81e0828f026c396850b050a0454090867f0c1e18440ad815d09622fa4ad28207007206240e940a58e5a0f3c2c082d903f1027e05281670462027ca4c84090445027e0528167046254fc15087db013606340ba80410ea20a143088039076e01bc02881470922027c145892c828f4b6c3ca409f814a059c5e382a10fb605d404d81150e9a00e4118875103be0aac1db8275123a10242f8818d042a16c40208611106a01c4a9f8def0202051c0dc82af07b215b44b7809e8463026c08a8230814b0a8409781310256091c12585f50149091e0958131025e102415085f1014a088ca4c40a58fb6026c25881750ea24aec0318151050a062405242318626092c9cc8bc70e9908be43d82cd0de90446642852d191103ceb0080f3062225fc088400380060f12115c0032a6d082600194c283ab000c410417380062432094c003119904461d8812881e70ec407940c5855a09ac062806d217d041e80f869b2041020e2fa83b2808317c40ea83ec8007096c1a18041000605cc022c6110a150106126804108620e9a020c3a707520104088839f072501060b985f902224cb41c58385000a17a4041869b08a9000e1a2800300820eac20a8342800701040b983ab000617c4022400380820eac00184190751011620b83a68007041c438887d02e6000c1af80410756044420b83a70e5a055c68980450ec20e14117844904ca0e92083c041075605cc1238417046101060b985f72cda0442001c11100060104a3c817280070eac20a834300061374104810711221fcc124420982e6082402240038006218c3f8888f0832091cb31822a8007163c2c88259096a12cc00185bf07e908ae1158249882e091c0b98249080e37740ab8d7c849310641248d0e84b322443f98247083208ac20b88910fe6091c0b98231872637741d3422b822234f41cf8dd084130bfc1c84111822209240224111870e0934018858f0b1a0e1408883a509de08c44714111849a04441d38209085a0d0a104c111074e08241a2817304ce0d7c12686bb07e6140caaf846a8413105c126411182e6099c1af8387049a0e142f686bb006217c408884e906861cb468987610efa1dfc3c081bf051a0fb40c8828704120acc1c58657070104460b985f104ce0d7c1c3824d070a17b435d85930b1e08ac1c082592abe0444994845309c60b141f681f90c221452133c387049a1374b31886f10ce37f41c241078d6a041c25d4249862205ca117c58f0b1a13bc01985ed2bb505ce1178173070e092423283aa849305cc1c3822f06aa0e14124804525c6218c436844904cb118c1c0424982e609741c3422f86aa0e140b98387074a08bc12483ab1d1e22d443392e3008a097600b803c849305cc1c383a5045e0e141aa846111620e02117c38506aa1db42f58173070e13b427883ab008a0c641d3846107021a6c95f417386aa0e1411783a50eda05cc126422f86aa0e1412e824d04920d7c12d8343011e163c2c8858d07e613cc11785451a96330a12ec355070a09241af825b068617ac04785930b1e0114086830b00860a34143876f105a0e0422f85450df625d41c8850301820e2c41285e129e21a045a18c2f002e33cc15f8abc84b7011c1d5842f082a0ea404e834484930924126c047075509260188d4e848f164c2c8840281431524050423190ce064c2ba422f870e0e041d585ef09e608aa0b9c58f0b1a05cc27688b28457112c43c8e92845316ec5c182b71839088eb25879f112617c4ad18214834b00d40d281d2821f345c111842d021d088e111842308423e9a111c3b92419007600b801c84430ebc75d81ad0732143a10fc01714f2087c2dc8220843f005c53c821f184d088660b82cd16b5087e1688b5a8433187c05d40fb82de0d72052c0fb0149085607d822283f303ec15e41f381f60cba02ec0fb00b907b607d898683cf03ec118407f81f601fa0f2c0fb112d078607d881281d703ec07541df81f618020d3c0fb034d075607d859683a703ec2ca41bf81f612f20dbc0fb090d066607d8450831b03ec200410981f604220bac0fb03cd059607d81d282c71f9c2bc85ac814303ec050415b81f61f6c3a884bc829b05343f092db0d4e4f9cafc816302ca058c35386330fc21aa422293e71d6a05d45ab806702b505d60b195f90d4e1f8435492db1d6a0adc5c181fd16f6187c0ba8b7f07f632e429082ef110a220c3c9879110ea22ec27d843b0b4613545be417581f618cc33e87e10a6609b41a5867282cb3c4c0f88243045a05945b382b7181905960b28c19183a32bc60a416582ca0adc5bd8caf170505963bc8b7e82c7026c35393e70c661f8435484452bf22a5496d8a8d14ea001c36f8ebb0db62a140ba8a9082b70d2c75d8f7b07d209147ab414d81361f8496d95f9024d050e528849716f5049e41784a11b0904863cf8892820715bc0fc8e1d264e06c2036c4ef00d903f61328a5909462ea207cc28b051e086c10e800705be059207bc0fb036d039e3d681f281cb03ec0a8847681c31bbc41e40dd872a053206cc56f03bd031e07d801702ba1652061c4e709d202e205dc007017502f635c92d8817702f457580bd0176091404e9196817702f4061809d21f6440420980ba8187092412880bd013a030c063815f21b6) (q (ReplayFast.packedGroup 6 0x2a3c19c8a54849b14c46ef424ba7964c9c9ec411985c2046211fc7a517c506de6bf8039002e35fc22e815d03a601bc14281b704921a9c01094f104ee1a1c19141b7836e08fca974249817e1a9c0708d7f006a005c1e0828b0c1508fe6bf83c10072005c07082890d4e2a7430541b79a1a11720b2c165036e08fa121c811017a0072110c6b30ede09a210bc7d90dc61b6a049c56f131e024c0d841f98662028e09780a28197032c8f640eb81d602ea0d2cd01034a53ea0f6c02d07e9079e0f3850e80230044291419f8062067a0b4c00702d1077600881f8833f09fc0ee412d800e07b2074c13d01d1035647a83fc80b31a0c02c40d38ef21b02067c2df064d02fe54e80e0801703840058bab2bda035404d8a5d00162eac65e822e801704b40678adb042e2ecc2ce856901a62ddc110819f175e02fc0b78383268612940478b390742002a0cfc221019e2b6c0698b77042e2ecc13a898313021a443f4819f19b9088610b8bb301a62ddc0678adb04ea260c4c08b8701aa1a4404d8a5d045e263c1108519066202f435340d381a6090c06a809b0b4d090e0698b61002e297415f85b9175d034e10b8bb3071e097c06a80d32815085e10b80171bde2b12110c0cf15b62e6c2b6859d06f61cd4788421789fa04b20f3c7070441067e04d8a5d09364b6c5c8412d800a2d3a067c0e1019e2a7407b40cf865a026c52e822f03fa001c09680f3176616745cd8735019e15ac1b78e53281622ec5bb8c5504aa213c3a493d706b61b2c16b83ad025e0c4a096c12d0136127c5d7412d89422972069c5b9170e033c56d809b14ba034c5c8849701c21d8465e8bab01b20cc43928739033e095412f8936819f033c0f480e1025a0eb4a7440f7802e2b1206acbaf170e0b4c05fc01714b9025613d9026810b293c5b982d316e9004e00980110d7900ae0158017050a54fc3f092db0fc21eec9f3832301a900ae1a5802b002e0454a9f8085013a0c3404a82430b7202fc055c959102102160158017046204540b483c106ae0254a5c822d05da0c4c0f382908057005c08a828502aa00dc0378151033200ac0ab831105f60c2c09783570c6a195c22b8362805754fc235400981c200247928f8505163d7c07080091e4a3dd42f6827500c6184c04d86911be2236c43480851f0e4b8c01540858a1609e401d402b810a039a004c0630d2202ac7af821704ea184c7ba803107c6023c7c282910bda03dc6f88649087e077418588d51e724b2c004802a81570a247b986b700c6026c047898d1d6a11ac0558a3f146e0ad451d825f29061392055c1c30c26026c2fa828927061adc7b9819101ce0c44ae88e4705f6139411e8711015506fe2fa81bf0c6d08ce5d48b852b663c42109c3ad015d051e0a387be82b7059c4f38035100d016e28193350a92552402d81e482431cb4285812117d2056c31e420f80c657ca105c72d0a1618443078349287a5692104c1ff00462c4a0f6c233059100ee0f6803b2319073618880e6807707347bf803b25d24aea0f6c1cd1efe469c04e94aa839b01947bf820f1f72469c20f919b0eaa50140dc850c8387184c333411d87f611f2017c1bf0c7500ae017811d0055053e16d85a8811717d40a787e101161b7c349408b829e1f8400387b70bea053c3f086a91576070c01c806f00a2078404e8243029e026c08a953f0fc21aa40e684c501161f3a0e6c14f0136070c01c811502ae57e400385f5124254fc257814d05ea040488685b3048a0f2c3a589188387053c0038374829f3454048c0170bea2f5400380e1069a024410d819b02c1052644f85a10291032e8f5876d23cd02f62fa80bf276202f205fc34b017e18c406586ff029e07b436340cb817e18cc318868300b207b431a853b04c6032c0de819b04060aa20a4ca5d15320ccc54340f78a0e37c207ac0171489039e83480e7008e4192073c0e708563ce2073c413013a419a070c0e71a2a005c00280e1149209245a581fd04161a4417487cd161e039c0a481c32c5222ec4278213067603dc0e68a6116a22cfc49d80f507761d241c194290d2a05bc10486eb0251084e1058017000a038434882e9167a1bcc1058017000a038452482491696070cb1488bb0d220ba43e680e7068e37bca978a6116a20e3459f893b0d2a08aa0e1c249000a185a070c20b0d22005c587829305d20924073800505a229ac296862905a200140708a63066e070c1a38def11f2298453888c3124e03d2070c005124a1f3419d80f7039a29845388a651d8203d40b7892704260bcc1ed88bb0d9a1b4434a869d0456038459c420b81ce001410585b91699082e073820b071a039c002824b2696300468a8c07049a2f2c1e8801714d9093607381cd0417039c1a38005041603d453080e6849716e4073420b81ce16e400b80e71a2a00141748bd104923004296820a84931c74073420b81ce082c002899b13323004124931d063e263c6044249868e039a07bc33b0fc5039e00b824881971f84319863101ee0164073865501950926003883105864f9c1248dfb0bea4d441d942498d4e20c203fc49f21a1010638f807f0081091e93e876f24fd05d63be877f02e908c60eb87d48453001c0f8805505921e320b4cdfb02d1088e11487e514b1085600283dc83f3006437e41df872a0b9c05740cb819609c20dcc681081904460dc85210a5a) (ReplayFast.packedGroup 6 0x284264411d8c4e18ac00540df8fd6091a051c5f3276101a634d805e809b011c001c0690006013405194dd0bea04949f394028147000c034804d0c224aac8fa407d813a4d0403e406980d2001c8c440698006013404e85f506624d04107404d8d4e489434f8003013a017c1298fa08007013400192250d4e1a7c02f825304a208647d0823b2311000e00b804d0f62001c082861f244e013400b8e6b231201a403281f10b724c2487a80a30a32051c91480e3088221cc43b88f7011609140058149026e1c34172800305362d5a051d189009a01a40f890f5048a041491094e5113a1552034c1710bea018c0268105001a4dc475a82e3088a069c1d9404d800e53c4902811d1f42013405190051f42037c9999189049e0a4c070806910022a74965811f2276378c913411d823a00e405194f1002e038454e821d023e046c0db411f81c21be4144826104be1d7c8e682c10ff504768c48245078243d2051d189002e0384145803f0146047412892250bea046a08ec21d02361a9c34f805e8237046c0f181db03a5046e15186a51d7606f2051c017007a4624070828f239a0a2c1eb8fa1049e1ce4051821d28161e34352805f0f4e1ebc3ab869f037e27c43fd41138d06066a084c01502cd03f6151802081e3005c28e40c3aa7e1a9a01bc037002e37bc0618285022a03841d78021168614fa061cdef006e01bc02a8017022a1b8437386e30c7a02ec12b9596814b04540e98285031101e655b80c3245213ac8434041802e5834101848e802b0054020405d95a60adc51f404583ca04ac0c44041828e1cb42f8830707650026022954f01ce3dec07082750be201747928009131a3e040c98097101a23747c2869d0b7a1d84020872d1a26082a020cf7b00ba03c402280e1001211b47c2869d131a09d4792954f01ce3e040c98097100a222c01d859f0836129c7bb84730c225014393966b008206e454f405da7f601167bd80451ee90056a3c820b002a0482022c427082600ec0228f768013011c4c68f7b00121a747c24009814a3c94002800900f23e12004c0fd0012018c07081c3036607cc0d481a105220a7402e40fd9eea109c209803b1eee016c328801c80f33dd40cf8f5f01ce02947c384f300f23dcc07dc28901c102967ba80fb014a142c309806281f7109c01d40c583de05ac08680c481df0e7c01540e389fa038200ec01d000a2a745f840db800a3372061c0c3156d033e0f181d70212044c05740a9a7624dc43f08049088a13da049c04b0a39021e09782012736056a02fc08715b2096c054837701262e9c0438ad9040e2ea45cc801714b61d1c2ef805f001502a65cc808715b2081c5d48093174e157c00b8a5b03fa080409780a9170a033c5d8874700be002c71d852906f2177c36988bf16ea435447993ed169a06bc07c8b6e80bf021c56c805f16ea024c5d3801714b6081c5d481fd040204bc5cc80fd191e1c545d040cf810e0992054c08729fe2b62049c08715b205f4049857f0375024e0438ad9075a0382043cb99002e296c4be897b031607d407d8ba1010e002c28f80cf16ea02a45d4856d1c763aac45e8ba71036024c5d88def000e1d4411981ab01c200841d7857d08b25264008821b090102a60678b7501f62e84043800b0de22e6428f818b002e296c106871d170a56cc08f83310356036c5d393130ace0b1c08d8bb1169a4b341d7863d0152011c2d540db82ca021c38e800b170a1f440c580cf2b662dd407d8ba1002e296c0fa8b990a7203bc5d885710596048c163891b1212222415d8d4d01c6036c3b2811d171d03be077830d052d0596043800b17321b4c5d886cb0e3a2e1400b8a5b058e2d341d78238823f021c005871d170a1f440c580cf2b662dd407d8ba10de22e6428f801714b607d41e988ed1bce21745d886cb10ae03bc1088ba681df08141d780e0819f03ec5d0808700161bc45cc801714b607d40778bb1019e2ea44a18dcf174e0cc413640cf81de2ec407d8ba1010e002c3788b990a3e083438e8b8511da0e2419881ab0ace04f428780cf174e1eb430d818705ed03be0708def002e072a043c0fb17422e64afc8ba90ada146c043811f044e2e145b793d9117e22840778267174d021e5ba816f173203ec5d095f91752146c2b6818b002e296c4be897b026a2ec43718def170a56cc3eb80050496021c5a680e302360ebc0238918826b07d44939327012503ee07d95f901f61c74298820d027e002c09a833103561bdc1268ebb0e12156496f81dd02621c940b24135802e296c0fa80fb0e3a2e1409a8bb1173215c43698389080a1e5c2958de6826b07ac07dc13517622ea45cc80fb0a52002c1a5821681f704d45d88def17322ea42b68017031600145a68007042e03ec0d581cb046503ee09a8bb1000e2ea46f78b85173215b49ec88bd103622ec441884f000a2d340c5801714b6079c9758b752b660b5c46282bb01f60d6498b802101b6038c3cc82550eca502423f8b8e8397072c0104135975209ac49388c710be04d4198834722de2e1209acba9002e296c135897b03ea25f449388bd1036024c5ba8b99290a2dbc13784a90f66002c9878135035509be49388bb114e567c5d3826d826a099e00b800504ce2d32135cba90a4e2e620d6c39504be06b2133c729004109960798ad884b703cc5d841079f8e037c0834259955a)))) (q (q (ReplayFast.packedGroup 6 0x1bc14281d300a20034048802f0056158c148964b0f3e1d4c2a981870b120312006c01701761cfc0358967012a1fec0058367026e065c0c380dd0da644d42c4802f0041000602080550002001c7b985f500ae0dd408287450019015e02f8125120901567c7869d1f31000617d80411f1e011c7c48055008e3e242d2805701023e6c279805908c6011c7c485a51f3602042798f991f1e4b8c02c844310d6203402b855d1a3a3c9c26080050d3a2c6404b8dd900ea01cc0c7864500b6075445788b9000200d47c8405b9f323e6c0408f8f008e3e24971886511ae015c2d284f310c60164002869d0b7a1d9c6ec86450c863c9c2608b1900ea110c447855d1a3a00d47c884b7063a13e42a188a902e501667cc8f8f1f120f847c6405780ae011c7c440579f323e3c7ca80810b4a13bc471886511ae085417e8f9a80ab0054481405381c2011c031861300a617d41be40538dce1b8c00a93b1013d013619e813d006655f2024c27d018101060238027118100d637d846a806703841e083ad013604540978201010e069410e80330f0e00d405b802a8067080404d83ad010e04bc0d28033005e05dc29b40338a66055c9c3809b0082005435f888701e600ca020c213022a00e4176831b00a601ba019c3ad03b2145c18d8032806b00543cf82ed042500ce1d6821d1a2602ba017c0c30fce026c1428163005e01e42ff402fabf21f9c75a85f5005d00b604d85b90006049c3a5802d0fc20d04077802b045a4bd436d8f130c6218cc05b828f06fa1b543e58033066600d41c483cd15fe2bbc57e82ef160100d61478035048a439a01ac28f082609148744033819a118c2c482f9036a22aa016c6a7013616e400181270e9618fc19c964b0f3e01c404d8285016a3c4c08a802d02ae0394669891f271e0a92016cf13005a17d4162402d813604fc08a828529ca145c01680af09fa0a3c0a0402dab060574016846708e206042a88198805b028437d8051073a11aa013c09d036d000e04d80e10d4e02a402683f3004e00b40018041006a0e8c06f85f505163ad4082813b023602bc0f88bc7022a022c31d802f2c961e7c30687e705da504cac98589061d003e309960a800700b40138003009a0fcc03680a90d4e038404d800f0bea0a2c01f800701be3ad409d8ce5015e018c3098033047a012407c80ed08c6479c052885302fd00ce34181170f1a10e402c81e303d20462016c6a700b6038404d86a7000e005405e81f109fa3ad41888231039e0414984889d009a0fcc05486b700fa009c04580570d45009e07080b70081000e00186a727f6003a001c00301be01b405486a701c209d401391eb24fa42cc007828b000e00b4019808f0276453c67291ab266e032c942813907960fd405b846317122b4c43192690ed607d4a2586c2804f009c016c6a7000e005406f80e1013602a435b80bd046202b405b807d05161a8c75a837309fa1fea013c00301be02a435380e104ea026c34880cb017204243b780b3004e00c4019802d00aa17d414580071e8604ec67280e702360f2c0bf410981521a9c07082750d220204007828b006610fc89840b98d4e038413a86910172003c1458033087e4542065c00301be02a435380e11232003c145800719ca1c641e5813b029a02dc00587fb076a1fb43698b8880db0104036800327f61a9a036c0df019615740548109014a1e2c0368b9c821302a407080cb0082157435380151d6a597c39580b702d9037e020809b0079032e02086a701364cbc01e85f5007e001c0658109049e091406f81131e86046c0f841138152038413a8691006613bc21f80b30ee644c2084c0e104ea1a440739127006613bc21f40df8aba02a407082750d2240d43bd803309de02ca065c0e1008202dc0038ce5007e1a9c2fa809b007a4cbc05491eb216646ac1e58195049e01747de811b15e502a635380e1051e003a052c0df019501e601a960904910106353800f8bea003c0208007008e018c75a80a88083003c2fa93e7000e011c1d9400f8072044c0f88dfb000e339404e8039008e02b404d8eb5020a11ac5e38041014a0bd41488329001e01440f080788083055c4a3868100810296023846b08e237ec04d800719ca00e405680af04260e54084815d03a615340524109815a026c03cc079048502b600a80071d6a02f40708311061a0a4402382fd08d608c41b88de080b7001c188810880ab005c02a804d07e6508c35f81b680ab001c05683c100aa408c05685f51e56051c80c804d01c21064807821b26824ac4096811708210156056805b009a005480d812302d2184c2fa83df288601540de824108f208a2056cff10bea3f840569023048a056c795830d05fa24847fc8feb275a0f2c18b8b6682b7013400a842f203502b60268ff100b63f547f0935d1fd6001417a8ff902b6171c7fc804d20421dbc056415b809a13cc810876f1bea09a20a3c05b1faa01342f781a30e16059202dc04d07e6059c795814720360054811805b009a051c80d8015204617bc0b38f2b02d6219c46f8419201e196c385815a82d7059c02681472036005481185ef03da3caa0a3c167028e3caa0add54102b5059e026809d02ae403c20a901a82cb196c0e2405b89da072480e805b0389056e17d8fea828f10bc0264123885e3caa090c749038d047e337883c80e301c429b803a8143) (ReplayFast.packedGroup 6 0x947c38f25007a007c6fe803510ce3da446f804d8442000618580008087097401e401f807a097400f4025862200f200fc01f07e611aa00fc3f3003e023401e8f7b0086009401b810d0f921dc2012c043003e0024328810d011a0092024c3111f0d0096012897501a22092004c009009900f61f9803d003e012407d8000807b0fcc01e404981ce3dd479280491bfa21ac40682811ef500f60738f75007a3e1c27992e310ce219446f88d700f6000414780e0809b018c7c180bb00d101267ba84f30091007e00f80499f0e00f60048364803f3d7c00f803d01cd007e7928f5f00ee192413f8f7509e64b8c2888b1910c64b2c00f403d85f60c2c7b48049000100de7928f75006200140268037007a10fc7af404d8d221a6c0928f82807b00147928f75006e37f400e886511ae00f47c38af9000226341448078807b002435340379eea3df432884dd039900ce0bc965f0c7a4a3a00cc38302410026003800880230064008402f80b203da014c0590169008e009812f03ca022408581850306062200bc02303fe00dc061400f8006016431e829f036d002e02c863c8007001c001800b056e0afc02f86a700b2003a005c0590016003e00680470105002e0058017001e54bc03e400f802e54bc353802880170f2435381328007016400780510006005c070800b000e1adc0358339006620ec036802f0082144c1c4806e8067016400780510006005c00580070d6e01ac19c80e300da00bc01993410c26028c0e0941b0e0900ce02886b700d60ce4071806d06ea00be017803300b62254037400f800e003400783750015003e001806700060b340708017001601349b88adf03e2003c02980b9000200f457981f91f0a00243b78f86807b005c02681f10002000c16680e100164dc456f800f00a602e401e83831822521433580af1836250c10f400f801e0136353800a807b000c1668017007a4d2c045800a807b002c2dc80c0801702fc099400381c22a740018b5d011e12840388acd009e00f40998b57011e000c5ae81fd00b2002c0268b5305ca4c3c10f4071809e00f45ab809700062d744b18961011e0164005801701b603645aa833105ca143c16f94850f5a0dc40748678809f04cc00b819c8007023c00b934b000604ca00bc0e1002e013c04783a1026601c45ae80038fce02940014071802e038402783a1075e00f404b896312c2023c040807100b20254005404f81c20e840388081010e013c15d80e1075e02e2040c01701c20e841d6808080e303841d0801701c20e540384087802e013c15f805f0576016400585b912da25ac04380950181021e00b804f057e017c2dc82bb065602f4001404f802e03841d683a1010201f40fb805900161f441d7803d072a01c41bb804f10b2240464a81210189013e02c800b109e027471386eb0de60b5cab88086802f03841d0805901c200a404b83ad072a0ebc00b804f059a08bc57980b91822026c060808b8656022c60a409b935a26ac04ac52d0269013e00b80e1075e0e541d6837700b201bc035806d012a014419c916f10b623a4090821e802f03841d78395075a0ddc02c82b5056e02e400b8073004e1f14027809f0de2026a027c2b500b20adc01380e1075e02e43e2839500e60eb400b8377009e048448489011186027435086f3018244dc01d409b813a2404090809a813b1d241df884f02520a64a3d4081959a2b4c15d80808117125c001403d97122d8c15d803c80e32dcc5aa82bb00e101660708059011633a4099408b8696022a04cc0a100bd022e070808b28125374065895b04c608d433d408581e2026402f808502da590c050408b811602cc3a080cd013a264430e82a8819b022c02381b68167022c05940cb81161cfc059c533008e102c0db408b80b2049404540a181020b4c56940598fc2000c97a92db014234540a682b5059a016424995f900b5028600187e125b657e405040a5892e4bd496d8b58806f07ec01b405d816602946234017802e0172049c0170125031600b8258810b005c04240c3802e0822060c017044502f600b81428173005c0bf40b5802e0da204cc017013102ce00b8152815f005c06940ad802e0522055c0170c2902a600b84e4814b005c49f40a1802e1d2a04fc01701fd008e00b80228137005c5534097802e0ef204ac01714e5024600b892e811f005c5254087802e2932040c017146d01f600b8a5080f3005c5344075802e299a039c017151101c600b8a4e80df005c51d406d802e2a0a035c01714e9016e00b8a7c80b3005c53b4057802e2a3a02ac017152d014600b8a80807b005c52f403b802e2a1201cc017147d00de00b8a42805b005c548402b802e2a52013c0171531008600b8a9a802b005c549400d801a011c013400d801a057c01c85f52a7e37ec01b80150c7a18ec33f802f002e5834016400d801a00e41e080170042001c11883df2a5e00ac04e85f50f0e0a140e9820d006e18f4b2592d90aa6088c088803b0292128400140378782022a015c04701a9008601083c106960c34045873e8043001c023800d07be0f0400b802101c22a7414480fc804300341ef86a7061a00e41e08017013a17d431e964b0f3e0a1408a892125b2154c055400d86160c44006813b006d0036070831102ae0554a978151025e005c01e814b00720f0402382fb064e04ac10e86bf0202)) (q (ReplayFast.packedGroup 5 0x741fd857124b654347e24033809e00f42bc817900a200fc1038043287a00d400e85710a5600ca027c01d00b250f401a85650a72012402a8067007e01443e286d30a5601b401b804f2a661bc40e8406d806214c47e19293072e2fa411f935e80ab01545c480f3005e1c2c028807d00b6128c0188055171250f45c18ad3057e2d5c0028b41075e2df403686cb168601c4a6c8331001a0584251810705161e32038c07d00b6128c017870b00a200c4379870d16ce0cf48d4406d8ada49ec98092830dd6155c0ba4055805e328c02a807116fe016c036865f168200bc38580510f9a01f41038ad316fa1b4c2b8953311f223c4452885711d2021400c82bf17022dcc5ab8579010501c602d805500fa128c017870b00a200c4298927680db01f402d84a3005e1c2c02880312501015602d802f0e16014403e84a300624a045c1805b005e1c2c296807d057e2d5c0028b4103fa1d84251805511761f3434a807915a601c45b9822b0de21bcc5bf8b67075a01b4096963480f32e0c02d802f0e1614b403e82bf16ae00145a081fd0ec2128c02a88bd11d2206c45d896d00f22dcc12f839500d901e62b7865d00f20dac03d8102803f1c2c00f40858de2147c112408384be103a040c74900f206c465a8b39263601ee37786ed107901e642787d303621d247138cb504560e0c59c87010f8e1acc08f4071873601c203bc25500d901c612f806c80df1bcc19b862905d501160b0804480db006c148401f8c5a007a034c059269e000a031c01b0c0d017e1008158803f047402d400f803e003a02ec01f0109007600f801c80b7007c02f4055803e053a014c01f0051014e00f805c80a3007c49a402f803e00ba027c01f2741013600f8c788093007c02a4043803e2c5201fc01f192d00f600f8c8c806f007c6434035803e3262018c01f0c790026004810e803702dc00f801b006217e4145828f0006016421e8040803700c4145828f00360bf400f8003060e0f5c049401b814e00c4145803f00060c1c2ab84390f1a006c0ed800d09e900c600f80b7051600fc147825d00b2000c10e8007153a10f4018958508f2077c0788040806310e43c680cf02c2031c35c4025804a007c0188b15059a03d2018c2d1059e00e2012c01f0131002e005801f808e0034003805900c6500435340098816000a000c001008e3dd2000cf85007a012400280011f0213b40218f25006200047c088e310ca235c0c68914800300f412e80351ef2191c00f8025007a0fcc79280091bfa3e1c43288d7000100d61f9803d004a007c23180091f0e3c946fe886711be0bec0268f68801300dc004400181620002012c3f30086) (q (ReplayFast.packedGroup 4 0xa7c001401184c2000a005c01f005d0006009800d0622001c18580e12a5e08740018001287a381c95d80290016102c0644001800e0034070800302c2079418582fb009654bc002801700b20874097831100c60954011826104c6004402280ad000200649d88061046e00541f680290f160ffc2a480d68033000c0b0952f005e00143e8890700d22d0c05d802900b9005e16682d300b500568d084252389001602c802f00320154029800500aa019c018872f094214b41fc8763117e21d4a1d83f3036d0016028803100aa001403a8027002a001c28983c10175005602480190056127c296800500ea015400b803900fe22fc45d88bd11e6229c40d88e900de0ae401d806b035a01cc0b78021075e00b430486cb2bfe15f42ae801d002900b6296807f1176213c37587972ae20b5c03b8360804301cc01c80490fa6024401080ab0152020200ecebb000a01d41d781e700e62a8c221817b028a2f1c11a821d07d9006602a8005287a00740198065040e083431580670042015c01c80750ae257e401880270a561b4c01a802d07d623e447888a510ae23a40428019002a01cc0c387290cd603aa01ac6d3041a14c409f8309252500ce02c8031001a3f1c00ec04f007a3534026857900920154033943d006a081c0bc8043006201440198531006e) (ReplayFast.packedGroup 2 0x1c20004006801b0622001c18680048003001c023800b0616003402c803100020bec001821d02621174004801325d6095400892b107de017c70380188017011c00d800d001e001654e80590062001400580410796039c7f981910a260092007c289001d000e02580028027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33768 : (runProg 6 (evenMask 217) (s33768,get4 s33768 0) p33768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h84 h88 h90 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z6992,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4644,(R Z7732 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1783,Z5412,Z1783,Z1783⟩,⟨(R u49 Z2596 49),Z6340,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z7127,(R u65 Z226 65)⟩,⟨(R u24 Z1090 24),Z4811,(R (R Z7830 u104 104) u118 118),(R u24 Z1090 24)⟩,⟨Z2002,(R Z5737 u106 106),Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6558,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,Z7367,(R u1 Z420 1)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5123,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2214,Z5903,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6679,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4245 u84 84),Z7640,(R u79 Z657 79)⟩,⟨Z1509,(R Z5263 u84 84),Z1509,Z1509⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨Z3222,Z6825,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R (R Z7020 u104 104) u118 118),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4696,(R Z7749 u104 104),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u36 Z1826 36),Z5462,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2652,Z6454,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z277 102),Z3719,Z7146,(R u102 Z277 102)⟩,⟨Z1174,Z4880,Z1174,Z1174⟩,⟨(R u36 Z2048 36),(R Z5819 u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,Z6584,Z2880,Z2880⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3980,Z7422,(R (R Z480 u12 12) u26 26)⟩,⟨Z1369,(R Z5173 u106 106),Z1369,Z1369⟩,⟨(R u36 Z2247 36),Z5990,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3100,(R Z6712 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z704,Z4309,Z7659,Z704⟩,⟨(R u90 Z1537 90),(R Z5300 u84 84),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2475,Z6147,Z2475,Z2475⟩,⟨(R u63 Z3247 63),(R Z6841 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,Z7069,(R u65 Z68 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4761 u106 106),Z7767,(R (R Z967 u81 81) u84 84)⟩,⟨(R u36 Z1844 36),Z5605,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7164,(R u15 Z320 15)⟩,⟨(R u24 Z1193 24),Z4899,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2125,Z5837,Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6628,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4048,(R Z7451 u118 118),(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),(R Z5197 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,Z6015,Z2318,Z2318⟩,⟨Z3122,Z6740,Z3122,Z3122⟩⟩,⟨⟨Z723,Z4424,Z7684,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5324,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2512 49),Z6248,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3263 127),Z6873,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7104,(R u65 Z130 65)⟩,⟨Z1052,Z4784,Z7795,Z1052⟩,⟨(R u102 Z1957 102),Z5683,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6535,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z366,Z3829,Z7340,Z366⟩,⟨(R u90 Z1264 90),Z5075,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2147,Z5855,Z2147,Z2147⟩,⟨(R u90 Z2998 90),(R Z6652 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4193 u84 84),Z7585,(R u76 Z612 76)⟩,⟨Z1473,(R Z5220 u84 84),Z1473,Z1473⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨Z3177,Z6783,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4504,Z7704,(R u79 Z747 79)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6290,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3295 127),(R Z6925 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z6998,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4660 u106 106),Z7736,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1812 u100 100),Z5416,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2609 49),Z6404,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,Z7131,(R u65 Z237 65)⟩,⟨(R u82 Z1107 82),Z4838,Z7836,(R u82 Z1107 82)⟩,⟨(R Z2024 u104 104),Z5741,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6563 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7381 u104 104) u118 118),(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),Z5134,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2224,Z5934,Z2224,Z2224⟩,⟨(R u127 Z3063 127),Z6686,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4256,(R Z7645 u104 104),Z669⟩,⟨Z1516,(R Z5267 u84 84),Z1516,Z1516⟩,⟨(R Z2397 u106 106),Z6125,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3227 u118 118),Z6829,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7034 u118 118),(R u1 Z36 1)⟩,⟨Z935,Z4708,(R Z7753 u104 104),Z935⟩,⟨(R u36 Z1830 36),Z5495,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2665,(R Z6468 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z284,Z3735,Z7151,Z284⟩,⟨(R Z1180 u88 88),(R Z4885 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6592,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z486 76),Z3992,Z7429,(R u76 Z486 76)⟩,⟨Z1389,Z5178,Z1389,Z1389⟩,⟨Z2254,Z5995,Z2254,Z2254⟩,⟨Z3109,Z6721,Z3109,Z3109⟩⟩,⟨⟨Z710,Z4324,(R Z7670 u104 104),Z710⟩,⟨Z1541,(R Z5307 u84 84),Z1541,Z1541⟩,⟨Z2479,Z6152,Z2479,Z2479⟩,⟨(R u127 Z3251 127),(R Z6846 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3561,(R Z7075 u104 104),Z88⟩,⟨(R u24 Z977 24),(R Z4768 u84 84),(R Z7776 u104 104),(R u24 Z977 24)⟩,⟨(R Z1892 u38 38),Z5628,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6507 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,Z7169,(R u79 Z335 79)⟩,⟨(R u24 Z1197 24),Z4903,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2134 u106 106),(R Z5841 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,(R Z6636 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z4140,Z7460,(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),(R Z5203 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2328,Z6020,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6746 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4448,Z7688,(R u15 Z730 15)⟩,⟨Z1606,(R Z5345 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2519 49),Z6260,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3267 63),Z6882,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3639,(R Z7111 u104 104),(R Z162 u12 12)⟩,⟨Z1063,(R Z4792 u106 106),(R (R Z7801 u104 104) u118 118),Z1063⟩,⟨(R (R u102 Z1972 102) u104 104),Z5698,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2778 u38 38),Z6540,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z380,Z3847,Z7344,Z380⟩,⟨Z1274,Z5085,Z1274,Z1274⟩,⟨Z2151,Z5859,Z2151,Z2151⟩,⟨(R Z3012 u106 106),Z6659,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4208 u84 84),(R Z7612 u104 104),(R u76 Z616 76)⟩,⟨Z1490,(R (R Z5240 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2358,Z6078,Z2358,Z2358⟩,⟨Z3189,Z6806,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z751 79),(R Z4528 u106 106),(R Z7715 u104 104),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5394,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6308,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),Z6961,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z7004,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4668 u106 106),Z7740,(R u79 Z793 79)⟩,⟨Z1817,Z5443,Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6422 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z249,Z3699,(R Z7135 u118 118),Z249⟩,⟨(R (R Z1126 u88 88) u118 118),Z4853,Z7845,(R (R Z1126 u88 88) u118 118)⟩,⟨Z2029,Z5747,Z2029,Z2029⟩,⟨Z2859,Z6568,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7391,(R u65 Z447 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5141 u106 106),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨Z3086,Z6692,Z3086,Z3086⟩⟩,⟨⟨Z688,(R Z4288 u106 106),Z7649,Z688⟩,⟨Z1529,(R Z5290 u84 84),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6130,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z6833,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7057,(R u1 Z42 1)⟩,⟨Z941,Z4724,Z7758,Z941⟩,⟨(R u36 Z1834 36),Z5503,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2678,Z6476,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z289 102),Z3742,(R Z7155 u104 104),(R u102 Z289 102)⟩,⟨(R u24 Z1185 24),Z4890,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2096,Z5828,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6603 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4008,(R Z7437 u104 104),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R Z6002 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3114,Z6730,Z3114,Z3114⟩⟩,⟨⟨Z715,Z4340,Z7674,Z715⟩,⟨(R u90 Z1545 90),(R Z5311 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2501 u104 104),Z6160,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3255 127),Z6851,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7096,(R u65 Z115 65)⟩,⟨(R u24 Z988 24),(R Z4773 u84 84),(R Z7781 u104 104),(R u24 Z988 24)⟩,⟨(R u102 Z1899 102),Z5643,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z6519,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7296,(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R Z5061 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2139,(R Z5846 u106 106),Z2139,Z2139⟩,⟨Z2976,(R Z6642 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z602 76),(R Z4164 u106 106),(R Z7473 u104 104),(R u76 Z602 76)⟩,⟨Z1452,(R Z5207 u84 84),Z1452,Z1452⟩,⟨Z2339,Z6030,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6768,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4464,Z7693,(R u15 Z735 15)⟩,⟨(R u24 Z1624 24),Z5360,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2527 113),Z6275,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6891,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z194,Z3645,Z7117,Z194⟩,⟨(R Z1074 u81 81),Z4798,(R Z7818 u104 104),(R Z1074 u81 81)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5706,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z6546,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3859,Z7352,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5090,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2155,Z5866,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z6667 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4224 u84 84),(R Z7617 u104 104),(R u15 Z622 15)⟩,⟨Z1496,(R Z5246 u84 84),Z1496,Z1496⟩,⟨Z2367,Z6092,Z2367,Z2367⟩,⟨Z3196,(R Z6816 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),Z4544,Z7722,(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5400 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6322 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6975 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7016 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4681,Z7745,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),Z5458,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2634 113),Z6430,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3706,Z7139,(R Z272 u38 38)⟩,⟨(R u24 Z1133 24),Z4857,(R Z7852 u118 118),(R u24 Z1133 24)⟩,⟨Z2038,Z5751,Z2038,Z2038⟩,⟨Z2871,Z6579,Z2871,Z2871⟩⟩,⟨⟨Z455,Z3930,Z7413,Z455⟩,⟨Z1344,Z5147,Z1344,Z1344⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨Z3095,(R Z6704 u118 118),Z3095,Z3095⟩⟩,⟨⟨Z693,Z4301,Z7654,Z693⟩,⟨(R u90 Z1533 90),(R (R Z5295 u84 84) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6837 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3522,Z7063,(R u82 (R u65 Z64 65) 82)⟩,⟨Z963,Z4752,Z7763,Z963⟩,⟨(R u36 Z1838 36),Z5587,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6486 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z294,Z3756,Z7159,Z294⟩,⟨(R u24 Z1189 24),Z4895,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2108,Z5833,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6612,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,Z7444,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5192,Z1412,Z1412⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3118,Z6736,Z3118,Z3118⟩⟩,⟨⟨Z719,Z4356,Z7679,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5319,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),Z6234,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6864 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7100 u104 104),(R u65 Z126 65)⟩,⟨Z1045,(R Z4780 u84 84),Z7790,Z1045⟩,⟨(R u102 Z1906 102),Z5659,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2750 u118 118),(R Z6528 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z354,Z3814,Z7333,Z354⟩,⟨(R Z1256 u26 26),(R Z5070 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2143,(R Z5850 u106 106),Z2143,Z2143⟩,⟨(R Z2987 u26 26),(R (R Z6647 u104 104) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z607 76),Z4180,(R Z7488 u118 118),(R u76 Z607 76)⟩,⟨Z1468,(R Z5214 u84 84),Z1468,Z1468⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6774,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4488 u106 106),(R Z7698 u104 104),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R Z5366 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),Z6282,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6898,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3661,(R Z7121 u104 104),(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R Z4806 u106 106),(R Z7826 u104 104),(R u24 Z1079 24)⟩,⟨Z1989,Z5729,Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6552,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z406,Z3863,Z7357,Z406⟩,⟨(R u90 Z1321 90),Z5115,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2205,Z5872,Z2205,Z2205⟩,⟨(R u127 Z3045 127),Z6674,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4240 u84 84),Z7634,(R u79 Z646 79)⟩,⟨Z1502,(R Z5257 u84 84),Z1502,Z1502⟩,⟨(R u102 Z2376 102),Z6100,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3200,Z6821,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),Z4628,Z7727,(R u15 Z762 15)⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6330,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3325,(R Z6985 u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6993,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4648,Z7733,(R u79 Z786 79)⟩,⟨Z1791,Z5413,Z1791,Z1791⟩,⟨(R u49 Z2597 49),(R Z6342 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7128,(R u65 Z227 65)⟩,⟨(R u24 Z1091 24),Z4812,(R Z7831 u104 104),(R u24 Z1091 24)⟩,⟨Z2015,Z5738,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6559,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3874,(R Z7368 u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1327 90),Z5125,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2217,Z5907,Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6680,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4247 u84 84),(R Z7641 u118 118),(R u79 Z658 79)⟩,⟨Z1510,(R Z5264 u84 84),Z1510,Z1510⟩,⟨(R u102 Z2388 102),Z6112,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3224 u118 118),Z6826,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7021 u104 104),(R u65 Z32 65)⟩,⟨Z917,Z4700,(R Z7750 u104 104),Z917⟩,⟨(R u36 Z1827 36),Z5463,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2655 36),Z6455,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z281,Z3721,Z7147,Z281⟩,⟨(R Z1176 u88 88),Z4881,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2049 36),(R Z5820 u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6588,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),(R Z3984 u84 84),Z7424,(R Z481 u12 12)⟩,⟨Z1375,(R Z5174 u106 106),Z1375,Z1375⟩,⟨Z2248,Z5991,Z2248,Z2248⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4311,Z7662,Z705⟩,⟨(R u90 Z1538 90),(R Z5302 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2476,Z6148,Z2476,Z2476⟩,⟨(R u127 Z3248 127),Z6843,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3557,Z7071,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),Z4764,(R Z7768 u118 118),(R Z969 u81 81)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u49 Z2701 49),Z6496,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7165 u118 118),(R u79 Z328 79)⟩,⟨(R u24 Z1194 24),Z4900,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2130 u106 106),(R Z5838 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6631 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4124 u84 84),Z7452,(R u79 Z551 79)⟩,⟨Z1427,(R Z5200 u84 84),Z1427,Z1427⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨Z3123,(R Z6741 u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z726 15),Z4428,(R Z7685 u118 118),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5325,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6250,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6875,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7107,Z139⟩,⟨Z1053,Z4786,(R Z7796 u118 118),Z1053⟩,⟨(R u102 Z1959 102),(R Z5692 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2775,Z6536,Z2775,Z2775⟩⟩,⟨⟨(R u24 Z369 24),Z3830,(R Z7341 u118 118),(R u24 Z369 24)⟩,⟨(R u90 Z1265 90),Z5076,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2148,Z5856,Z2148,Z2148⟩,⟨(R u90 Z3004 90),Z6654,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4195 u84 84),(R Z7590 u104 104),(R u76 Z613 76)⟩,⟨Z1478,(R Z5221 u84 84),Z1478,Z1478⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨Z3182,Z6784,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),Z4508,Z7709,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5371,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨(R u127 Z3296 127),Z6935,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z6999 u118 118),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4661 u106 106),Z7737,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1813 u100 100),Z5417,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2610 49),Z6410,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3690,Z7132,(R u65 Z238 65)⟩,⟨(R u82 Z1108 82),Z4848,Z7839,(R u82 Z1108 82)⟩,⟨(R Z2025 u104 104),Z5743,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6564 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7382 u104 104),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5135,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2229,Z5935,Z2229,Z2229⟩,⟨Z3071,Z6687,Z3071,Z3071⟩⟩,⟨⟨Z671,Z4264,Z7646,Z671⟩,⟨Z1520,(R (R Z5285 u84 84) u106 106),Z1520,Z1520⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨(R Z3228 u118 118),Z6830,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7035,(R u1 Z37 1)⟩,⟨Z936,Z4712,Z7754,Z936⟩,⟨(R u36 Z1831 36),Z5497,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2666 36),Z6470,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z285,Z3737,(R Z7152 u104 104),Z285⟩,⟨Z1181,(R Z4886 u106 106),Z1181,Z1181⟩,⟨Z2084,Z5825,Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6596 u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4000,Z7431,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1390,Z5179,Z1390,Z1390⟩,⟨(R u36 Z2256 36),Z5996,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3110,(R Z6724 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z711,Z4325,(R (R Z7671 u104 104) u118 118),Z711⟩,⟨Z1542,(R Z5308 u84 84),Z1542,Z1542⟩,⟨Z2492,Z6155,Z2492,Z2492⟩,⟨(R u127 Z3252 127),Z6847,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7078,(R u1 Z91 1)⟩,⟨Z979,(R Z4769 u84 84),(R Z7777 u104 104),Z979⟩,⟨(R Z1893 u38 38),(R Z5636 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),Z6510,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R Z7170 u118 118),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R Z5057 u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2135,(R Z5843 u106 106),Z2135,Z2135⟩,⟨Z2965,(R Z6638 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z4144,(R Z7469 u104 104),(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5204 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2329,(R Z6023 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,Z7689,(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),Z5349,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2524 49),(R Z6267 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z6883 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3641,Z7112,(R u76 Z172 76)⟩,⟨(R Z1070 u81 81),Z4795,(R Z7802 u104 104),(R Z1070 u81 81)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5701,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2779 u38 38),(R Z6541 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z390,Z3848,Z7345,Z390⟩,⟨Z1277,Z5086,Z1277,Z1277⟩,⟨Z2152,Z5863,Z2152,Z2152⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z617 76),(R Z4209 u84 84),(R Z7613 u104 104),(R u76 Z617 76)⟩,⟨Z1493,(R Z5241 u84 84),Z1493,Z1493⟩,⟨Z2360,Z6079,Z2360,Z2360⟩,⟨Z3190,Z6808,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z752 79),Z4532,(R (R Z7716 u104 104) u118 118),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6310,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R Z6964 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7006,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R Z4672 u106 106),(R Z7741 u104 104),(R u79 Z794 79)⟩,⟨(R u36 Z1819 36),Z5453,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2624 113),(R Z6423 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z261,Z3701,Z7136,Z261⟩,⟨Z1129,Z4854,Z7847,Z1129⟩,⟨(R u36 Z2035 36),Z5748,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2860,Z6572,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R Z7395 u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),Z5144,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨Z3092,(R Z6696 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z689,Z4292,(R Z7650 u118 118),Z689⟩,⟨Z1530,(R Z5291 u84 84),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6834,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7058,(R u1 Z44 1)⟩,⟨Z960,Z4728,Z7759,Z960⟩,⟨(R u36 Z1835 36),Z5504,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2684,Z6479,Z2684,Z2684⟩⟩,⟨⟨Z290,Z3745,(R (R Z7156 u104 104) u118 118),Z290⟩,⟨(R u24 Z1186 24),Z4891,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2104,Z5830,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6604 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z4020,Z7441,Z512⟩,⟨Z1399,Z5189,Z1399,Z1399⟩,⟨(R u76 Z2278 76),(R Z6003 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3115,Z6732,Z3115,Z3115⟩⟩,⟨⟨Z716,(R Z4344 u106 106),Z7675,Z716⟩,⟨Z1546,(R Z5312 u84 84),Z1546,Z1546⟩,⟨(R Z2502 u104 104),(R Z6164 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3256 127),Z6853,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z7097,(R u65 Z116 65)⟩,⟨(R u24 Z989 24),(R Z4776 u84 84),Z7782,(R u24 Z989 24)⟩,⟨(R u102 Z1900 102),Z5648,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),Z6520,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7321,(R u79 Z346 79)⟩,⟨(R u24 Z1202 24),(R Z5062 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2140,(R Z5847 u106 106),Z2140,Z2140⟩,⟨Z2977,(R Z6643 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z604 76),Z4168,Z7485,(R u76 Z604 76)⟩,⟨Z1454,(R Z5209 u84 84),Z1454,Z1454⟩,⟨Z2342,Z6031,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6769,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4468,Z7694,(R u15 Z737 15)⟩,⟨Z1629,Z5361,Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6276,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6893,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3652,Z7118,(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),Z4801,(R Z7819 u104 104),(R Z1075 u81 81)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,Z7354,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),Z5091,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2156,Z5867,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6668 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4228 u84 84) u106 106),Z7629,(R u15 Z631 15)⟩,⟨Z1497,(R Z5247 u84 84),Z1497,Z1497⟩,⟨(R Z2369 u38 38),(R Z6094 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3197,Z6818,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z757 79),Z4548,Z7723,(R u79 Z757 79)⟩,⟨Z1712,(R Z5401 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6323 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6979,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7017 u104 104),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4684,(R Z7746 u118 118),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u36 Z1823 36),Z5459,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2635 113),Z6439,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3710,(R Z7143 u118 118),(R Z273 u38 38)⟩,⟨(R u24 Z1136 24),Z4858,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2039,Z5752,Z2039,Z2039⟩,⟨(R u24 Z2872 24),Z6580,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z459,(R Z3946 u106 106),(R Z7416 u104 104),Z459⟩,⟨Z1345,Z5166,Z1345,Z1345⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨Z3096,Z6707,Z3096,Z3096⟩⟩,⟨⟨Z694,Z4303,Z7655,Z694⟩,⟨Z1534,(R (R Z5296 u84 84) u106 106),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),Z6838,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7065,(R u65 Z65 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4753,(R Z7764 u118 118),(R (R Z964 u81 81) u84 84)⟩,⟨(R u36 Z1839 36),Z5597,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6488 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z300,Z3758,Z7160,Z300⟩,⟨(R u24 Z1190 24),Z4896,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2109,Z5834,Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4036,(R Z7446 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1421 90),(R Z5193 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2300,Z6010,Z2300,Z2300⟩,⟨Z3119,Z6737,Z3119,Z3119⟩⟩,⟨⟨Z720,Z4360,(R Z7680 u118 118),Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5320 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z6866 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7101,(R u65 Z127 65)⟩,⟨Z1046,(R Z4781 u84 84),Z7791,Z1046⟩,⟨Z1911,Z5660,Z1911,Z1911⟩,⟨Z2762,Z6530,Z2762,Z2762⟩⟩,⟨⟨(R u24 Z356 24),Z3816,Z7334,(R u24 Z356 24)⟩,⟨(R Z1259 u26 26),(R Z5071 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2144,(R Z5851 u106 106),Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R (R Z6648 u104 104) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z608 76),Z4184,Z7573,(R u76 Z608 76)⟩,⟨Z1469,(R (R Z5215 u84 84) u106 106),Z1469,Z1469⟩,⟨Z2347,Z6056,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6776,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,Z7700,(R u79 Z744 79)⟩,⟨Z1655,Z5367,Z1655,Z1655⟩,⟨(R u113 Z2534 113),Z6283,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6920,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3663,Z7123,(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),Z4807,(R Z7827 u104 104),(R u24 Z1080 24)⟩,⟨Z1993,Z5730,Z1993,Z1993⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3864,Z7359,(R u1 Z408 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5116,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2210,Z5883,Z2210,Z2210⟩,⟨(R u127 Z3049 127),Z6675,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4241 u84 84),(R Z7636 u104 104),(R u79 Z647 79)⟩,⟨Z1503,(R Z5260 u84 84),Z1503,Z1503⟩,⟨Z2377,Z6106,Z2377,Z2377⟩,⟨Z3201,(R Z6822 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z766 15),Z4632,Z7729,(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),Z5405,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6332,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3326,Z6987,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R Z6994 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4652 u106 106),(R Z7734 u104 104),(R u79 Z787 79)⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z6346,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,Z7129,(R u65 Z232 65)⟩,⟨(R u24 Z1092 24),Z4827,(R (R Z7832 u104 104) u118 118),(R u24 Z1092 24)⟩,⟨Z2016,Z5739,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6560,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R Z7379 u104 104),(R u1 Z424 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5126,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2219,Z5915,Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z6682 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4248 u84 84),Z7642,(R u79 Z659 79)⟩,⟨Z1514,(R Z5265 u84 84),Z1514,Z1514⟩,⟨(R u102 Z2389 102),Z6120,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3225 u118 118),(R Z6827 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3465,Z7027,(R (R u65 Z34 65) u81 81)⟩,⟨Z922,Z4701,(R Z7751 u104 104),Z922⟩,⟨(R u36 Z1828 36),Z5485,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2656,Z6456,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z282 102),Z3722,Z7148,(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),Z4882,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2050,(R Z5821 u106 106),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),Z6590,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3987,Z7425,(R (R Z483 u12 12) u26 26)⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨(R u36 Z2250 36),Z5992,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3106,Z6719,Z3106,Z3106⟩⟩,⟨⟨Z706,Z4312,(R Z7667 u104 104),Z706⟩,⟨(R u90 Z1539 90),(R Z5303 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2477,Z6150,Z2477,Z2477⟩,⟨(R u127 Z3249 127),Z6844,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7072,(R u65 Z70 65)⟩,⟨(R u24 Z975 24),Z4765,Z7770,(R u24 Z975 24)⟩,⟨Z1885,Z5607,Z1885,Z1885⟩,⟨(R u49 Z2705 49),Z6500,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7166,(R u79 Z331 79)⟩,⟨(R u24 Z1195 24),Z4901,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2131 u106 106),(R Z5839 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),(R Z6632 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4128,Z7458,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R (R Z5201 u84 84) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,Z6018,Z2326,Z2326⟩,⟨Z3124,Z6744,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4440,Z7686,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5326,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),Z6254,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),Z6878,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7108,Z141⟩,⟨Z1057,Z4787,(R Z7797 u104 104),Z1057⟩,⟨(R u102 Z1968 102),Z5693,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2776 u38 38),Z6538,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3842,Z7342,(R u24 Z372 24)⟩,⟨(R u90 Z1267 90),Z5077,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2149,Z5857,Z2149,Z2149⟩,⟨(R u90 Z3006 90),Z6655,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4196 u84 84),Z7593,(R u76 Z614 76)⟩,⟨Z1481,(R Z5235 u84 84),Z1481,Z1481⟩,⟨Z2354,Z6068,Z2354,Z2354⟩,⟨Z3183,(R Z6786 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z749 79),Z4512,(R Z7713 u104 104),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6304,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6943,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7000,(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4664 u106 106),Z7738,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1814 u100 100),Z5432,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2621 113),Z6412,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3694,Z7133,(R u65 Z239 65)⟩,⟨Z1110,Z4851,Z7841,Z1110⟩,⟨(R Z2027 u104 104),Z5744,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7387,(R u65 Z441 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5136,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2230,Z5939,Z2230,Z2230⟩,⟨Z3075,Z6688,Z3075,Z3075⟩⟩,⟨⟨Z676,Z4268,Z7647,Z676⟩,⟨(R u90 Z1527 90),(R Z5288 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6127,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u118 118),Z6831,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7055,(R u1 Z39 1)⟩,⟨Z937,Z4716,Z7755,Z937⟩,⟨(R u36 Z1832 36),Z5499,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2667 36),Z6474,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z286 102),Z3739,(R Z7153 u104 104),(R u102 Z286 102)⟩,⟨(R u24 Z1183 24),(R Z4887 u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2089,Z5826,Z2089,Z2089⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6599,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4004,(R Z7432 u118 118),(R u76 Z496 76)⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨(R u36 Z2259 36),Z5998,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3111,Z6728,Z3111,Z3111⟩⟩,⟨⟨Z712,Z4327,(R Z7672 u104 104),Z712⟩,⟨(R u90 Z1543 90),(R Z5309 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2493,Z6156,Z2493,Z2493⟩,⟨(R u127 Z3253 127),(R Z6849 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7079,(R u1 Z92 1)⟩,⟨Z980,(R Z4771 u84 84),(R Z7779 u104 104),Z980⟩,⟨(R Z1894 u38 38),Z5638,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6511,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,Z7171,(R u79 Z341 79)⟩,⟨(R u24 Z1199 24),(R Z5058 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2137,(R Z5844 u106 106),Z2137,Z2137⟩,⟨Z2966,(R Z6639 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z595 76),Z4148,(R Z7471 u104 104),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),(R Z5205 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,(R Z6024 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6766,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R Z7690 u104 104),(R u15 Z732 15)⟩,⟨Z1618,Z5352,Z1618,Z1618⟩,⟨(R u113 Z2525 113),(R Z6268 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z6888,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3642,Z7114,(R u76 Z178 76)⟩,⟨(R Z1071 u81 81),Z4796,Z7804,(R Z1071 u81 81)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5704,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2806,(R Z6543 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z400 u88 88),Z3854,(R Z7346 u104 104),(R Z400 u88 88)⟩,⟨(R Z1287 u81 81),Z5087,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,Z5864,Z2153,Z2153⟩,⟨(R u63 Z3019 63),Z6663,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,(R Z4211 u84 84),(R Z7615 u104 104),Z618⟩,⟨Z1494,(R Z5243 u84 84),Z1494,Z1494⟩,⟨Z2361,Z6082,Z2361,Z2361⟩,⟨Z3194,(R Z6811 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),Z4536,(R Z7717 u104 104),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5398 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,Z6972,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7007 u118 118),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4676,Z7742,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1820 36),Z5456,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2632 113),(R Z6424 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3703,Z7137,(R Z270 u38 38)⟩,⟨(R u24 Z1130 24),Z4855,(R Z7849 u118 118),(R u24 Z1130 24)⟩,⟨(R u36 Z2036 36),Z5749,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u24 Z2863 24),(R Z6575 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,Z7396,(R u65 Z450 65)⟩,⟨Z1341,Z5145,Z1341,Z1341⟩,⟨Z2240,Z5968,Z2240,Z2240⟩,⟨Z3093,Z6700,Z3093,Z3093⟩⟩,⟨⟨Z690,Z4296,Z7651,Z690⟩,⟨(R u90 Z1531 90),(R (R Z5292 u84 84) u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z6835,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R Z7061 u104 104),(R u65 Z62 65)⟩,⟨Z961,Z4732,Z7760,Z961⟩,⟨(R u36 Z1836 36),Z5506,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2694 u100 100),Z6480,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3746,(R Z7157 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1187 24),Z4892,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2105,Z5831,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4024 u106 106),(R Z7442 u118 118),(R u15 Z525 15)⟩,⟨Z1401,Z5190,Z1401,Z1401⟩,⟨(R u76 Z2287 76),(R Z6004 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3116,Z6733,Z3116,Z3116⟩⟩,⟨⟨Z717,Z4348,Z7677,Z717⟩,⟨Z1550,Z5314,Z1550,Z1550⟩,⟨Z2503,Z6167,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z6854 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7098,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4777 u84 84) u106 106),Z7786,Z1023⟩,⟨(R u102 Z1901 102),Z5652,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z6524,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3810,(R Z7330 u118 118),Z349⟩,⟨(R u24 Z1205 24),(R (R Z5066 u84 84) u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2141,(R Z5848 u106 106),Z2141,Z2141⟩,⟨Z2979,(R Z6644 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z605 76),Z4172,(R Z7486 u118 118),(R u76 Z605 76)⟩,⟨Z1456,(R Z5210 u84 84),Z1456,Z1456⟩,⟨Z2343,Z6032,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6770,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4472,(R Z7695 u118 118),(R u15 Z741 15)⟩,⟨Z1645,Z5362,Z1645,Z1645⟩,⟨(R u113 Z2530 113),Z6279,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z6894 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3654,Z7119,(R u1 Z199 1)⟩,⟨Z1076,Z4802,(R Z7822 u104 104),Z1076⟩,⟨Z1978,Z5726,Z1978,Z1978⟩,⟨(R u63 Z2820 63),Z6548,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,(R Z7355 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5099,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2158,Z5869,Z2158,Z2158⟩,⟨(R u63 Z3036 63),Z6671,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4232 u84 84),(R Z7630 u118 118),(R u15 Z634 15)⟩,⟨Z1499,(R Z5255 u84 84),Z1499,Z1499⟩,⟨(R Z2370 u38 38),(R Z6096 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3198,Z6819,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),Z4552,Z7724,(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),(R Z5402 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6326,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3321,Z6982,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7018 u104 104),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4688,Z7747,(R u90 (R u82 Z908 82) 90)⟩,⟨(R u36 Z1824 36),Z5460,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3716,Z7144,Z275⟩,⟨Z1167,(R Z4876 u106 106),Z1167,Z1167⟩,⟨Z2040,(R Z5817 u106 106),Z2040,Z2040⟩,⟨(R u24 Z2875 24),Z6582,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z466,Z3966,Z7417,Z466⟩,⟨Z1364,Z5168,Z1364,Z1364⟩,⟨(R u36 Z2244 36),Z5985,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3097,Z6708,Z3097,Z3097⟩⟩,⟨⟨Z695,Z4304,Z7657,Z695⟩,⟨Z1535,(R (R Z5297 u84 84) u106 106),Z1535,Z1535⟩,⟨Z2454,(R Z6143 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R Z7066 u118 118),(R u65 Z66 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4756,Z7765,(R (R Z965 u81 81) u84 84)⟩,⟨(R u36 Z1840 36),(R Z5601 u106 106),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6490,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7162,(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),Z4897,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2121,Z5835,Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6619,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4040,Z7449,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5195 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2312,Z6011,Z2312,Z2312⟩,⟨Z3120,Z6738,Z3120,Z3120⟩⟩,⟨⟨Z721,Z4364,Z7681,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5321,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7102,(R u65 Z128 65)⟩,⟨Z1048,(R Z4782 u84 84),Z7793,Z1048⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨Z2764,Z6532,Z2764,Z2764⟩⟩,⟨⟨Z364,Z3817,(R Z7336 u104 104),Z364⟩,⟨(R Z1260 u26 26),(R Z5072 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2145,Z5853,Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R Z6649 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z609 76),Z4188,Z7578,(R u76 Z609 76)⟩,⟨Z1470,(R Z5218 u84 84),Z1470,Z1470⟩,⟨Z2348,Z6058,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,Z7702,(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z5368,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),Z6284,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6921,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3665,Z7124,(R u65 Z221 65)⟩,⟨Z1085,Z4809,(R (R Z7828 u104 104) u118 118),Z1085⟩,⟨Z1999,(R Z5735 u106 106),Z1999,Z1999⟩,⟨(R u127 Z2834 127),Z6556,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R Z7360 u118 118),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5119,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2211,Z5891,Z2211,Z2211⟩,⟨(R u127 Z3050 127),Z6676,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4243 u84 84),Z7638,(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5261 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u102 Z2382 102),Z6107,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3209,Z6823,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z767 15),Z4636,(R Z7730 u118 118),(R u15 Z767 15)⟩,⟨(R u36 Z1772 36),Z5408,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3327,Z6989,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z6996,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R Z4656 u106 106),Z7735,(R u79 Z788 79)⟩,⟨Z1809,Z5415,Z1809,Z1809⟩,⟨(R u49 Z2607 49),Z6348,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z7130 u104 104),(R u65 Z233 65)⟩,⟨Z1096,Z4836,Z7833,Z1096⟩,⟨Z2022,Z5740,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z6562 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7380 u104 104),(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5131 u106 106),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2223,Z5931,Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R Z6684 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4252 u84 84),Z7643,(R u79 Z660 79)⟩,⟨Z1515,(R Z5266 u84 84),Z1515,Z1515⟩,⟨(R u102 Z2394 102),Z6122,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3226,Z6828,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7028,Z35⟩,⟨Z934,Z4704,(R (R Z7752 u104 104) u118 118),Z934⟩,⟨(R u36 Z1829 36),(R Z5491 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2664 36),Z6460,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u102 Z283 102),Z3733,Z7149,(R u102 Z283 102)⟩,⟨(R Z1179 u88 88),(R Z4884 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2054 u38 38),Z5823,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6591,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z3988,(R Z7427 u104 104),(R Z484 u26 26)⟩,⟨Z1388,(R Z5177 u106 106),Z1388,Z1388⟩,⟨(R u36 Z2253 36),Z5994,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3108,Z6720,Z3108,Z3108⟩⟩,⟨⟨Z708,Z4320,(R Z7668 u104 104),Z708⟩,⟨Z1540,(R Z5304 u84 84),Z1540,Z1540⟩,⟨Z2478,Z6151,Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3560,Z7074,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z976 24),Z4767,Z7775,(R u24 Z976 24)⟩,⟨Z1886,Z5626,Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z6506 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7167,(R u79 Z334 79)⟩,⟨(R u24 Z1196 24),Z4902,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2133 u106 106),(R Z5840 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6635 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4132,(R Z7459 u118 118),(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5202 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2327,Z6019,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4444 u106 106),(R Z7687 u118 118),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5341,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6256,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6881 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3637,Z7109,(R u36 Z160 36)⟩,⟨Z1058,Z4788,(R Z7798 u104 104),Z1058⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5694,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2777 u38 38),Z6539,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z375,Z3845,Z7343,Z375⟩,⟨(R u90 Z1268 90),(R Z5081 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2150,Z5858,Z2150,Z2150⟩,⟨(R u90 Z3009 90),Z6656,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4204 u84 84),Z7594,(R u76 Z615 76)⟩,⟨Z1482,(R Z5236 u84 84),Z1482,Z1482⟩,⟨Z2355,(R Z6075 u104 104),Z2355,Z2355⟩,⟨Z3188,Z6790,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z750 79),Z4524,(R Z7714 u104 104),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5393,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6306,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z6944 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7002 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4665 u106 106),(R Z7739 u118 118),(R u79 Z792 79)⟩,⟨(R Z1815 u100 100),Z5440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2622 113),Z6416,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3697,Z7134,Z247⟩,⟨(R u82 Z1119 82),(R Z4852 u106 106),Z7843,(R u82 Z1119 82)⟩,⟨(R Z2028 u104 104),Z5746,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6567,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7389,(R u65 Z446 65)⟩,⟨(R u90 Z1333 90),Z5137,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2236,Z5959,Z2236,Z2236⟩,⟨Z3085,Z6691,Z3085,Z3085⟩⟩,⟨⟨Z682,Z4272,Z7648,Z682⟩,⟨Z1528,(R Z5289 u84 84),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6128,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6832 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7056,(R u1 Z40 1)⟩,⟨Z940,Z4720,Z7756,Z940⟩,⟨(R u36 Z1833 36),Z5502,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2669,Z6475,Z2669,Z2669⟩⟩,⟨⟨(R u102 Z288 102),Z3741,(R Z7154 u104 104),(R u102 Z288 102)⟩,⟨(R u24 Z1184 24),Z4889,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2095,Z5827,Z2095,Z2095⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4007,Z7434,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨Z2274,Z6000,Z2274,Z2274⟩,⟨Z3113,(R Z6729 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z714,Z4328,Z7673,Z714⟩,⟨(R u90 Z1544 90),(R Z5310 u84 84),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2496,Z6159,Z2496,Z2496⟩,⟨(R u127 Z3254 127),Z6850,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z7080 u118 118),(R u1 Z104 1)⟩,⟨(R u24 Z987 24),(R Z4772 u84 84),(R (R Z7780 u104 104) u118 118),(R u24 Z987 24)⟩,⟨(R Z1896 u38 38),Z5639,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6514,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,Z7295,(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),(R Z5060 u84 84),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2138,(R Z5845 u106 106),Z2138,Z2138⟩,⟨Z2968,(R Z6640 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z600 76),Z4160,(R (R Z7472 u104 104) u118 118),(R u76 Z600 76)⟩,⟨Z1447,(R Z5206 u84 84),Z1447,Z1447⟩,⟨Z2338,Z6027,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4460,Z7692,(R u15 Z734 15)⟩,⟨(R u24 Z1623 24),(R Z5356 u106 106),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6890,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3644,Z7115,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1072 u81 81),Z4797,Z7814,(R Z1072 u81 81)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5705,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2811 63),(R Z6544 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3858,Z7350,(R Z401 u104 104)⟩,⟨(R u90 Z1315 90),Z5089,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2154,Z5865,Z2154,Z2154⟩,⟨(R u63 Z3023 63),Z6664,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4212 u84 84),(R (R Z7616 u104 104) u118 118),(R u15 Z621 15)⟩,⟨Z1495,(R Z5244 u84 84),Z1495,Z1495⟩,⟨Z2364,Z6088,Z2364,Z2364⟩,⟨Z3195,Z6815,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),Z4540,Z7718,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7008,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,Z7744,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R Z5457 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3704,(R Z7138 u104 104),(R Z271 u38 38)⟩,⟨(R u24 Z1132 24),Z4856,Z7850,(R u24 Z1132 24)⟩,⟨(R u36 Z2037 36),Z5750,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u24 Z2866 24),(R Z6576 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7397 u118 118),(R u65 Z452 65)⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨Z3094,(R Z6703 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z691,Z4300,(R Z7653 u104 104),Z691⟩,⟨(R u90 Z1532 90),(R (R Z5294 u84 84) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7062,(R u65 Z63 65)⟩,⟨Z962,(R Z4751 u84 84),Z7762,Z962⟩,⟨(R u36 Z1837 36),Z5507,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2695 u84 84),Z6483,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u102 Z293 102),Z3747,Z7158,(R u102 Z293 102)⟩,⟨(R u24 Z1188 24),Z4894,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2107,Z5832,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6610,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,Z7443,(R u15 Z531 15)⟩,⟨Z1403,Z5191,Z1403,Z1403⟩,⟨(R (R Z2289 u100 100) u106 106),Z6007,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3117,Z6735,Z3117,Z3117⟩⟩,⟨⟨Z718,Z4352,Z7678,Z718⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨(R Z2504 u104 104),Z6168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z6855,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7099,(R u65 Z118 65)⟩,⟨Z1025,(R Z4778 u84 84),Z7788,Z1025⟩,⟨(R u102 Z1905 102),(R Z5656 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),(R Z6526 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3813,Z7332,Z353⟩,⟨Z1235,(R Z5069 u84 84),Z1235,Z1235⟩,⟨Z2142,(R Z5849 u106 106),Z2142,Z2142⟩,⟨Z2986,(R (R Z6646 u104 104) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z606 76),Z4176,Z7487,(R u76 Z606 76)⟩,⟨Z1465,(R Z5211 u84 84),Z1465,Z1465⟩,⟨Z2344,Z6038,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6772 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4484,Z7696,(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5365,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6896,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3656,Z7120,(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),Z4805,(R Z7824 u104 104),(R u24 Z1078 24)⟩,⟨Z1980,Z5728,Z1980,Z1980⟩,⟨(R u63 Z2823 63),Z6551,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3862,Z7356,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1320 90),Z5101,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2191,Z5870,Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4236 u84 84),Z7633,(R u79 Z645 79)⟩,⟨Z1500,(R Z5256 u84 84),Z1500,Z1500⟩,⟨(R Z2374 u38 38),Z6098,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3199,Z6820,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),Z7726,(R u15 Z761 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5403,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),Z6328,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z6983,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7019 u104 104),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4692,(R Z7748 u104 104),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u36 Z1825 36),Z5461,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2647,Z6450,Z2647,Z2647⟩⟩,⟨⟨Z276,Z3718,(R Z7145 u104 104),Z276⟩,⟨Z1168,Z4879,Z1168,Z1168⟩,⟨(R u36 Z2047 36),(R Z5818 u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u24 Z2878 24),Z6583,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z477,Z3970,(R Z7421 u118 118),Z477⟩,⟨Z1366,Z5169,Z1366,Z1366⟩,⟨Z2245,Z5986,Z2245,Z2245⟩,⟨Z3099,(R Z6710 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z702,Z4308,(R Z7658 u118 118),Z702⟩,⟨Z1536,(R Z5299 u84 84),Z1536,Z1536⟩,⟨Z2465,(R Z6144 u104 104),Z2465,Z2465⟩,⟨(R u63 Z3242 63),Z6840,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3547,Z7067,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z966 u81 81) u84 84),Z4757,(R Z7766 u118 118),(R (R Z966 u81 81) u84 84)⟩,⟨(R u36 Z1843 36),Z5604,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6494,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7163,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z4898,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2122,Z5836,Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4044,Z7450,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1424 90),(R Z5196 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2316,Z6012,Z2316,Z2316⟩,⟨Z3121,Z6739,Z3121,Z3121⟩⟩,⟨⟨Z722,Z4368,(R Z7683 u118 118),Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5323,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R Z6868 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7103,(R u65 Z129 65)⟩,⟨Z1051,(R Z4783 u84 84),(R Z7794 u118 118),Z1051⟩,⟨(R u102 Z1955 102),Z5662,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2768,Z6534,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z365 24),Z3823,Z7338,(R u24 Z365 24)⟩,⟨(R u90 Z1262 90),Z5073,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2146,Z5854,Z2146,Z2146⟩,⟨(R u90 Z2995 90),(R Z6651 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4192 u84 84),(R Z7581 u104 104),(R u76 Z611 76)⟩,⟨Z1471,(R Z5219 u84 84),Z1471,Z1471⟩,⟨Z2349,Z6062,Z2349,Z2349⟩,⟨Z3175,Z6781,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4500,(R Z7703 u118 118),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z5369,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6286 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6922,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3666,Z7125,(R u65 Z225 65)⟩,⟨Z1086,Z4810,(R Z7829 u104 104),Z1086⟩,⟨Z2001,(R Z5736 u106 106),Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6557,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,Z7361,(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z5121,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2212,Z5895,Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6678,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4244 u84 84),Z7639,(R u79 Z656 79)⟩,⟨Z1508,(R Z5262 u84 84),Z1508,Z1508⟩,⟨(R u102 Z2383 102),Z6108,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z6824,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z768 15),Z4640,Z7731,(R u15 Z768 15)⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R u49 Z2595 49),Z6338,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3328,(R Z6990 u118 118),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33768 ok33768)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s32624 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 1044946176170344498) (lf 57349)) (node (lf 10994736874783047434250) (lf 864776894657396764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832787653) (lf 9150566950839874437184) (lf 14832787653) (lf 14832787653)) (node (lf 141303956283577) (lf 127552476512264) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13490004101) (lf 123151745089571) (lf 1044950575827533898) (lf 13490004101)) (node (lf 135802102669479) (lf 9298122869240100470812) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 945830694914506760) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 127556905418764) (lf 8658034801) (lf 8658034801))) (node (node (lf 1243008891726479364) (lf 1080971125838446656) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1441187619047669792) (lf 1008923970718318632) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 882803388063408178) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 111057922768916) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 6715398548333900709904) (lf 1269911) (lf 1269911)) (node (lf 7181393995) (lf 8855337974269622157364) (lf 7181393995) (lf 7181393995)) (node (lf 7852679251) (lf 801715503818244104) (lf 7852679251) (lf 7852679251)) (node (lf 3490125) (lf 127558113525796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 810737552788455440) (lf 7453367412465659838520) (lf 1204363)) (node (lf 1581201) (lf 8264925057125391384604) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 8855419050058031251528) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 97859890610188) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887580933094851559428) (lf 981880387217866798) (lf 134155988795480) (lf 9887580933094851559428)) (node (lf 66524816023605) (lf 1080959575597105192) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695256) (lf 107758515421196) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 107756703219732) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1135020366734786638) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 127558315704388) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 945847186716147748) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 8264952072126085890064) (lf 1319069) (lf 1319069)) (node (lf 7315480589) (lf 9150666023434607001652) (lf 7315480589) (lf 7315480589)) (node (lf 2007157) (lf 945830694041714696) (lf 2007157) (lf 2007157)) (node (lf 3277145) (lf 828753598149492774) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13154451589) (lf 85766403588124) (lf 1044956072177795128) (lf 13154451589)) (node (lf 8929061901273685835922) (lf 7896026204447548293148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900700) (lf 127554489204748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892968591) (lf 1135014320561684532) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 900819985864507432) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 107764957872148) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 91266713174036) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 1117015865977405536) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 115455096979538) (lf 7584211051) (lf 7584211051)) (node (lf 3211577) (lf 990889780730806308) (lf 3211577) (lf 3211577))) (node (node (lf 55528894308389) (lf 8855301925681393827856) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893165199) (lf 9150666024534118629430) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 7231925392399170682888) (lf 16980549813) (lf 16980549813)) (node (lf 3162467) (lf 1098969576329019430) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 1134996726765027356) (lf 990899676335767620) (lf 13355901063)) (node (lf 16443187381) (lf 7896107269240841109532) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 9298239996915272777818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 127555697311756) (lf 2105591) (lf 2105591))) (node (node (lf 1812111379) (lf 963877535123947578) (lf 1812111379) (lf 1812111379)) (node (lf 1581213) (lf 963875879145439272) (lf 1581213) (lf 1581213)) (node (lf 7315693605) (lf 15570821156) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 101160975794196) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875818004) (lf 9150287701274697891856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166948361) (lf 7084387492795500675124) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 134155989409908) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 909835981346619428) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427527) (lf 8043744265628499492880) (lf 127005338427527) (lf 127005338427527)) (node (lf 131955221397648) (lf 8043681241621995257920) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943)) (node (lf 3277173) (lf 7453367409167124955186) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 1044950574216921138) (lf 155659)) (node (lf 25841409253391) (lf 981870486713860124) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184259268) (lf 9298167925027583557696) (lf 134155184259268) (lf 134155184259268)) (node (lf 9445854497302812360888) (lf 91262015406092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2885787659) (lf 136350381572136) (lf 111057922883658) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 74774039224328) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 120952453791756) (lf 8657969217) (lf 8657969217))) (node (node (lf 1243022086335799300) (lf 1135014321366990912) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1581241) (lf 1008926169741606952) (lf 1581241) (lf 1581241)) (node (lf 9076870068535266164902) (lf 945860937054306354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 15569977364) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 7895990169053459496976) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 8855364995867386429492) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332435) (lf 909801896485748744) (lf 8255332435) (lf 8255332435)) (node (lf 3440975) (lf 134148204101668) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1044942878038065208) (lf 1089541)) (node (lf 1466419) (lf 6715425576528734748700) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 9150593976835685220424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 111055640756236) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 1135002774548742190) (lf 134155988795500) (lf 3154255887)) (node (lf 94300641436780481776877608) (lf 837768490630152232) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 12987084341976450662432) (lf 115455096930316) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260675) (lf 7248052244) (lf 3260675) (lf 3260675))) (node (node (lf 10738647176) (lf 1008923977362178134) (lf 10738647176) (lf 10738647176)) (node (lf 4899512325) (lf 9150395804158429397038) (lf 4899512325) (lf 4899512325)) (node (lf 7181262891) (lf 1098986069003329604) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 1098969576328445988) (lf 3522863) (lf 3522863))) (node (node (lf 1319057) (lf 7084369458605781860368) (lf 1319057) (lf 1319057)) (node (lf 7315628045) (lf 7379562420672666271798) (lf 7315628045) (lf 7315628045)) (node (lf 112434676557187077582389300) (lf 1098953083654012936) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3391835) (lf 9002893904764476096550) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 878301993364799516) (lf 1099005864776204344) (lf 2617319431)) (node (lf 64325255864371) (lf 7084387479601361141788) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 8265123247394833252438) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 15569600524) (lf 17249050845) (lf 17249050845))) (node (node (lf 10035172900632860393480) (lf 900819991971561526) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856947) (lf 1080963973643681832) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 115455096930324) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 828760191729549332) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 1135039058432458864) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 8855419035764380090414) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927727) (lf 115455969452114) (lf 7449927727) (lf 7449927727)) (node (lf 3440955) (lf 990893079265738788) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 7896107262643771342864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15101190345) (lf 8043645209526441345082) (lf 15101190345) (lf 15101190345)) (node (lf 8121147495) (lf 801715507710803976) (lf 8121147495) (lf 8121147495)) (node (lf 3342691) (lf 127555697311786) (lf 3342691) (lf 3342691)))) (node (node (node (lf 22541129293831) (lf 98966985670696) (lf 990899677409542212) (lf 22541129293831)) (node (lf 31339772698647) (lf 9150485866255372320796) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 9298276029010826690656) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 909834881834975244) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 1116994973108994106) (lf 5570256915) (lf 5570256915)) (node (lf 2072733) (lf 1116998268757737512) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 860288695038050342) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 891820483057057812) (lf 3375389) (lf 3375389))) (node (node (lf 120957017759898) (lf 819734300642836496) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 74769206706184) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 9298122862643030704144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 9298059838636526469184) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621122649) (lf 9002902895471056437256) (lf 70926621122649) (lf 70926621122649)) (node (lf 3375481) (lf 1044942877635412018) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1098976173398622258) (lf 1138821)) (node (lf 11745419407) (lf 1134992876326158364) (lf 11745419407) (lf 11745419407)) (node (lf 134155184259268) (lf 8043708267617806041160) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410180968632) (lf 108856348934156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13624270987) (lf 819750800632234030) (lf 1099005865984163914) (lf 13624270987)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 12817956876) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 120953527566348) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237139) (lf 1008916280780783688) (lf 1237139) (lf 1237139)) (node (lf 12953526433) (lf 1080987063388209192) (lf 12953526433) (lf 12953526433)) (node (lf 136904835899593) (lf 891820484734795844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424553) (lf 120953527566356) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627507527822) (lf 9297942718657935556624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 8855401024664405458996) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 1098953083653881864) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 7231925408891845099558) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 963877532305375248) (lf 1044943977549709368) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 7896017197248293535772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 9298276015816687157320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 15569551372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 81605370723237347941498886) (lf 963869287243235380) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12953526455) (lf 963869282075574312) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 15570821132) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 828753594659684372) (lf 3350935) (lf 3350935))) (node (node (lf 12349341832) (lf 1135024764781297750) (lf 12349341832) (lf 12349341832)) (node (lf 15369543813) (lf 7379562416274619760686) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 127556637941830) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 15569600548) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 9150404794865009737744) (lf 15101075617) (lf 15101075617)) (node (lf 1495254456089477132) (lf 9150449851752004452406) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13724936103172250566708) (lf 747672312182259720) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3318163) (lf 945847187119161382) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 927831143905607708) (lf 891820485607211076) (lf 79187223900077411688054791)) (node (lf 31339638464533) (lf 7600923335263932383260) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 127555294609420) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784712) (lf 1008913531129298998) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581243) (lf 900822184887795752) (lf 1581243) (lf 1581243)) (node (lf 1990891) (lf 15570034708) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 945853783786012692) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 7248535640) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 891820483057057828) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 9150485859658302554128) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101190289) (lf 9298023806540972556346) (lf 15101190289) (lf 15101190289)) (node (lf 7986667575) (lf 828737104132898824) (lf 7986667575) (lf 7986667575)) (node (lf 3375473) (lf 127556502716458) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 105564055535656) (lf 909835983628353606) (lf 9740205138888510980100)) (node (lf 65424633258023) (lf 8265069172313467502620) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 74771018711048) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 127556502716428) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 927848738507571264) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 1008916274136809512) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 127556167974950) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 127556502716436) (lf 3522845) (lf 3522845))) (node (node (lf 221199) (lf 927820693310341136) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 8265006135112823734324) (lf 13490512009) (lf 13490512009)) (node (lf 16175194345) (lf 909801896485683208) (lf 16175194345) (lf 16175194345)) (node (lf 3293511) (lf 990907372917112868) (lf 3293511) (lf 3293511))) (node (node (lf 31338833174537) (lf 9150593946049359642640) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512451469747699730) (lf 9150512907644345892928) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950812216) (lf 1044950571398348808) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3473785) (lf 7748524321546269409330) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 131952334995523) (lf 127555295084594) (lf 1138823)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 8043744296414825070664) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 15569420300) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140957195) (lf 900815593925050414) (lf 1099005866521034834) (lf 1140957195)) (node (lf 35737953558569) (lf 864786790262095912) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 105014500835340) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 91262015537172) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 1135017065582231619) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1135039055815114792) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 107758515585092) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244331) (lf 91262283989028) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 7379508356586416799760) (lf 6509830173) (lf 6509830173)) (node (lf 7315480645) (lf 9150566944242804670516) (lf 7315480645) (lf 7315480645)) (node (lf 16846315731) (lf 828737101985251336) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 9002812839971183280166) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 1116982327450206224) (lf 1044950574619574328) (lf 2483200005)) (node (lf 6863008549520194945170) (lf 9150395794262824747036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769417) (lf 9298122896727891165262) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020102025499227619436) (lf 828753594659684364) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745222795) (lf 1008905283517022260) (lf 11745222795) (lf 11745222795)) (node (lf 16711688377) (lf 1116991671687872552) (lf 16711688377) (lf 16711688377)) (node (lf 942147) (lf 134153237331980) (lf 942147) (lf 942147)) (node (lf 3178761) (lf 945847186716147732) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 1080983768276009050) (lf 6107144219) (lf 6107144219)) (node (lf 56630687899719) (lf 9298023799943902789678) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 945866978798223434) (lf 8389533805) (lf 8389533805)) (node (lf 3473719) (lf 891810587452260388) (lf 3473719) (lf 3473719))) (node (node (lf 352291) (lf 7600923328666862616592) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 9298059833138968330294) (lf 13893198023) (lf 13893198023)) (node (lf 16980582645) (lf 74772696612872) (lf 16980582645) (lf 16980582645)) (node (lf 3473761) (lf 1044956070969835558) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 1008892084880695324) (lf 1044946177378304068) (lf 13355786375)) (node (lf 11363716797751741530148) (lf 8855301932278463594524) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675210) (lf 8855446081551400173658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 909828284765110284) (lf 974959) (lf 974959))) (node (node (lf 1187977) (lf 1135014320695902262) (lf 1187977) (lf 1187977)) (node (lf 2072763) (lf 1116994970222805032) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 107758515421220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 882806686598234132) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 7600761199080276983824) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 120953527591004) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 990899676335603748) (lf 3473729) (lf 3473729))) (node (node (lf 88859811084653856798556166) (lf 8265069165716397735952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174882961) (lf 9150593969139103825978) (lf 16174882961) (lf 16174882961)) (node (lf 16712130743) (lf 7453367386077380771848) (lf 16712130743) (lf 16712130743)) (node (lf 3482023) (lf 7748461271151486107698) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083120300036) (lf 113260637044776) (lf 108858899628102) (lf 9740205152083120300036)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 105012487553032) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 108858899480588) (lf 8658067577) (lf 8658067577))) (node (node (lf 945853788618670227) (lf 981891934036115520) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564859) (lf 981897974504865832) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1098969576328912934) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 127556636950548) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 1080943082922639376) (lf 1319063) (lf 1319063)) (node (lf 15638012041) (lf 7600959377255090946100) (lf 15638012041) (lf 15638012041)) (node (lf 2105585) (lf 1098953083653816328) (lf 2105585) (lf 2105585)) (node (lf 3375437) (lf 120952453791780) (lf 3375437) (lf 3375437))) (node (node (lf 1333096278779019272) (lf 9298275985030361579536) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554793) (lf 74774039166984) (lf 136905775554793) (lf 136905775554793)) (node (lf 3219847) (lf 9002902918560800620594) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 9002920932959310135346) (lf 90117)) (node (lf 10994736881380117200906) (lf 900805692213231644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482323) (lf 9298140903429819285568) (lf 16443482323) (lf 16443482323)) (node (lf 136905641238713) (lf 1099005861554978824) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13490069641) (lf 123156241842216) (lf 945866979670638666) (lf 13490069641)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 990866691188293640) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 111057922768908) (lf 8658034785) (lf 8658034785))) (node (node (lf 1243022086335799314) (lf 1116998271643877440) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1441222253865320504) (lf 1080981565829988392) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781959) (lf 882810542271004722) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1098989367538040852) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 7084333429808762830864) (lf 1269903) (lf 1269903)) (node (lf 6107521035) (lf 9150485879449511854132) (lf 6107521035) (lf 6107521035)) (node (lf 7852679219) (lf 828737101985120264) (lf 7852679219) (lf 7852679219)) (node (lf 3539277) (lf 120953527566372) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335435) (lf 878300893047848976) (lf 7748515317645549535288) (lf 1335435)) (node (lf 1974465) (lf 8855220867485170778140) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 9150566955237920948296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 101158828146700) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 127558113656924) (lf 1171471)) (node (lf 66524279119913) (lf 1116988373152940072) (lf 66524279119913) (lf 66524279119913)) (node (lf 12986944728738600517664) (lf 108858027065356) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 108856349065236) (lf 3187075) (lf 3187075))) (node (node (lf 12416376969) (lf 981902377450422358) (lf 12416376969) (lf 12416376969)) (node (lf 1728707) (lf 7600869301964008489006) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 107764958199876) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 990883183660941348) (lf 3440943) (lf 3440943))) (node (node (lf 10805813393) (lf 8855247882485865283600) (lf 10805813393) (lf 10805813393)) (node (lf 7315628101) (lf 9298239976024551850036) (lf 7315628101) (lf 7315628101)) (node (lf 66528306159669) (lf 74772696563720) (lf 66528306159669) (lf 66528306159669)) (node (lf 3293529) (lf 9002839861568947552294) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 783715955829489692) (lf 990893080339775544) (lf 1105927)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 104575551798932480008470554) (lf 9150666037728258162766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599029) (lf 91266713174028) (lf 16980599029) (lf 16980599029))) (node (node (lf 7600842263877932630150) (lf 837769597188259894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957909018) (lf 963870381587218472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 107758515421204) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1098969576328445972) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 1135030262339436640) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 9298086850338686091310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 990907373118521426) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 127555294609444) (lf 3277113) (lf 3277113))) (node (node (lf 10773132748219717271556) (lf 9150449830861283524624) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040714383) (lf 9298239977124063477814) (lf 16040714383) (lf 16040714383)) (node (lf 16443547829) (lf 7748434226463977652232) (lf 16443547829) (lf 16443547829)) (node (lf 3228003) (lf 882803388063301674) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 127556502880324) (lf 13356032135)) (node (lf 134152768102578) (lf 8043681221830785957916) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 101162317971468) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 981886984287633466) (lf 3422724115) (lf 3422724115)) (node (lf 2072769) (lf 981890277923356712) (lf 2072769) (lf 2072769)) (node (lf 7852564549) (lf 7248535588) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 990893079265738772) (lf 3277077) (lf 3277077))) (node (node (lf 10478164982626875817996) (lf 9297861653864642740240) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1477229061188665412) (lf 8264979113515059462196) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1657395039200723052) (lf 134155988795487) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 990900775847247908) (lf 3195205) (lf 3195205))) (node (node (lf 819750800901554310) (lf 8265105194513416765456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131956429406352) (lf 8265042170506912530496) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577650871) (lf 7453376393276635529224) (lf 16577650871) (lf 16577650871)) (node (lf 3309941) (lf 7748515314347014651954) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 9002956961756329164850) (lf 548883)) (node (lf 61026049810471) (lf 1008892084880736284) (lf 61026049810471) (lf 61026049810471)) (node (lf 14765670596) (lf 9150666030031676768320) (lf 14765670596) (lf 14765670596)) (node (lf 1153058410315284664) (lf 97859890479116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5033271307) (lf 138549404860456) (lf 1044956073385754698) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 8855446047466539712540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1098983321566609416) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 15569977356) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237015) (lf 963880282359513160) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 1080983764853276712) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803303) (lf 1004418177570586674) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 7248478228) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 8264925050528321617936) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 9150512901047276126260) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 74772696432648) (lf 7718199347) (lf 7718199347)) (node (lf 3457359) (lf 882796790993469478) (lf 3457359) (lf 3457359)))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 882806689282687032) (lf 872488965)) (node (lf 32439284441139) (lf 7084360458003596869660) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 9298167929425630068808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 115454224138252) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 819754099167117364) (lf 5301739535) (lf 5301739535)) (node (lf 11511308769138242388008) (lf 864790088797028392) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 17248821469) (lf 6376062988) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 134148203511828) (lf 3285391) (lf 3285391))) (node (node (lf 12349341846) (lf 1080981571400237142) (lf 12349341846) (lf 12349341846)) (node (lf 11953940559313576148996) (lf 9297969756748374245422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 97859890659364) (lf 3162419) (lf 3162419))) (node (node (lf 1581217) (lf 7600878292670588829712) (lf 1581217) (lf 1581217)) (node (lf 1495254456089526340) (lf 8043645207327418089526) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13724936103172250681396) (lf 6567788562548890320904) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3473755) (lf 7748524314949199642662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 1098979471933669432) (lf 4764803079)) (node (lf 29140480991253) (lf 7379535384781250838556) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139091) (lf 8855419057754612645974) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 828760191729549324) (lf 16980549853) (lf 16980549853))) (node (node (lf 10035172900632860393480) (lf 963877534855512118) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856923) (lf 1116992771199516712) (lf 16845856923) (lf 16845856923)) (node (lf 1990887) (lf 6376062996) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 882803388063301652) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 1135043456478969976) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 8855446057362144362542) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 127555697311780) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927598900822020) (lf 8043681215233716191248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16174932169) (lf 8265006138411358617658) (lf 16174932169) (lf 16174932169)) (node (lf 8121147479) (lf 9002812823478508863496) (lf 8121147479) (lf 8121147479)) (node (lf 3178861) (lf 101162317971498) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541129293829) (lf 98960543219752) (lf 127556503044164) (lf 22541129293829)) (node (lf 65424767508519) (lf 9298059818845317169180) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369947) (lf 9298276037806919712880) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 945863679390810124) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 1135009371618508858) (lf 5570453523) (lf 5570453523)) (node (lf 1135012671697354908) (lf 1135012667535654952) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15638241477) (lf 882810541465698342) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 909834881834975252) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 837748699420753936) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 7600923348458071916596) (lf 128106595147973) (lf 128106595147973)) (node (lf 202318730371182) (lf 747672307484426248) (lf 202318730371182) (lf 202318730371182)) (node (lf 3162439) (lf 945866977925742628) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 8265123208911926280208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 8043708263219759530048) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 1044946173351772168) (lf 66528305946681) (lf 66528305946681)) (node (lf 3408249) (lf 882803390747803698) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1044956071775141938) (lf 1204357)) (node (lf 16040452263) (lf 6641611578635998052380) (lf 16040452263) (lf 16040452263)) (node (lf 16376365252) (lf 8265069196502723313736) (lf 16376365252) (lf 16376365252)) (node (lf 2056315) (lf 111055640625164) (lf 2056315) (lf 2056315))) (node (node (lf 13624369291) (lf 837765199141748782) (lf 127557442404434) (lf 13624369291)) (node (lf 35737953558581) (lf 9298275991627431346204) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 6375505932) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 15570141196) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237127) (lf 1117002669690388552) (lf 1237127) (lf 1237127)) (node (lf 1597507) (lf 1117015860944044072) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 909834883244310596) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457321) (lf 15570141204) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 6715425569931664982032) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 9150548929844295155764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 747672307484622856) (lf 16443662515) (lf 16443662515)) (node (lf 3195219) (lf 7305712385186817523750) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 981874338628845584) (lf 7748542339243313807416) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 8043591149838238384156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 8043744299713359953998) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 7248052236) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731956875) (lf 963877534721294388) (lf 9731956875) (lf 9731956875)) (node (lf 16711622839) (lf 981883680853491752) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 15570034700) (lf 942181) (lf 942181)) (node (lf 3408135) (lf 882796790993436692) (lf 3408135) (lf 3408135))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 8043645202929371578414) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501035) (lf 127556637155398) (lf 8389501035) (lf 8389501035)) (node (lf 3359031) (lf 134148203560996) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 9297978747454954586128) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 9298023804341949300790) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 882780298319052808) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375457) (lf 1044950573411614758) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 963877533110681628) (lf 7748542345840383574084) (lf 9597689991)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 9298167937122211463254) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 1098976173398310924) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971768328) (lf 1080963977066709046) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953542813) (lf 963872580610506792) (lf 12953542813) (lf 12953542813)) (node (lf 1925283) (lf 7248535572) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 97862440861716) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 134148203995224) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 909834881834975268) (lf 3375425) (lf 3375425))) (node (node (lf 56627600613383) (lf 9298059812248247402512) (lf 56627600613383) (lf 56627600613383)) (node (lf 16174932113) (lf 8265042167208377647162) (lf 16174932113) (lf 16174932113)) (node (lf 16712130803) (lf 1044936277746974728) (lf 16712130803) (lf 16712130803)) (node (lf 3408241) (lf 15569977386) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605864921497911300) (lf 105557613084712) (lf 1044950575559098438) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 8855364982673246896156) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 105012487421960) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 107759387836428) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 963875884313002048) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 1080973869248479272) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 127554489671718) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 107759387836436) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 963849490866176016) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 8855301945472603127860) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974511) (lf 990866690986311688) (lf 1974511) (lf 1974511)) (node (lf 3342663) (lf 127557442355236) (lf 3342663) (lf 3342663))) (node (node (lf 31338833158153) (lf 9298167898639304491024) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668770955282) (lf 9298086860234290741312) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872496543863466033208) (lf 9002956938666584981512) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 3506553) (lf 891810588660383794) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 734172510832263184) (lf 1099005864373551154) (lf 1204359)) (node (lf 1581231) (lf 7379481341585722294300) (lf 1581231) (lf 1581231)) (node (lf 65426915254343) (lf 8265105225299742343240) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599027) (lf 7247921164) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946263563) (lf 927837191689322542) (lf 127558113525848) (lf 1946263563)) (node (lf 66524816023607) (lf 900815587817930792) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 105015306240012) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 2818867220) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1135043453861691432) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 990899676537126980) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260715) (lf 801731996492808228) (lf 3260715) (lf 3260715))) (node (node (lf 4362346513) (lf 7600869285471334072336) (lf 4362346513) (lf 4362346513)) (node (lf 5033730061) (lf 8855446060660679245876) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 882780298319003656) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 7231952430489609371686) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 1134996725959720976) (lf 9002956965054864048184) (lf 4630683653)) (node (lf 8929061901273753084066) (lf 9297969746852769595420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549291054346977352) (lf 8265123242996786741326) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14020102025499227619420) (lf 882796790993436684) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892706443) (lf 1008913530995081268) (lf 13892706443) (lf 13892706443)) (node (lf 1116998273120780468) (lf 1135006070465789992) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942115) (lf 134148203995148) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 91265370996756) (lf 3211529) (lf 3211529))) (node (node (lf 3959644179) (lf 1135026965952036954) (lf 3959644179) (lf 3959644179)) (node (lf 47833655336967) (lf 8265042160611307880494) (lf 47833655336967) (lf 47833655336967)) (node (lf 8389501029) (lf 990902975072010314) (lf 8389501029) (lf 8389501029)) (node (lf 3506487) (lf 909824986230177828) (lf 3506487) (lf 3506487))) (node (node (lf 417827) (lf 7896071233846752313360) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 8855446061760190873654) (lf 16040714443) (lf 16040714443)) (node (lf 16712114405) (lf 127552475971592) (lf 16712114405) (lf 16712114405)) (node (lf 3490145) (lf 990883184735125542) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 1008895937198424092) (lf 909834884116725828) (lf 11208351879)) (node (lf 12416622771) (lf 9150449837458353291292) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 9150593986731289870426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 945857082320945164) (lf 909407) (lf 909407))) (node (node (lf 1319057) (lf 864793393975787578) (lf 1319057) (lf 1319057)) (node (lf 16980074653) (lf 1135009369000722472) (lf 16980074653) (lf 16980074653)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 891813885987192852) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 7895909104260166680592) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964805) (lf 8855256909476329340980) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 15570821228) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 127556502716452) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120682653817520134) (lf 8855364976076177129488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079569) (lf 9298167921729048674362) (lf 16175079569) (lf 16175079569)) (node (lf 16577880279) (lf 8117450172732132589576) (lf 16577880279) (lf 16577880279)) (node (lf 3506545) (lf 1044936280565547058) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9731907719) (lf 117658683621416) (lf 1044956073117319238) (lf 9731907719)) (node (lf 101717107957911) (lf 8265105201110486532124) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 122604673597448) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 945866977925742604) (lf 8658067569) (lf 8658067569))) (node (node (lf 29139004465171) (lf 1008911880586788928) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564855) (lf 1008919572671741992) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 107764957872170) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 1098987168514752532) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 1116971880478474256) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 74769206771720) (lf 1990771) (lf 1990771)) (node (lf 3391821) (lf 15569977380) (lf 3391821) (lf 3391821))) (node (node (lf 1333096278779002888) (lf 783712100156768284) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 16309248211) (lf 9298122889031309770816) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554745) (lf 1098953083654438920) (lf 136905775554745) (lf 136905775554745)) (node (lf 3375485) (lf 7748542335944778924082) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 945853784188928050) (lf 155653)) (node (lf 90068884532267569981440010) (lf 927827290380107804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443400389) (lf 8855446067257749012544) (lf 16443400389) (lf 16443400389)) (node (lf 141303956185273) (lf 1098953083654602760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 900799099506311300) (lf 123151745310760) (lf 990902974870650954) (lf 900799099506311300)) (node (lf 135801968418983) (lf 8855419025868775440412) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 127556167729160) (lf 16980386013) (lf 16980386013)) (node (lf 8658034753) (lf 127557442355212) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243022085866012676) (lf 1116999922857476160) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11806492703664705568800) (lf 1117010363385823272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 882803389875388466) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 127557442355220) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 7379481334988652527632) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 9298059832039456702516) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 882780298318872584) (lf 7986896979) (lf 7986896979)) (node (lf 3359055) (lf 15570141220) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597587) (lf 819744752043212816) (lf 882806687940509752) (lf 1597587)) (node (lf 1974417) (lf 9150368772665060474908) (lf 1974417) (lf 1974417)) (node (lf 103367511432038389123694614) (lf 9298140907827865796680) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 107756703219724) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973579) (lf 1080959579020197934) (lf 1099005867192123484) (lf 1140973579)) (node (lf 66524816023593) (lf 1135002771930857512) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 111057050353676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 5905874964) (lf 3195139) (lf 3195139))) (node (node (lf 12416458889) (lf 981902379597906006) (lf 12416458889) (lf 12416458889)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 107759388057668) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 127554489204772) (lf 3457327) (lf 3457327))) (node (node (lf 12953329821) (lf 9150395787665754980368) (lf 12953329821) (lf 12953329821)) (node (lf 6241689613) (lf 9298276004821570879540) (lf 6241689613) (lf 6241689613)) (node (lf 68727597867109) (lf 127552475922440) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342681) (lf 1044942876830105638) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1006706695) (lf 878300893853155356) (lf 9003002001051137835064) (lf 1006706695)) (node (lf 31339638579237) (lf 8855256896282189807644) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 9298239990318203011150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 1098969576328445964) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 981884780365135912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 108858027065364) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 97859890659348) (lf 3178765) (lf 3178765))) (node (node (lf 12550643867) (lf 1135030264486920288) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 127557443248210) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 97863783039012) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927599102173218) (lf 9298023783451228373008) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131405532717199) (lf 9298276005921082507318) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298276040563618513076) (lf 8117369107938839773192) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3260771) (lf 1098976173398310954) (lf 3260771) (lf 3260771)))) (node (node (node (lf 7305658333200028598407) (lf 95668450738216) (lf 107759388000324) (lf 7305658333200028598407)) (node (lf 1499191) (lf 8265042150715703230492) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 9150666047623862812768) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 1098979471933243404) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 1008908582051905594) (lf 5570207763) (lf 5570207763)) (node (lf 1482909) (lf 1008911876090232872) (lf 1482909) (lf 1482909)) (node (lf 7852564517) (lf 134148203995172) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 127555697311764) (lf 3293461) (lf 3293461))) (node (node (lf 14832345243) (lf 783705503087001616) (lf 14832345243) (lf 14832345243)) (node (lf 1477229061188665352) (lf 8855274923874838855732) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1657395039200723052) (lf 134148204101727) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 127556636950564) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981531652258) (lf 8855401004873196158992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429357200) (lf 8855337980866691924032) (lf 131956429357200) (lf 131956429357200)) (node (lf 9150697582724241866934) (lf 1044943974328483848) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3342709) (lf 882803389405626418) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 990889780731117618) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 1080949679992406044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376365266) (lf 9298239982621621616704) (lf 16376365266) (lf 16376365266)) (node (lf 1121531563521933496) (lf 101158828015628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2885902347) (lf 138546787147816) (lf 990902975944425546) (lf 2885902347)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 1098953083654496264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 7248478220) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838659591) (lf 963880284506996808) (lf 5838659591) (lf 5838659591)) (node (lf 17248559289) (lf 1117012562409111592) (lf 17248559289) (lf 17248559289)) (node (lf 136904835915977) (lf 127556168073266) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 134148203937812) (lf 3326247) (lf 3326247))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 9298086853637220974644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 127552475791368) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 127554489237542) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 927831143100301328) (lf 7453376419664914595896) (lf 1409359877)) (node (lf 32439284424723) (lf 7379508363183486566428) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 9150666034429723279432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 5905874956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154239495) (lf 864790095440904244) (lf 3154239495) (lf 3154239495)) (node (lf 12416639157) (lf 900818886352863272) (lf 12416639157) (lf 12416639157)) (node (lf 15101304993) (lf 120952655151116) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 91262283989012) (lf 3293443) (lf 3293443))) (node (node (lf 12349259912) (lf 1117010366271782998) (lf 12349259912) (lf 12349259912)) (node (lf 15369576645) (lf 8855256906177794457646) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 108858027212870) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 101158828195876) (lf 3227955) (lf 3227955))) (node (node (lf 1843361) (lf 8264961079325340647440) (lf 1843361) (lf 1843361)) (node (lf 1495245658788495372) (lf 8265006136212335362102) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 13724918087124272316468) (lf 7231871349203642138632) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3490139) (lf 9002902911963730853926) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 7453376426261984362564) (lf 2617434119)) (node (lf 64324987412517) (lf 8264979100320919928860) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439131) (lf 9150566962934502342742) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 882803388063301644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1224988445433233416) (lf 981891933365026870) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001260109979) (lf 1135007169977434152) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 120952655151124) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 891810587452260372) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 702640709391581200) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 9150593962542034059310) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 120952655151192) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 101162317971492) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 8265042144118633463824) (lf 1368103) (lf 1368103)) (node (lf 13893181585) (lf 8855301948771138011194) (lf 13893181585) (lf 13893181585)) (node (lf 8121147447) (lf 7231952413996934955016) (lf 8121147447) (lf 8121147447)) (node (lf 3244397) (lf 891820483057057834) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134926016521) (lf 100066497314856) (lf 1099005865581510724) (lf 40134926016521)) (node (lf 65424767508503) (lf 7896134290838605381660) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241869853) (lf 107764958093380) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 107758045659148) (lf 2023663) (lf 2023663))) (node (node (lf 82814444134824463330082835) (lf 900827140743299136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564735) (lf 927851479636181032) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 945860936248999974) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 945863679390810132) (lf 3473693) (lf 3473693))) (node (node (lf 270351) (lf 864770297587630096) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 7896071253637961613364) (lf 110514274869385) (lf 110514274869385)) (node (lf 202318730371180) (lf 801715503818178568) (lf 202318730371180) (lf 202318730371180)) (node (lf 3211591) (lf 127556905418788) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174565) (lf 8855419019271705673744) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668972421186) (lf 8265069192104676802624) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710259515480) (lf 909801898767892488) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 3424633) (lf 9002893911361545863218) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 95668450910254) (lf 990889781804892210) (lf 1335429)) (node (lf 16040452239) (lf 6715398554930970476572) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 9150512912042392404040) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 115454224007180) (lf 8389615707) (lf 8389615707))) (node (node (lf 111061010333835) (lf 864786796906020910) (lf 1044956073922625618) (lf 111061010333835)) (node (lf 31339772813353) (lf 810743593928343592) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 12818087948) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 134155988795404) (lf 17249018097) (lf 17249018097))) (node (node (lf 1499287) (lf 1117002671837872200) (lf 1499287) (lf 1499287)) (node (lf 565315) (lf 1135030259721961512) (lf 565315) (lf 565315)) (node (lf 9150666052579048063176) (lf 945863686705791044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162411) (lf 134155988795412) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 6862999522521609830416) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 8265123228703135580212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 74769609555976) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 1044932981225308198) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 909828287046959160) (lf 2483134469)) (node (lf 102816619602099) (lf 8264952078723155656732) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 8265105228598277226574) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 134148203511820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745239183) (lf 981883685752750132) (lf 11745239183) (lf 11745239183)) (node (lf 12953526453) (lf 1008905279020367912) (lf 12953526453) (lf 12953526453)) (node (lf 942183) (lf 15571083276) (lf 942183) (lf 942183)) (node (lf 3457287) (lf 891803990382395412) (lf 3457287) (lf 3457287))) (node (node (lf 1946378259) (lf 1008926174237950042) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 108858899685446) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 828760191729549348) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 7084387473004291375120) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 8265042165009354391606) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 891787497708011528) (lf 16712114419) (lf 16712114419)) (node (lf 3408225) (lf 127554489614374) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134560903) (lf 981874339434151964) (lf 909834882774548548) (lf 10134560903)) (node (lf 64325255864341) (lf 8043645193033766928412) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 9298239994716249522262) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 882806686598234124) (lf 1007735) (lf 1007735))) (node (node (lf 9731956873) (lf 1116992774085738550) (lf 9731956873) (lf 9731956873)) (node (lf 1532085) (lf 1008908577555300392) (lf 1532085) (lf 1532085)) (node (lf 1990851) (lf 105014500835364) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 127555294609428) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 9298276001523035996206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 127558114336860) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 945863679390810148) (lf 3408193) (lf 3408193))) (node (node (lf 30239724199943) (lf 7896134284241535614992) (lf 30239724199943) (lf 30239724199943)) (node (lf 16175079625) (lf 9150485882748046737466) (lf 16175079625) (lf 16175079625)) (node (lf 16712130791) (lf 828737105475076104) (lf 16712130791) (lf 16712130791)) (node (lf 3441009) (lf 7231952437086679138354) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205152082650513412) (lf 107215269134376) (lf 990900775847395398) (lf 9740205152082650513412)) (node (lf 93696104730989123407855638) (lf 9150512887853136592924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 74773166194696) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 909835981346619404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 1117002666804314152) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 105014501408806) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1098986069003108372) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 981863889644093456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 9150449850652492824628) (lf 15638012101) (lf 15638012101)) (node (lf 17248952553) (lf 127552475725832) (lf 17248952553) (lf 17248952553)) (node (lf 3424585) (lf 115455969345572) (lf 3424585) (lf 3424585))) (node (node (lf 10920724715757726105608) (lf 9150666003643397701648) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698602707) (lf 8043744292016778559552) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259286072) (lf 990866690986934280) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 3539321) (lf 8117459203021131530290) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 89619861667856) (lf 1098976173398786098) (lf 1335431)) (node (lf 1433745) (lf 7600842270470639566876) (lf 1433745) (lf 1433745)) (node (lf 48934106488855) (lf 9298122893429356281928) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599019) (lf 134148203380748) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944059559941) (lf 963865988708352046) (lf 120953527566424) (lf 15944059559941)) (node (lf 66524279136297) (lf 927837185984806952) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 105015708942348) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 97859890610196) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159239) (lf 981897979403911246) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 6862999539014284247086) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465800) (lf 127556503724100) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 828753594659684388) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 7896017190651223769104) (lf 6509830161) (lf 6509830161)) (node (lf 7315628107) (lf 9150593965840568942644) (lf 7315628107) (lf 7315628107)) (node (lf 16309182643) (lf 891787497707962376) (lf 16309182643) (lf 16309182643)) (node (lf 3178841) (lf 7453313359374526644262) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 85764591607836) (lf 127555697573944) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 7084369465202851627036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248486510664) (lf 8855419053356566134862) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14020102025499227553884) (lf 909818389160312844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745222791) (lf 1080962877555081268) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 837769590141796392) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 105014500835348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 990883183660941332) (lf 3227913) (lf 3227913))) (node (node (lf 6107127819) (lf 1080987066810892384) (lf 6107127819) (lf 6107127819)) (node (lf 56630687883271) (lf 8855337970971087274030) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408036) (lf 127556905590858) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 945853783786012708) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 8043645186436697161744) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 9150593966940080570422) (lf 13893197967) (lf 13893197967)) (node (lf 16712114357) (lf 74774038790152) (lf 16712114357) (lf 16712114357)) (node (lf 3514795) (lf 127554489778214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 1080953531236483100) (lf 1044950575424880708) (lf 13355835527)) (node (lf 134702591025331) (lf 9298023790048298139676) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 101160975794188) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 878307492936286266) (lf 1204243) (lf 1204243)) (node (lf 1581237) (lf 900825483422728232) (lf 1581237) (lf 1581237)) (node (lf 7852630117) (lf 115455096930340) (lf 7852630117) (lf 7852630117)) (node (lf 3424531) (lf 909828284765110292) (lf 3424531) (lf 3424531))) (node (node (lf 10477894764999764770828) (lf 8264843985735028801552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 40136939708425) (lf 9150404814656219037748) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040714415) (lf 15570141279) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 107759387836452) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952352403462) (lf 9150512881256066826256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131956429406408) (lf 7600959383852160712768) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577880247) (lf 1044942874816839688) (lf 16577880247) (lf 16577880247)) (node (lf 3539313) (lf 828760195219259442) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13490004103) (lf 117660831105064) (lf 127556637261894) (lf 13490004103)) (node (lf 135802102669491) (lf 8855401011470265925660) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 882780300131205128) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 111056580591628) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139004465157) (lf 1008913531800387648) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564847) (lf 1117005965339246632) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 107758515421226) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 945866977925742612) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 1134986279256391696) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 8043681235024925491252) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 747672307484491784) (lf 7986913395) (lf 7986913395)) (node (lf 3440973) (lf 7248478244) (lf 3440973) (lf 3440973))) (node (node (lf 10994520702000933650442) (lf 810733698323644444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 1044956068956569608) (lf 136905775456441) (lf 136905775456441)) (node (lf 3391869) (lf 909824987169898546) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 8117513246216660074546) (lf 155655)) (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 16443482309) (lf 9150593972437638709312) (lf 16443482309) (lf 16443482309)) (node (lf 1153058410315284712) (lf 2416082956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1138699) (lf 131952334995496) (lf 127556905533514) (lf 1138699)) (node (lf 7010591510958326464662) (lf 9150566931048665137180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 127552476405768) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 115455969345548) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182836931262867980292) (lf 1135012670153392192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441222253865320480) (lf 1135024762163740712) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15503777959) (lf 1004410480989077554) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 120952453791764) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 8265069185507607035956) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 891787497707831304) (lf 7986896947) (lf 7986896947)) (node (lf 3408207) (lf 134155988795428) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 837759150552727568) (lf 8117450199120411656248) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 9297942725255005323292) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 8855446071655795523656) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 108856349065228) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973575) (lf 1116988376039227438) (lf 1098999263142969436) (lf 1140973575)) (node (lf 11511056563710617616424) (lf 819754091852234792) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12987084341976450695200) (lf 115461539381260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 15569551380) (lf 3219847) (lf 3219847))) (node (node (lf 101165808402568) (lf 1008923975214694486) (lf 101165808402568) (lf 101165808402568)) (node (lf 6778593349) (lf 8855247898978539700270) (lf 6778593349) (lf 6778593349)) (node (lf 7449960491) (lf 1098986074036666436) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 91266713174052) (lf 3506479) (lf 3506479))) (node (node (lf 15100813469) (lf 9297969740255699828752) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 9150422830154240180278) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867061) (lf 74774038741000) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359067) (lf 882796793678037030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 819744752848519196) (lf 127555697737784) (lf 1543577607)) (node (lf 31339638579221) (lf 9150404801462079504412) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 9298276019115222040654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 101158828195852) (lf 17249050869) (lf 17249050869))) (node (node (lf 9346855575561) (lf 878307492667850806) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824091) (lf 1008906378532012072) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 111057050353684) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 134148203560980) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 1117024659922944112) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 9298122879135705120814) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 127557442461778) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 882806686598234148) (lf 3391803) (lf 3391803))) (node (node (lf 10773348921001831055364) (lf 7600959357463881646096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 7379562422871689527354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1044932979212042248) (lf 2023543) (lf 2023543)) (node (lf 3309923) (lf 882806686598234154) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 98959536488483) (lf 1044956072983101508) (lf 1122313)) (node (lf 31339772796967) (lf 8855337961075482624028) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 9298240000213807661152) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 891820483057057804) (lf 2056439) (lf 2056439))) (node (node (lf 3422740499) (lf 1080966176089964602) (lf 3422740499) (lf 3422740499)) (node (lf 2072757) (lf 1080969471201902632) (lf 2072757) (lf 2072757)) (node (lf 6778560549) (lf 860285396503117862) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 101162317971476) (lf 3326229) (lf 3326229))) (node (node (lf 14832378013) (lf 810727101253877776) (lf 14832378013) (lf 14832378013)) (node (lf 1477229061188648968) (lf 9150422829054728552500) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 202317723713644) (lf 74768132964360) (lf 202317723713644) (lf 202317723713644)) (node (lf 3293509) (lf 108858899480612) (lf 3293509) (lf 3293509))) (node (node (lf 1035923583015338118) (lf 9150548910053085855760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 891787500258377736) (lf 2039929) (lf 2039929)) (node (lf 3252619) (lf 8117450195821876772914) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 127555294920754) (lf 1106053)) (node (lf 11142328850567594819598) (lf 1116978477548240924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283332) (lf 9298276011418640646208) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410315186360) (lf 107756703088652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5033517067) (lf 810743601377476654) (lf 127556905697354) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 127558113525772) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838921751) (lf 1008916278633300040) (lf 5838921751) (lf 5838921751)) (node (lf 2105537) (lf 1135026961187029032) (lf 2105537) (lf 2105537)) (node (lf 136905372803301) (lf 882810542673657912) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375401) (lf 127558113525780) (lf 3375401) (lf 3375401))) (node (node (lf 1564815) (lf 9150368766067990708240) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 8265105214304626065460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 74774038609928) (lf 16846332147) (lf 16846332147)) (node (lf 3539279) (lf 6789203551122010554406) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483101701) (lf 963859940119330832) (lf 891813887195267128) (lf 2483101701)) (node (lf 63225878470707) (lf 7600869292068403839004) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553853078) (lf 9298239987019668127816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 120952453365772) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 878307492533633076) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297269) (lf 927840484519739432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 15569772556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 801731996492808212) (lf 3326211) (lf 3326211))) (node (node (lf 101165808402568) (lf 1117010368419266646) (lf 101165808402568) (lf 101165808402568)) (node (lf 13490495621) (lf 9297978763947629002798) (lf 13490495621) (lf 13490495621)) (node (lf 137454927306954) (lf 990900776048754758) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326259) (lf 108856349114404) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 8855256889685120040976) (lf 15100813457) (lf 15100813457)) (node (lf 1495254456089526284) (lf 8855301946572114755638) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13724936101522781798452) (lf 1044926382142177288) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3539291) (lf 1044946175365038118) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 1044943978355015748) (lf 4765048839)) (node (lf 64324987412501) (lf 7379562406379015110684) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 9298140915524447191126) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 891810587452260364) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784716) (lf 1008906383028650038) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078618) (lf 864793387331960872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 15570821140) (lf 1892515) (lf 1892515)) (node (lf 3293455) (lf 909824986230177812) (lf 3293455) (lf 3293455))) (node (node (lf 14698111115) (lf 6420169578360718196752) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9298167915131978907694) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 15570034776) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 1098979471933243428) (lf 3522875) (lf 3522875))) (node (node (lf 30239724216359) (lf 8855337954478412857360) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079631) (lf 9150449853951027707962) (lf 16175079631) (lf 16175079631)) (node (lf 7986798679) (lf 7305739390291907379208) (lf 7986798679) (lf 7986798679)) (node (lf 3285391) (lf 945863679390810154) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 102265520603176) (lf 1098986069003436100) (lf 9740061023700435124228)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 74773166129160) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 990899676335603724) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 963880277192015912) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 990896932522786854) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490077) (lf 107758045659156) (lf 3490077) (lf 3490077))) (node (node (lf 221207) (lf 900799095143464976) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 8043645206227906461748) (lf 15638012103) (lf 15638012103)) (node (lf 16175194345) (lf 882780298318807048) (lf 16175194345) (lf 16175194345)) (node (lf 3260743) (lf 111057922768932) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470404365078690807826) (lf 8855365002464456196160) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515448) (lf 9002920909869565952008) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3449251) (lf 7453376416366379712562) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 107214463729699) (lf 9003001997752602951730) (lf 1597573)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 9298086864632337252424) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 5905743884) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 878307492130979886) (lf 127557442568274) (lf 15944059559947)) (node (lf 66524279136309) (lf 837765192095219752) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 6375637004) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 134148204101644) (lf 17249018081) (lf 17249018081))) (node (node (lf 1761431) (lf 1135017065582231587) (lf 1761431) (lf 1761431)) (node (lf 581699) (lf 1117024657037197352) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 945863680263340100) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 134148204101652) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 7084360451406527102992) (lf 4362346525) (lf 4362346525)) (node (lf 6241738821) (lf 8855419039062914973748) (lf 6241738821) (lf 6241738821)) (node (lf 16577880243) (lf 801715503818375176) (lf 16577880243) (lf 16577880243)) (node (lf 3293523) (lf 801732000385220646) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 8117513249515194957880) (lf 4630618117)) (node (lf 102816619585683) (lf 8855247889082935050268) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 8855401038958056620110) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672658419804) (lf 801731996492808204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892722831) (lf 981891933230809140) (lf 13892722831) (lf 13892722831)) (node (lf 16711622837) (lf 1080962874132037672) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 7248535564) (lf 942187) (lf 942187)) (node (lf 3490055) (lf 909818389160312852) (lf 3490055) (lf 3490055))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 9150449847353957941294) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194661) (lf 1098987168514957382) (lf 7584194661) (lf 7584194661)) (node (lf 3424567) (lf 882803388063301668) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 9150485880549023481910) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 909801896485928968) (lf 16980549875) (lf 16980549875)) (node (lf 3440993) (lf 1098969576328855590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208302727) (lf 981891931620196380) (lf 8117477227315245695044) (lf 11208302727)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407790235) (lf 9298276023513268551766) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 891813885987192844) (lf 1007727) (lf 1007727))) (node (node (lf 1187983) (lf 1135007172595253302) (lf 1187983) (lf 1187983)) (node (lf 1532061) (lf 1080966172666970152) (lf 1532061) (lf 1532061)) (node (lf 1990819) (lf 107764957872164) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 97863783038996) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 7379400270195359711248) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 7084369478396991160372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 127558113550428) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 107758045659172) (lf 3440961) (lf 3440961))) (node (node (lf 56628003266567) (lf 8043708236831480463376) (lf 56628003266567) (lf 56628003266567)) (node (lf 15101141137) (lf 8265123232001670463546) (lf 15101141137) (lf 15101141137)) (node (lf 16712130775) (lf 9002839845076273135624) (lf 16712130775) (lf 16712130775)) (node (lf 3457393) (lf 7305739413381651562546) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205152083120300038) (lf 109962102112296) (lf 127556637098054) (lf 9740205152083120300038)) (node (lf 93696104730989123407757334) (lf 9298086840443081441308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 122604673466376) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 127556636950540) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 981890282822516800) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 1135017065582231592) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 1098983323579875366) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 909835981346619412) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 1008885487810969616) (lf 1319067) (lf 1319067)) (node (lf 13490495625) (lf 9298023803242437673012) (lf 13490495625) (lf 13490495625)) (node (lf 1974505) (lf 74774038544392) (lf 1974505) (lf 1974505)) (node (lf 3457353) (lf 1098993765584617508) (lf 3457353) (lf 3457353))) (node (node (lf 1333096278779019300) (lf 9298239956233342550032) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710125068344) (lf 127552476348424) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 3187075) (lf 1044943977147056178) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 783715955024183312) (lf 7305793459875714990136) (lf 1597575)) (node (lf 1974447) (lf 7895990175650529263644) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 8265123239698251857992) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 91262015537164) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946296333) (lf 963877534318641198) (lf 15570141272) (lf 1946296333)) (node (lf 35737953542185) (lf 1008901980485435432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 107764957872140) (lf 1843297) (lf 1843297)) (node (lf 9482761497348356702400) (lf 101158828146708) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14429642887) (lf 1080977171206242382) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7084360467899201519662) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 127556502937668) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 882796790993436708) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 8043591143241168617488) (lf 6510092321) (lf 6510092321)) (node (lf 6241738765) (lf 9298167918430513791028) (lf 6241738765) (lf 6241738765)) (node (lf 9224480056519836713138) (lf 909801896485879816) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211609) (lf 1044936279760240678) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221568645) (lf 89620666974236) (lf 101162318233656) (lf 13221568645)) (node (lf 8929061900174174208146) (lf 7379517370382741323804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297288) (lf 9150566958536455831630) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 14020088513050675347548) (lf 990883183660941324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 13892706439) (lf 1135006073083625524) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 864791188308672552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 97862910623764) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 127554489204756) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 1117015863829921888) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 111057922941002) (lf 1957999) (lf 1957999)) (node (lf 3178809) (lf 97862440861732) (lf 3178809) (lf 3178809))) (node (node (lf 1466531) (lf 8265006115321614434320) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 9298167919530025418806) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 1098953083654062088) (lf 16980549861) (lf 16980549861)) (node (lf 3539297) (lf 1099005863568244774) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 1116982328255512604) (lf 945863681135755332) (lf 11208417415)) (node (lf 16443154611) (lf 7600959364060951412764) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 9150666044325327929434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 990893079265738764) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 927843788759089210) (lf 1543675923) (lf 1543675923)) (node (lf 12953493661) (lf 927847081589604392) (lf 12953493661) (lf 12953493661)) (node (lf 7315693637) (lf 120952655151140) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 945857082320945172) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 8855139796094808195088) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964745) (lf 9297978767246163886132) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 15571083372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 1098986069003108388) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 9298086833846011674640) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159128375440) (lf 7896107289032050409536) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577781975) (lf 882780301003620360) (lf 16577781975) (lf 16577781975)) (node (lf 3178869) (lf 7305793456577180106802) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9731907717) (lf 119857706909736) (lf 1099005865715728454) (lf 9731907717)) (node (lf 101717107859607) (lf 9150548916650155622428) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 891787499385962504) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 990902974870536204) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182836931262867980292) (lf 1080969474624847936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581121) (lf 1135020364117164072) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 15570821162) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 127556905418772) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 6641611572038928285712) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 8265042163909842763828) (lf 6107553867) (lf 6107553867)) (node (lf 8255348851) (lf 74769609424904) (lf 8255348851) (lf 8255348851)) (node (lf 3457357) (lf 134148203937828) (lf 3457357) (lf 3457357))) (node (node (lf 10994736881380318601250) (lf 819740897712603164) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 8855419045659984740416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 990866692060708872) (lf 141303956283625) (lf 141303956283625)) (node (lf 3416479) (lf 8117477217419641045042) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p32624 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc0b087fd0c2e18ec3d9880b0e8a093c161439587720e52161c2f105850b1617882c4888b1244222442189261082212c4930849108e2498422876f12541db43f386360fca252c48f0949128624784a08947123c2515181833e4602863c499218d458e24b9162a2bf06f48af514b8936452a892c5072249467e0ce9130a1571a2c855408f8a52023a891c3212245449e2ce9126a1c7138487150f7834e43da86cc1bf21b143ee17890faa1df0c5c877510589324412859c4832165086617e8218878f12741e34459893211621cac32107290e3e190838e871b0c841c6428985f60a22146c2fb05190a3e17d828e859f0be416741e9837a07a20f2c1bd03c907ae0de81ea847306fc11c423d837e08f21ffc32307fd078e0de81e286ab0c7c1aa4431893610c2217c49b085d10b624d842c850f0bec143428b85f60a2a120c1bf048108ee0df823a847f06fc11f4357863e0d5a1a9c31f06a50d3e18f834e86a30c7c1a8439186420e421c9c321072510a624d84288857126c21544af892e12ba230c49908c1117624c845c88b7126422d445f8932117a8c3c31f230d460e1599182a1a7126c86950f1837e43c2870c2fb21c143160de90c4a33b40d40f484fd06f5466e237847517322e7424c9162a333045409446f58dea05d28cbc03b065546560729140a32713a428b919189961712388c7ef0e21463e08b916b02511cde3f78736a31b16b419587670fc5462e37287e28c13141427e8608a313015c031837a842f19d410b8190a30f018c2838356a30b02f405c802686570c54195518385f6176408a828aa303123c34584a4a2ff12142574349822e0d228bec19722f704dc0b040b3829e02cc0c8517983321efc0b086f18ebe1bc2254c48f095145de2a7854d09b145d617d8115050d45ce3db87ed8fde1fb28b8c4fd0a2d45be33086670c99450618a803b020a4504195516d86460c7420743498936177c1a4842ea2d7126c81a915f0bbe10ba8b4c1ad0255459e1bd83b906ad459624b81ad0d2212ba8b1c1ad095d1c7e3a8871ea2c345748afc05703d1457628285010ce908c60dd8230a2b7068409350f98d1e43e2360c7b10d811dae0de84fd03c91c863b58720a2b302a410746b189e6161c13884bd03b61ac43e451578cf2169c31d51518112149405091511d2145562ad855709b1454e20b843c9d2306e404482029d070dec1df83569cff418c1ae90769ce72e845cc913b174939be73f8e731cde0e647484e739cfe3a0c1cb8e729d070e7473fce831cfe0e8c7345151a17e1b128a7c6670cbe183a8a6c67b0c75452e08b842ca2930e7c1cd9068a28f05dc0c08128811f06e404782028ecf1ec43b3514582ee0604097514381ca00e412b90d5219b433408246e58f621b928a0c7690dcf1d44373513f87460e946bb513d8992132c31650358a0e40d289dc67b0c2a14e423591398c7a44de2b491358ffa1ffc3e951338cfe0c12898c48f0d0e129a897c4e10a4a06e404490e3040242fc37e512d8b06038c08282310e561b7a895d1130d1a19d2894c5fd0c0a19d2395c7f70e5541be83781f303e23c7a837cf9b03de3d1a098c13109ca138483741319eba13747af412d825a05e4098512781ee0ffa13ac2f304e942ae17790aaa24b09e481a5123828e050c1c751218ea6447e4058720a23b123c253815f22371ed488cc7ff0dd5445e08b812ea1ff173487f51158ad61dac3c251138c3a186c26c41e7837a079a81ac1bd206944462968391071a008c31184d8a21f13a43018516a21b05c4067510b8272111a884c5470ad5441e2a381cf041d441631183fb08b9440e247819f2156129c880c75b0f771ef43dd50ff85e6073c2a3820f02e609da87ec11503560ac409750fb8c3204fc16150f98a9a19d287bc497090e12ba87ac49905f218ac33a50f38a1a181a878c59d01ee08f2877c4f5009e0d12876c1ef038e01cc875c6ff0d771fe435d50e986f2021281fd03d09d6397672e903e8c23188433a460d8c22198430650e78d1e193272ece5d2049439631a85ae838b06d40e250e3836a00d40e550dd834204aa3e6c7e70f991c5686e87149cbb0e9c72e50e18bc6048414550df81b2021286ec7f70ec1436e0728104a1b3166c315823ea1af039408350d589ca095c0e550d38bc6048421650d18636160407283f2a19f041c866c7030dc71f3c37150cb82ea1ea43ff86f48bf317e42ff8674a19317d4399880b0fd1431e30f845ca18b13f413f805f03d1430e2758f8486670c741b483b9066613041c8470d893a15741e346b18d621c323b8c7b10ee1430632e856b10121dae40587d08d471a8c3b5477f8fb21dfa85fc7f70e291e5608b81908d571aac3ca476d863a0cca353c6a70ed942f6017802b005a381a85dc4eb063a0dd419947178aee1462385c70b0ff21c5a384c7f70e111cb639687198fce1c6285cc0d3216f1ee436bc7d90dad047e08d811f004d42d60898111004d42ce30f814708b942c605480d0a06b018c0f44bb18e8a202c3fd430785de0c1a565cbb105420a4c14f8aca976340d45d8829515d140d614b82a3157d40868589035074e4082858c3a1073640aa0e3c1b5038d42be02d805f032142b685690af005600bc70350afa15a35ec01a8d66a15b00b401980391ad13a267448e8d074a4272744c3a707463a22855c19f0609) (ReplayFast.packedGroup 6 0x58c37680ce974b16dc3264b758fba2e748f08b75033e2e94238919ca3ef11d48ce51f5827e111a8e1d1c3025147ce0bd8189025147c608a828ca3df015c0f351ed8dde1cea886d1a5094d269688681628fbb1f7434d89a4a3d713f40f351e997320c1a8f3c67f060d47960a3845ea3c715141da51e1861e26928eec06d01a1475e2838354974304e42378b5d8c2a111a3eec9a50fba2e748eb830f0d3d2ae63ac87cf0acd1f7655c8ba1134a19dc348869d23ba2dd45d285390ace1f743ae830305220a645ae8115034e04aa8efc751100947765ba8ba50a7228e423b91d90eaa1d643e487cf23a547260cc91c8a3b706840b441a3834605a22b6c1510c56117a2b3c56d0ca6159a8ecc19723a9475e8eb8b83833211cc5c151d785d228e28eac689060d474e31e91d18cae15a28e7c0ab060e472e0688b998db21d6a4d2c9a505d228e45cc8b9d08e6472a8e6c68b060d472e51c8b99173a06645c189a4a393467c88d8162a38f1b7c0824b8397064676345919ca38b04b48e1c1150575470605583b4a3471f3c2b5513982c6446c2534b99835a12bc24289a497171d743ee4b8385c62dd2594c1af0ff126965d289a5165211c45ce4b29934a118c5948b67834e12ba4d2cb2917062ae45c58b75174a19fc16b8b67134a468c5ce49a5974a185c33f81a122722694036819b060e1d6c3aa86d90ea21f2431e8b99095d44e689c8ba4973311f45cc813f088e0e8406951b7a2fe0212896c48702d12e2e1708b29974a28e48968a3917062e9455c8b2916ea19fc0cb83070eb61d643dd86d90f9e129c5ce91b71716269404f80d2a36f01b48db89a497170f6c1e88ba1171646fe2a2856aa37b1eec3ed4b2995722e9451c8b83044226940ca8b28a3771b6c3d74b2980da086c1118b29174202a433d910922b203428dcc7850da146de112821d1742442459451b58a96083a8d9c4fd22bd46c606891590ad546be0b180d30ddb1b5c37651ad8d561d928d5c2d1047d46a630a8444a2730f6c1e88ba1171619ec29c85452271469e0c4812ea34b18f48b3c7c90f6939ce8cf8b93a16e03425c1cb83174a2e4c5ba9167034239cc5ce8471174a19fc8d1c19f233946868cd8304a2cf2e4c5ba916717054676183919b8eb61eec253518f8e3e1bca8b3cba5147244b433f8197060e1d6c3dd9167094e2e728c6c6fb0f652e4e1708b92a2ff014c02a8190a1f31ab436e4e73895e0f241ea847d1ce52e4e87c81ab174a2e0c51c9167173a19f40cc812d091e020c4d2812b0216045408b8b5d17260bcc2e8917ea17342e48cf517f85a2086c1118b6716522e8409b86170152151c8b5c1750f81459e1e483d507ae2e2c5d089a50156151404f85390cf606548b0c0cf0ad2456636d87dca293138c8c6511188c6104a885c1a1025143e65c1830916ea0a445d2867f06061d6c36c82bb21f2450c0338083134a066c8858b9d08e219fc87b9110a28706848cc50f997062dd45d28a39225a43e2899c347085d44b6231919aa1f30a445d2867f21f206b4888511d8c2a1f5a87cc291174a19fc87c91118ffa2e72885c3c91716440e05580d0a1ff1f3c2b450f9895e11e41e483d51ce72e2c5d085451ce51d3e3a787bea1e703dc2ce823ea1db1f2432050e58c76137431e421785fa085a86ac32122cd42c60de919c902706f48c746b1836e1ac2408c1bd22c106ee0dd912c901f066488e480d853a43fa405c02f21d920260de916a8fff137487247fd85de440a3fcc49722fd02ce24c80b28fef0e848a447ef8c3a43e23f3c2f522b11f8617791328fb306d48a147d78922442a3dec03921a91ec619091108f5b175487941c3836a070a106c2f5041907fe0dc81fe840706e4101420583720812100c1b904011d7e0cd90b0894f123c253433f862e0cfa1a2c317068909de179827683b706dc0ed41d9836e07620eec1b703b9083e17a820e839306d40e441fd837207f20e5c1b5039508ce0dd8232860b0bbc182430385de0c0a180c2ef06010fc618d83f086830c5c1a04343862e0d0a1f6c31b07d90fbe18d83ee8887124422144478922111a1dac49507691ade3af86b68ebb1d7c3ae474f8ebe1d3a39ec75f0e791ca63af87288db71d7c36d41758f7a05d2028c7bd00a11bbe3de86ee8f031ef43c0478d8f7a1e323a8c7bd0f591b663de86d8801b1d4400647078ea21c1a361c7510d851cbe3a8872e81631ec405846ad8f621ab23d1c7b10f451b363d886cc8f2f1ec43cb46af8fb21aba3e7c7d90fad1e2e3ec878a8eef1f643bb47258fb21c92389c7d90e2503b63f780ec8e631fbc398479b8fde1e6a3bac7ef0ee91f263ff87fc8f531ffc3d4477b8ffe1dea3a3c7ff0e8d1bee40586fa8d6b202c35a47a790161e9a3c2c80b0f091d1640587448e67202c39947c78f9e1f823d0c7cf0f411d0e3e787428d931f9c364479f8ff21e7a3a0c7f90e811bde3fb86f68d431fdc35047918fee1e4232ec80f0cb91f16409865c8f87203432e47c19022197237dc8090cb912f63e284bc8df31f0c25e46f78f8212f2379c7c909791b763e384bc82eb1be40ba46cf8dee05d235bc6fb02e91ad6379817481db1b7407640b18d9e02c2028c6b700a11ace35980508d5f1ad4028400d8d5e0032356c6ad00191aa6354800c8d4b1a9400646a18d420032375c199091e129c3da87ff0dd6)) (q (ReplayFast.packedGroup 6 0x9e411e532d8f321b9c08250cda19a438a218c5e308614cae26084bf07720d4c975c0190721327601a802f1add326e25981ca992b139c01e81ca9923325464f84e7007a327464d8c9101c6092c9755329832e496a3fac75d0fe94c9634285f11a971fd43ae830499731a141824c9d992a08a464c8c9d09ce13949888d27048609746878cc103da00e465c90cd2599329e26584c30a3532766488c9d194e327a65cc0dd1a95329e64c803d03da09440e487050dca4bd49924c9d993e324464c803d25ea06dc6538c9d265632e412b93290f794cae17c82fb0b26097411d532981ca4332993c2250a31458629c9160a64b436c653532385fa0bdc1134cff8a4a33fa6a5c0e505f20bec97a82410b26352a990c08919f54c7e35187610655463e294918f011d4c7604d86a0a6370bec17b82baa63313442e253178496330298ac5330ded4c4e01e920b03914c4617c82fb1a4e4ba4681530f807a482c0e3530d805e4bf2985c04b0e0a1b0403a5309801e1db2983c4c90721326664c92d925bd4c161a284b507e14c0e355876ea6031a2c23287fca5ff12540578174a5fb01d497dc6bb0dfe071a97cc4e51ac14bc63568704997b144c3034c99993232f2675d25702c1339e2bb83dc99ab01641aa4c9999ce33ac64c824319aa33c601c90cc99d7335401c8c990486072c26d84e719d633c497892dea5ef13b4676c03f06ee1db2673c0e501c633b467392f585f20bec979c0f70b3a0902978c37525df00fc3b652ed820a462c2d652e98b2608ea971c5251d214a8e1b0832a8ccb1994337860e99ef00f49514cf589f60d52674c58b01d60fc264cc2f905f6335464c8ce7047643c42c98ced197a1f6467b4c9999d2335464c8cf7049a32f4677c0390375326664c8cf5074e0ea4675840719dd4b863728104a5bb4b8415d52db807e42ea674cce919aa4b8c96d84e525b94b6e65e92e919aa00e496d92eb820a1b8c38181caa5d30be417d80dd01c608e467352e789ca160c3f2c5ad0fca1c1c0e552e58aee089a971c18b02fa04aa674d2db05f60bdc3ee82bb19d20a6c14e8aaaa5c319943378606a5b74b6c6738cbd0496335296dc2f905f64b6a96fc18b02fa04a296eccf10c0633da96dc23b0b2632f467b825719a94b6617d82fd25af015c0f152d58a8e15a2969c2f10c2e1bea968c68923c3066c8f0523b8b3648ea967c6170c794b3601c81c2a597027c0ca8162a59306b408b84af258f198421752c58b9610dc2f6523d815e48f2777c3a71ddd4b0e08b812882d71eec3a884a702d6111a912c4670c2a19f40cc927524494b0601781f309ca094c03a90eb03914afe0a8862b08b94af634685b90c1549de33e9276a5771a5c30552b9890e01fe34b8b6680f701fc03d8026a56f2e6418252b5826e185c16152b38bc20a3a958c67d08ce129a957c68b25554ab60ce9254a557067425452a98ba2043c13b52a788ea058a952c7370e912dd623b8b74a547139c1955167a2ce190262bc5450ad131362e682769847313462b84351846119c6184c5794c211d460e4c4d887210cc626846718ad10c60908430a5431854886508d8b9617c282bce6f0fee415c1d3908c81e303d40788190a53f4224746839b20c92a26238847308ca2a2294ec3f508513a267449060a5370de428e5271821e49c2162c2c50e8e1d528e6c19f23994a6630c91f4a4cf11dc29c867b03324894933910ca45b065433d809f2459147628e84bf0a3d26960ca86d90dde269294ac09f25294a5e0559295832a4894949d0b7019d4a4608785d102ea1cec13a46cf8d9e033a947c3f508594a1e943814b04714a1e878928704754a360cc9224a517185431e528988e211dc54652878b361172942c78b0f714a0e14385dd047d4a060a08168a4ff08ac87d527d84560b0a93dc121085d49e608b842ea4ef129493ad1670c751cf639e87c4a21b19f4886527386460c8422d52718ba209d290ad2150f1149be35b878ea4db052c0c8526ba3720342934ca3902c52dd609b861716ea058a933c7b90cae43fa375c4750dd5499608b9132a4c71b9438e526187ea434a09ac0fb0269497e3cd87b6a4bb1ea43da525b860e49660b192578dde1d6a92ac0ab019d482e905832aa45b14e4916521f826e487a929c1410286009a928c57921ed493e036856722b2034a367c6d70d9d49363d48786a4971a74257524980da46c2923d221233d49161bf92438f0a0ed2920c5db0ce948fe1bf923d8a960ed291dc5970ce908362a5820ca4731d6c3dd84a8a46f0fd422e8667085948d60d69233822a04aa918c6a10dfa072a917c6910ff148b6054854722c148ae09b8162a3fb06548fe9224a45302a406752278cda0862912c475244719f425352218f721f3c884521f8c2e0b123cac49b0f29487633f921b860e18f490cc7c90ea9485e3bb87b8a42b1e6c2115213833e4672908c3f52295483e34391a5233d477e34491dea41b05c48f0520b8e0e1da2904d0b70951481e30c837f088d481605783b6a3ef065c8fb52038c56118209ac13502c148061fa8460a3ff17440878422a3fb04dc23a81990f6a446404f8162a3f7045414551c18a8a47028fcc0a923c30c1c5cc80cea3bf47645cecb8b0ad12e0e29c867b08ee04e430a837f0c7a477c2234b758c7a28e637888068fbb2dd41748b750fba2e745c18a388ddb) (ReplayFast.packedGroup 6 0x36de06c83de9b6b067c3458305220246026cfd26f076936663c683b49b2b02ac0ce920901a1362e02784f50685322e2c08c8b21ad1aa635586a89b0f45cc2fa4d7f89a20ffa6bec2bd05d5357e2c9823e9a43194c2534cb5820a322e8c585ae98f70b5c11f420d815e083263cc1990f3f1cbc253476388761e7c3b1418d831a089424e849707be05fc1bb8d21196a0e9c6af418d892e127463c83e282ff06340bf812898f3063424b817f093a0f7463bc083025131ce3448545033631c638c83048f871a1c8cf872fa37a15aa396c68906051c668d187588df3067c345861508ce1f84359d2190c75184697d80788b9f10dc21c8b008b930c8c893457580b20d42244c69109122d9a28fc477013e065433d920d24b512c6258832a878b19fc30a921a861b093c87d430b80c6475a0f5c6950c1d074e347861081d3074c01f8d7b0a3e03a40f582551b32323c12180e518f231ec2c0801300220f9c20685751b3e0e441c9844108a21204227847f07e61e6438f830b2666369a185c23905d609f413d830b061a06441e286748aeb00fc1d08da683d700fc6bd80e50b0200a46d18da5265a0fc42ba841709f636720e9c51f0fb2074a0ecc04f03b1074e2e4851f09ca1604197803f0052003c0e98c8f03961bf43c883f1082a362c20b8d8719ea36320e9c51f09ca160401f802903a6360c12981cb0e061f1c0f585ac83a7004401f80e90b92147c1978331002a004c18e8c7718e6173c26c859b03a5173e27285810636132c2e783931b12096c27884cb036a08fc15e918f1afd173e2c0844107e61e6438f85ce8b93147c27281b501d216041978331007e00a40098011063603ac0728d810b921bf40e5824304a6360c3598391072643646c7872d099613c499a87190df214946bf472d98ee31cc6c685190a36154489446b39b120e846c746af89fa4cc22e4c011007e03a407280eb1b02147c00990bf0f2217241298d831b1e4cd426586af07260e846c446af8b020cbc01f800f08820fb420a83551b0e105c6c545c98b021394014803f01ca072c38187c70b5a17240f58d828b93004c01f80e501d6360485f85c90b9f4cd46c745c9807e1604272802903961c0c3e385ad065e0cc426585ce83d717ac6c540e98a3e16041978331007e00a400985210992134407480eb01ca36046bd84e503d61bf438190bf0f8e17242d685cf8bce146c6c645c9848608fc15e8e911afd07ae2728c7718e6134426481cb0486094c11f8d830592074e6c6851b0a3215c489440e98a3e03a426885210b020cbc01f80290026003c18d81eb1af636240da84e50116172437e81cb0486323c129823f047a360c15e82791afe35f474881c7231e1c740e986ac8b931324290831b0f221bdc35083f1082a0cf499d41eb8a3e13242c0802903d6093c2e4932d0ae917263ec851e83d71f6401f81eb1b4d15d6197803f001e0fc46458da283d700fc0f58575036a36522bac4dd0a42160418d85c90aea1bda2e4c1eb007e1bf43de8d948aeb07ac01480e909921604197803f001e0c6c3c883f1082a0d542ba86a1067a0e846f14575811636da0f5c02909ba14842c0831b037207ac0ebc1d70ded07ae04481b90052137426885210b020cbc01f8013001e1bf43de8d970e5a3a4415e823f048617220ebc089037242fc74881d7040103a62908581065e0cc401f80290026003c18d857503d608a40748d7b1b4e365407284dd037202243968e91040217240eb86f68b9300fc6bd8029238d075e18d87910d420fcc1f8810d015a075c19e90fb0e8e1aca074c1eb0452003c0098029007e0cc419785750a42160418d81b509ca173c0e580e501d21bf43818c7518e2363c6bf90bf0dee1f1c8978e910b5e16b42a486170cf217243e18747058507ae01f81eb0b9e03ac0728d808b9f13940078013005200fc198832f0aea16040e587030f8e16b42d78679036a148418d86fd0dee1e4426483f307e2124420a861506aa1cbc2e78db5082e36e22e7c5cf036a022489786a105ea152408680ad03ae0cf4357865c8e5f36f46f38089067a1a820f5c00f002600a401f8331065e15d426485210b020c6c6bd8da71b2a365c07284dd037202243968201040e368c64583f10f321aac397800d097a08c40eb826503d6364a645c415082e322a396c4c90a420c6c38e87190f2e1ab437c83f1082a0cf4645423384661cb497145758aea323e647824d049e35ea647cd8104ae365a2bac24309a213242c0831b047e08f415e82f90aea35ec6d38d9501ca09540dc808925c6366438e82790f2e1ab46c983f1009e1054645c3551b3915d6296852b0992095c1298c771b064d1c6c6451f865e0cc401f8013002236446d48c8f19164d146f78e051b7e1bf48718243049609447018dcb1bae147c2ba84c90a5614b49a345759916323c1c883930aa24364894851b099613e411f857521e936fe01f8d9101ca36a470293451bde004c00890bf0f224d24121824b1b964d2c1c9844107e615ec6df534b89a236fa9a4c03f005236440728da9219a38129a3d1290a354d1601f93438742381228fc5190a3e132c27b823f059244a26dfc23f057a36fa9a0c4fb06a536fe9718dbea67f433c871533d8f221b7a99dc3551b0d4ce630f8458a66f433c0e5533584b608fc15e92e31afd4cce15e92e31b294cc613c81e8a65f))) (q (q (ReplayFast.packedGroup 6 0x50960c08189012a42d2a11c52b07760e3289cd36702de0b0a82dc47f0c99415e0a391da9cdf067489c47f79cde415c3fb83a9074a416a903d079240d36666cc875aa273027c23991388eef11dc3bb538f8fea4e3a218d0f30861508602781daa83f11e4925541d8a724b3a8f2c47d23c919ce3428672968302ac0548b40a83718545e4541988ce2952a0bc19f095150563e48636a3431a2c8d040cb8196129a6c3c6830b9610d46c3541188f619329c8c67909265042810d0f308152e963348663174919ce33c8c088ca300d432846718ce619c4336828f03224e44339867101de4082a09cf0f1f02092c80954118b96169c96987e92589503e8238e61074e40a2a06c6890609485e6af90f3081d0d9690b8364a81713fc1ab540987363bca950c5392541501e1fe8460a80b14e488654039d52093c7a254018b2608f29ffc6830d0a30129fec24d1dad4e4e3429392a10f0e84843500fa01e3dea9a7c4ff069d250652e8469180524562c9934e922349c41158bca921b245448893fd086a243248ac91512814ff621c8910a7f71a143448c2c9d073a0c27f837aa7f310cc53f4915925e10cc48a4911925210dc48853f7887210d45ef53f598a64aa45df53f38b7e4cea92bc19727c6495c0ae53f18a560e429f7c00f0022030a9f6c0f3058e08e29f5c22b24e14f66589843316091026191831d08114d3e9ec840ea54f06fc47b939911b54636247918d269d2f5e30a8bd6a23711d488d92a6a7d3092c80c53dd89024f7265ec6630cda32f29f3d2290f1a1d6a9f2c4f70a314f8e0cb83048abf132c268855ea7c34b4c3a9411d85160a2408e81e6a70f1a042d38539270e17ba9a6c55926994f7e2d0840ea7bb0fec9b053db86460c7c21453d9837e0c8c2ce84d89e17093c79f4eef86ae01841474e178c3204fc222465189c2071a1fbc3f7229517de7858eef1c2d17ce2fb86510be54f5e1fb8428a337067c345847123360a7c3f053d38cfa4f4a9eac19912a946860cf91a0a7a711c425053d1875239b2942d28524514f3e90393cda49a48a290ac0af021e485251cc615027218ec51c8160a42b0cdc2e89214a797120c8f253c98d0612a29e3c0210036030a9e2c23521c14f0e090828ea783043c210539d8cc619b43035179a2f2129a88dd11b09494d563418b169b534d549ce93c11f0d323e6478da8a783093c12b8f428e7b0bcc2e8873d25514efe0bb845ca42b48541db53bd88ea36d29ddc6bb0d49468623991a08fd71f243f553b98d0e12a29dbc68709414e769aa8ea6a6af4d5c9ce53b58e6e09da73fce7f1bed43b65c18b7c8b870cb42e184ee8c2300bc308502181e606423bbd0ed0ea90d9e3bb83669cb340847318e55073239626f5ce011bd60e846ba53b381ca425a9d8c1210519032e85b80ca83b313d40ec50c9a1924aa29d7d08f1d260e6c83553ad9d5e0934761500f9e12092c80753ab81e64e429d4c1970fc14e9e84f8e8b074e418a83cc7a90ea937266c7824b1b9137e609c92692515379e83c8df91bce0d6c6ef5079a0f241441af9064a0f30d741b09078991f323c6c8824b1b951bae33e86eaa74b0a745d753a395ce0a6c56453a180be07a29cfc24f1d354e767b48ea3049e3ce29cdd0f3051d3dbe7ae8e3307363dba9bfc68326fd4e660a882cea72f018c0f3538b80be4e2a9cac3a31c4936a66478da8a7270c143fa85f4a70b19a43319384a7230b1c11f538f8cf2169c2f8538d849e3c6a9c5c27f03d148e60cf9238a42f485c25447778eee1fc29c4c33708454e1e87f87f0a4731a2c91c90aaa70b1214326518d8c3246329c1c48707c54e0607883fea6ff10e46c3cd8709514df61b9805926814dee8b984a8a6f31fb43ea4f53a1fe1ee2714ce291ea60e847124e29874e0e64714537781de08f29bac05906a54dce0a080f8a5f700bc97d533f806a4cfa866c03521994a462499290a243066c89052a188ce4a82953c199254d4b661569232a3f3066c8fc4811a5b220420ddc24f03754d4e0799352a69f06649a7534b833a4d2a97fc035038d074e17c81d2a47f0bd497f5229815e48fa903c13f240d479e0cd9228a33b06748ce510785ea441a64ec03d1939445e0cb91e6a16706b488b47bd836a1ef224cc49921654dc6044936f8a4a08029b6c4e325454dae2248392a4f7178c93d536989ee13e433a536389024d8a9b3c5cd04e94d962539285076d4d8e1fa9360a2cf1a1c29c916725194d860a3845ca6bf01841a8535d830205e40b4535b89fe0d4a9acc05d0321448618091210fcd4d5e9ab824d04963bea9abcecd04ae3fe29aad3552036095c76a5355849a092c78a52fb83de4bec03750afa2ba42bc0f45353830e06149a8d23b047d4d3e23484a4a11b10d4846534d8aaa13629a5c0a92526467a3fec68b0ff94d260558545076d492e0d8924aa68b024c2288392a677198c334864c81671a34303407b835202cc03d926d893249b299ac465233d4cce2de860ca5fb15143e1526f833a4ac292dc19724554236341908ca437160c118520d882e33a212ec25d04794826158812aa3af16441ff51c78b2617128d1c039219e07228c7c4030c0d462e2378a7aa3030c2415d51278ee21c1286cc2790575435e37290daa1730ffc2074e918d761b826f1c039020936fe02492fc9b7b067485c4db9847a0b3a405c0491015) (ReplayFast.packedGroup 6 0x348c2928c9f2642335c07f824321c61bf485f82030e021f3438187430e56326489782090416138401a82e7036e31b417682fb05ee097c1308d031982343c15f82c101c607b413382310972161c350804d04de05648d1426f82ea1d6c3e0826f1766475429e426f8cfe19e415440ff81fe4c4466b8cfb193e348c97190bf0dfa4c5c87140ffa622335c64f8035262e4c4466b8c9905f603fc693826f1a1e07b41338aa684df4c6c3018d1c81ff4c4466080e31922335c6368c9905f20bb417b85a109ca160c3de86fd0e0a1c0c38090bf0e561b943e387cd046209c413780ff02aa05640ab82eb19f6348c31782c10a4a4dc4a4d85a904160824340916aa623335c17c82fb1a064c449798d150fb23302a88c2f905f64bcc68a80e51981543e1dc937caa1b0ee41c852158a964852a85c1b901121a8287cc1b721f144e62c083f28fd30a5c11585cd0c2e19e42d391390fd217ba89cc7330e8a44e28e8d1d10c7154262eb8428aa0f16ec2da84d8829f0bf42ad86748297053c0a5550581220e42a81c117221549a6934863aaa0318ec90c8cb88b2353d426c838508bd163e2c7859126c153fe403875d060d53f62eb9132a9f71fd42f754f98572089a0a5c14b004d176e15b812c823f0fd42ed929d0856199c2ef8181023e13641c58460a9ef060c230520382a2480aa7ac6230c4e1362a79cc51044a278a981d303068146b627191aca9e314e469254ef892a1244249848f18920d1c61d54ed8d2a529aa75c03f06da51e28d6c32b235a539aa74c58107d9539e2c0849109260fb2a72d4d729c71e6438387bca9c31aaca6b54df8926123c21d94d729bb1e443ce54dba606535aa6cc7a10875535e248849301ca0fbaa6ac5d7229504ee0258340811b42fc046820302761a8292fd3b924be108aa69c69722c504260578108a9a30bec2ec8674a99b018ca6654cf8a1e142c26c54c5a98a095c1268ecaa99b141c1a954cb8bbe10baa64c32307f24612a63cc8f06be4d5aa62cea1049e3cdaa61d23b047553066b480e91b411f9627287e4a97f16642ca8674a97b13f40f447eb8fd6455a2c6c58f0b1a19d2a5dc621059d47760cd91dca36b02bc8da54b9a2321d5418054b78baa174c26c54b588fa458a95bc19b256d52ce9bc9482a96304540d682b3025552be2f1927902424e5c15693b0a95b0adc28e54ab856647c2a53c5d70c0d4ade95b80d0a5571434a53508d8d0e4aaa6a5c6830542352c84654a9870e0f1aa53c51122255296346864c8e431a0405491090e42441aa51c1b10572528608b812aa93f19642b5549d9c0e093c710539fa73e3caaa4dd4410a7916ce2d980b280f3175c217407780f2000403b52498a8e02a49245499869e4d3ca4bc5030ce952568a38168a9271a5c2575491837a0862a47c015003a0212a46c19b28bd489e913828ea3af104c8eb840a80bb01741a8548b8a8e520aa44c19b060d521e2a3947b258952162a3820f0e42520e340856aa713043c9c441098a9648f4084820ea3d34adc06740c9833647a406454818a8a517a9c4c5cb086e4e22a3fc545020551f69af8128a8f74de42b55427837e044408a9426a8f3016404254778a5a0e32a1ec65f0cce182a9cdc68128790486090927b21a64e5c9cd52f18b7202ca5cec50f0a16444a106c20d247a04263c6872682071a245ce8302800b0424002810286e713ec1b98518838706d40f7804925e2070a63cc68718f1158e1bf85450cf614e423586150ac61f6c3a8878d088e519e0b883b4a8a303940718fe2a86f1a1c33e8c0ca7ff2c542378a0aa54700b495153dd89ce5142339c6830ce54f5e34093fe8bb7176c9eb47f9835a1fe2902c54b24094db6018936ca7b3188c9ee53cb8c3e4f2a1fbc5db07ed4ec62f193b0a72f141c9cb4d9f892a367a741d4371d052edea338bb7053a0a945d4535b8b9e4f625dbcbb705322f9a1dfc3bf26b551d67bd81ed1f6913de27b84eb0a3151ce0fc87110ead51c6295838ca8df01649ad546d868e49eaa26c057289951ae0c0845ca8bb024c22a815283bb013c0ee4bbda8ba0a641528bbc9f7337f47c081ef1f7151a605791068a0314040f2546795ba2bd414d8ac097172e2ca064f538d0e3d4c253546595ba1ff45784dd59baa3d34a328da69bab3754a3281ed1b6137566ea81ef1f4151960f981f11e4d518e07190cca8c33ef47c281ef1c01517e5c591d4a8bb301c14e8baca8b72b94563829b162550ee0cf819914012e2e5c5943aa8b338c40f78e40a1f3013c87c520b992a139c01e920aa8af1f646f8545589c64502875c4e31f0d374e017807121d6072a6d7d4531b4a374c0f68daea8a7514c0f881f31e49514e7a581ef1f3d514626f8f84a89f1384273906aa89b14040f3544b8b02160c6e154498b0616baa23c5810b5d4bee02492fa8f3f1a1c3cf53d995ea2bc421a8aee8b9f173c9ec54459e6207bc7c6514980764522a21c4e10391510626f81308e331a2438c91d8a87f04dc994543d8e5e4ee25ddcc5124e22eeaa1dc6890ad14ede9db91bda37a159a880c19f0d1612a488091cca8732e2c8ea4a7f948e49c453f5437863e0c741bd543581ee103aa19c615027211bc22254318ef61ed23a7d28d0e9e487aa03c14b280d1dde3bb93e2a85f04dca16c463259550ae23884a6a8531a0c21a937b2119509e11e84d52169)) (q (ReplayFast.packedGroup 6 0x113c1c940df86620e9c1d08fe101be0ef467d80d707c1037e19883a71f860e9c1988fe90aee0e9c19883a11fc234241dd81cd04320ecc6738fdf009e13d47658fe901be1c7438d87710e860aaa06fc3a706620ea47f38fe91d9600cc6738fdf1a120ecc04483a11fc20eec0e682190d4a4b8c9b8820901bd1a9602784f5062e06dc35086a50e7e1a9c155c34305561bd46e042ab81b2147411385e705fe0c247ea8f3704a207b415540df8776002c68380dd28a2112406f80d907ca147411384ab294652fc1ff40dfa8a203741d9804f09ea002c6838dc101be0f9424f84ab1fca52fc1af83ff06861054362d4d90edd037e6e083b3009e13d401980c507a2037c05086c50d460d0c37ac35f1fc9037e06f80e11a0234140aa80fb02b2123437a87471fca43ec1af82e716f9342619883a719ce3f7c02784f5062e06dc76580331a020e847e180890a4a3f9467d83e1018a03646e0835f00e21ae435e90bf0d46023435086c926e20d0c06f80a10412082c0ac8d9e99f70cc41d385771fd1339e19883a71fd2002c68383a91fce0e847f083b926820064030838f08a206442568ce6993f02441de838e9923113ca3b433d8aee1472198c331193e33ec19e8ed51d3a13ac769835f192207bc7578d0389fa1c5a67dced525b6360264fc37506623b52648c0352616194219ec33107420cf41b48ecc867b3b3c7668333a6560ee43b6800f00224c1c1a9433187420cc40088333067a1db42758ff72656400219ec37506d23fda199c33d0666100479e8f3f0976365c96d8f42867b32441998401062e0cc400881b504ae1ef437e87030f221f1c68180e50b0233ec64f833d07e1340e85d9008993f13742c09315288d32461998401080e0cc4808900b0976372c1bb8c6d8032004486f4333866200441d48333202e13b4202876d19224034636900686670ea41998c9109d6404a199c3a900963d04806835f1a110cc61d083a90662132464f8d03080210147ff9017201a0ccc7fa804b06be3d04684c4dd1a39340e19884c90742340c7fd8d091fe20cce1b48d230665342664f8d030752401c802840720160cc41d08ffb0a5a14ac6848d0b09821324025835f1a4e3cf49609009268e3f62693cd0306ea4022681cc9f1a06349c02583a9201a3cfc2038cfb2021349e6818ff306620ea41d08d031b861f646934dc3898213246e183690eda003c1a983b91ff9340e64f8331098213241d083a91a0631b43b6800f0976370c1a983b91ffe101c80144bb81ca0c6c019804b06be12ea636c0e5063600cc1ac83691b86012c25dc41718da12ec25a83450ee61b9c361800d0202025c0384dc39fea101c7fc4d03993e03941988033074216046608d271a0531b607280330096105c1f88c6d0f31340e79c8f2b037202246814d27898213241b4876d1e76348e0078d0f87720d4a681c31b0096105c006879907e1327e1d4833109823244200840719da370c0748d0f0ed932466768dc486630ea41988d0319da32446e284011b8532466818c9f080240141d483a11ff60e441dc8ff106be012c1c98479080e402c26e8c912012095c1ba8dd3018a15dc1f24c9f87520e846818fff200e0e442028c9f077213748068ff506be012c7a08d1d84ae1ef46e98705013e345637280049a070cc41d083a901ca340c7ff8393072233b422083b3077237147fa900d19af012c1af841719ad340e1988d151a0633b4687c3751b8d340e2038d1d0742340c6874d1d9a2a101c3ec83752035345620383310eda03a468183a11a1e1f64801950d1ff1343e79d950d1e71340e07283a10096343c67d8f3b1a063cfa687c04b20064044681c3930722105c1af84410766335e98183ee866313b4275901b09d60ea41988cd70802404a66bc4eb201132466488f3c86630c7419884c719ae009c02184eb1e8633ee072831b006606d412b87bd267e4c7437e4cd789d613b41d083a919ae400406e839308823d0c80d87bd0dfa1e4489c900899af10041fe83931ffd330612b90cc993f400c9b5901699233d049b58f3a98db1b9c3618101013e01c2446c4e909d63fb2439c18902f6020409448418bb252aa3e0cb9901991cbe2e584370be91cae2d386408d9b11bc6fc443188624382358c19908d244c492e84448937126c9204633a47609022d4c67b22c1161e209936b081d05b62c080e525d9034e10881e6819b03340b680d28a6b1a043ab87590fda1f3ca4f85f4899b169429a8636897319fc09c846f26510bb605592d0858b02ac9359348857f129c92e84468553476409b82c484e319eca0e426fa37a467a133c5d90c1d08c6343872f2119075ea628fed04963bd20eac4c90982145a0e1c4cd098a145a07fc4cf098e145a073d27b272e4ec2026c5d90515002e17b82fb05da326463681b719ae03fc12182e505ce33ec64f8d23264200d429290e3225e1bf4382820b217e1cac101804d1a4e039c0058cc101c6486c13881d5039e1ab44208873111a0564180863327c1002e29290e30dfa42fc10187010f9a1c0c3a187050d9a1cac89782090416138401a81ed0015039e0268d2719ae327c07f82431a46438c37e84e119f6149401a9321193206dc17c82fb1a064bcca888d15063616040e181d68017149415f82c10b06099c118800b000e039c358826f0552065c15342a98142066c51e404d99f6) (q (ReplayFast.packedGroup 6 0x102679583210646102447c861f08b211ec1f144098cba24044158f2b11e20c7418f8f4100da23b43fc88fd06f6070c97e846308111fe634887f89e83240479588f10a8a02ac7f2465d920220ac79588f10a8a02ac00f801700ce021432e89091e8223e47f2cfe111fa1224427819506fe03448dc91e29fc3067434391b09edf1f6c2b544098b7210227a0c32106464f2c30f884f08b2118c23d88fd1e7f027c6de465d92023cac4788545092a0c7c19083230cf63d0447c920311ba0bc430b8f6f1e7e19744828fc38b8e172c93c88f49edf19ec7b74f419e563d044784f6f8f9e14e42b44f418ac6240279fc67b00ce3cac4788545092a0c8c79f94d51e8223d415988c705e6174432e4f2b8aba3caa7a0c67b0646535447a849300ce0c842a28f4111fa125c1bc873f229e183c29c94d10b8e315c46387d10f9e0bcc969865d1ea7237430a920311f13d06055819d01a21b5c3dc919f24de4a3423188f90e1a213a79fc3210646197c33186970d1a3cac47e890911e2067405580d10dae1ee48cf926f08c6116447c4f2b863e0c8406083c69da715441e3470d828e49ca304c0c10e1904762ec82890c120472767c51329d93a9615992329c5314e47a94df99c523dba6e9c13f057d370e21c82a12471367e28185e319a9365e15891749b170ac49d84d8194061bac5684d2795a21fa457b4d23833211a48bc4d1d9ab60e9c6584d0988720d92683c5030bae3352046d4c5011934069de894c99f7139c9874ce79e1a3a941268ed2911b176495e478989824c6208dc11b0b291dc6048852e8e7f19b4331860e8e37513c9ee8f5a8deb198421646c985fa02e404981908d7b176414746b988921232358c48d0892103a356c96d053625a2352c4e7262516562eb842c883b04e43584331833211a425341d7853a2d5a0acc19d279103b608a93a081bf178c9e1408d83ae3d7a031c629059d0136115927f254a49c2006c3a706623fa419883a701be0dbc7ef831706f23704025802b00c60d640058d0707523f9c1d08fe11f8606e42928577011a03140268f9109ea00342249423193e0864078822708063fb426e83091faa347435c86a30dee43bc2bd873e801b0cc41d380df06de3f7c7e1804d1f2213d404481b9062e0de46e0804b00563f941ac8fe3082e0d143b9800d28a23b2a026c3a7066215dc04481b901be0dbc7ef831706f23704025802b1fca018c0058d0707523f9c1d08fe101da1c743b887970d821ab406e8159042601342208449089e3f8c446841729d1013627e857706de3f7c1bc8dc100963f941ac804d21624e8400c838f07260ecc26881d5068201e420b83ff1fc50136683800b0aee0564109821106de3f7c1bc8dc100960d6402690c51faa01d40f98f36809b0644049934505560754894804c82b313f43b581e70032017c02d82ab032211449a2942303aa5344302804c81db13f404680c5074e0cc42bb80630016341c1d48fe707423f8497186a50dea0af411381e70036017c02d819108a20b840a9408d8a4a02240dc8331074e037c1b78fdf062e0de46e0804b00563f941ac8d0107523f9c1d08fe119ce1ae435e90bf0d46023435086c926e24b8c06e80a1040e0af40aa80ed1f221c6c27e876b0b2a0d0493d811d082e17746938fe281db362c8778209041648f420e84171b3e1e240ac80ec8b2b018c1d383310016341c1d48fe707423f8427e90c50dea16540f34ce7874e0cc406f836f1fbe0de46e0804b00560d64038459580b60644145c45102a5018e1d383311fca0e9c1988cfb1a123e44031805701be0dec6918cfb06620e9c6848f9100ae018c06f837b01b60ea47f384ad1fbe370467383e30766006c021817906b20e847f090bf0d461a941a082270ed6105420b831105163f8c2ca8d2788920ffa691c3a706620e847f083a91fce33ec00c82ab1a123e440318fdf00ae370467380db095a0f8c1dd888d0dfa168419883a71e6e075c871488d8016341c7f6888d0bf245c2684c3a70662037c6848fdf06de3fa2684c1cd19f60e9c198817b02f2037c19a8d0900c9342e10c822699f70cc41d38cfb1b82037c684c3791fd133ee67d833100ce010267dc331074e0e847f080db07523f9c2568cfb07c60ee47ef804b07760ecc015817b01be0d646848d8b0ee61b0c68580db06b234747ea8311044d34760f880749a17073410c4d0986620e9c1d08fe101b60ea47f384ad19f60f8c1dc8fdf00960ecc06f83591f2234240f181e90d4a13c438e87710685342619883a707423f8406d83a91fce12b467d83e307723f7c7c8804b02f23424685817903ce089c28283110515342e0de8331074e0e847f083b91fbe012c18b83bb076600ac06f83590642002c68386a51f861c740dc80890ee21ab41a080dd1fd2009c1c38fe5082e3f8c1ff84c3297e16548b886050515342619883a707423f8406d83a91fce12b41f183b91fbe0ecc06f8359082a43841a083110ee6089c38f86a499cf0cc42bb80df00ce0cd41bd474780320044042474387724d7a1efc3df044a0f7239fc41507fd1c6e1d083a70662042438d46a586620e9c352471ba6e23f0a06fc3a706620ea47f383a11fc23fa476580df1f2213f42bb85190982223479b87bd0dfa42fc3c886f507264dac220945122723f8a37ac3a7066200640f386a59f86081c9b842ab8a5a) (ReplayFast.packedGroup 6 0x414c20b904c811f33aca444025813e4d2a00fc37f2239005e43a801704861354262801f0bce45b432585c4803f007c148801704861354262916d0c9617140129183011e0c241e98051124a24ec46692710e661d4c85593a9126e121c42b408f802e007c8b685a10c96090c26a84c50b8a00948c1829105720f4c05681c31266023c93841c388c61be40458801100e1cdc3ae9271275224a42438852815b118c46c86f90116234440384870eba4ea4424408f88c61cd439987c90ea642ac0458945090e218c0cb83008117185433f863a80a30c84191920309020baa012c24322da1354262864b0b8a0094457401f802e090c26a802506420c8c028801f047a08fc901808b125e214c492888d126645b475285a1035a4894494408b863e022c04780ad03860e6c72b82511c21070e18f83211dee094481640ad863a0c7c80f82511dd1023e18e831f06423d447b0839b1c4d022e18e83210646105c045808f11f23d52047c31d06420c8c1288e151dda0e6c77e408b863a0c8419190331cb60e6c811401f802e007c0288017125e460c46582f310a6118c18e916d025a16843258933011624a423c81ad124a04ac24886150272042c04781c3113e036441881950152027c367408f832e19fc14992691faa0e9c3bb408ba2da090c24f864b12661684429846306420c8c246920322ce0bac111892a80a3005c121846309aa13140b384870902122c8b685c50b42014400f89331252249433e8ea50c2a232c31d87fb0e8a49fc47082d307a60a4c37c405189aa009463d401f863e0c8c00f805104a23f5c20b8fd880a30c7c1918f3d082e3ce200fc31f06463b4420b8ecc802f45b426a8025098a168432588f50b8a1b8c11e823f056623041918321240622dc30a82bd081222cc40b846306260c7c45d841708320fac04780171c4e3a8c7b08f2f006e022c1d3852921b618fc36f812d1082201485f86a100ce073402880ad0409005e20488b3082e007c00b831f09ce208c7089141025a3a941ac81a90109208e75281a90342208c04f8844811f0c7418f83211cce3d447e6904d1dd200d40829263011d22ee46083230642480c45b8615057a118c18e88bb20a63f3c7358f55011e0b4485f8ea507a61bf40c990e3243922ee19083231176482c47cce2b07363daa45dc409116610cc45d84ad1d4923d612f86e3863a0c8c47c88fd082e23d479b8e4d1d9600d4a2890db0dbe1b8c3c8870319360fc247ac8fd064223d4710839b1e7523f618e831f06423fbc7ef839b1c9d23e618e831f06463f8c79e8ff111eb0d6c9054187830e19d2144c5d905110a9e17982ef054d23c60da8035011648c2476c31d0642213e94f884f20aa0e8473648c7a5721712457c2b30479213e1cc884e912f19f488d484f874e39f2415cfb503de3dea3d4c40f0c96102a3c3c291025915a627a942087a715a44848ffb105615a4484831f1ea623f43c388f511da213c0cc847309461ecc3c281c3112e1ea447c922911e202dc19083c705ce22bc1e989010d0e14fc3a282f509aa009415e918d047e3f0c93f89052306231a3d4c5690f522422476c56905d2242246ec465279d1e1e41588ed079a15a4484878711f21ea623f8ff28f0f3d4c47888fd0ad224240e1889708ca0dfc91493cf0f0e1e1446e87a90f66348416d884e9a431f5c32783309057070c11385691212070c44b882b01523fe42318f5311fa067469088f1079623b447a84a30f721b5c245884f1ffb027c0674d219ff2118c2b489090386225c69088f9279e3fee16c88dc9a4315a46904f539ff215a424289089cd302a4386c19d019d15a63868ffd0ad11c367fd88fd1cd2213c23184670e1915a62b48e69109e070c44b8ff9090223e429c89011ea620ac1e988f1250a401a7a9cffb11fa19f47a9819d24ea129a2b4c5691202400c803cffb11fa11c433e93d3094e23d40ce88ed07b220aa801cffb11fa11c433e8f53063a0c8c3da87c927be18da7ffc19d2526129a2b4cffb11fa3fe423181c3112e151c33e8f530ad21f4c3e486371ffb16848b64ffb9cd2213c2438ff89ea70c8419186171ea539a67348ffd1ffe3fec1e989009fff23f40cc867d08ee070c44b8321064623c425387b30f6a1e1488c87c9245248f447c920311ba48ac1d092ce9ffb39a447e81990cfa11dc0aa862f063a0c84191882b0fee129c24687b5240644647f288dc9ff739a447e819908ee070c44b85471c5139a67fd8901079e23c418e832107b620ac04f87f71cd20dfc23c88f89ff7070c44b922d10563fec1e888f09ff7070c44b85390a8e19ec23b832106462e0c47c920311ba44dc13841c3843a070a7fcc31d06421fda291c52321f13fd614081e88387086c0e14ff386420c8c99c4feda3c649343eb4e69863a0c7c1908e751cd20f54476835b1cf93f9e34d8b669fcb027c9154fc3863e3f0a690c47f12111dfe3bc877f0f0a1ee469083b48387087c0e1470d8e1a23e247ac323087210cc48294d511e93d0621c939a90eb0c7c191865d822e10aa0e1c1c310e910262eb93da83873cac478882b0cba10240e18901121219ec18e83210a72377c6f68c5707361f6c36c80cc8387240420489090cf619744158f2b11e2151418e831f06420c8c03688ed1e820dec0e185390ac615aca6988f90fa6118c90187c9259e23727a0cf2b07c5))))) (q (q (q (ReplayFast.packedGroup 6 0x65c40387e10eb21f3c3a987450eb61bbc3ab87ed04860cdc4528689102a06cc0de82d5112604dc95a921f119a0ab415b886501fe2244453822d045e17342f785a50a4e000c2a181d119e64b4a001c6dd0de61b9438f820100060224082815c8a4f149c2988564900f0cdc0df829104c5190632086bd05ca223a35ec8c111322252320c6bd0eb21f3c3aa87c9114a22a4172888f1182225416b88930d1214e4138864108e2229c95c88a28d7b230444a872d11490cde45288530d7a0cdc1728842866f214c45485a11182225419b88a1100e238219bc8c1112a229442988a90b421a2440b88930c2e11dc19b4807900e1d7488b46bd91521684460889509ae06fc26381bd111e171444d88a30d2e4ae4421819711a21d4c3aa87450f922384450881708f2224c25792b5045605e435e889091c311bc045489b91822254454888f0b42067c44d884305ae224c30b88d10eaa1f24238914c91a3230444a81bf037a1f84148829322ea224244dc8c1112a47dc4544899853e2192429c5a111822254452868911a20ba4421819705ce192c323888f095e228c470889910ca0a7c8ec87570fda16e445388531a9617bc44d889d0b8e4992470c8c1112a370c47048d988e6484a468c8a511a2228c46c81a1108523862dc88a691b306fc0bb94bb1126230444a8689026e06a4737881e91a323040d7822691971a7487b48c1837e06f44608d971121230646888cb05a2224c11582e304460b8445488a51086185c33d92b50e8a1fec460863a91a30b7444748cb91960b8442148cb91960b8c45448cb91960b4444986170b4206f4420889105721a641688893026e182c2eb889d119a223c11582c310ca1d24422c295108923360df8262919716840df88a70b4e223c15a82629183118c23a924b1145205e0a888169177476442348b78aae0862459c685256d22be0608218913f1a5c8c794d2911b045c0d582b9025521f60d3912c8c83169c8e8463f8c82193c31f44d589aa4aba43ac97b12e610d44bb4873802e16e433392ab0165214e0cf88498a8a1bc2284cc2b14ca11bc60f445f8616367c8f8418f910e14e4445413f84ae1ef401c90ce816f005c05b80bf0176063c0c48183093a1a542a8845f027e135ca5f858d247603e4013818910e6442c42b840e827f005c22f83cf0aa21a5406082b3017e078c15c82b7052202dc0c7818902f6060c051849d10920f2c1e083bd10a6442ca47808510ae004c0b484630902122c1ff840f0b42180c2fd85bb0cea142426c86130c5204fc3fe8b6917be2ea45f0804d178d218e5bf87fd16d1214e0c488532216215e01f808490a7005c34a82b303c60ae415b8291031e05ec0c180a310a6523c042801302d2118c240848b07fe103c2d086030bf616ec284867509b2184c314813f0ffa215c33e863b100a1eec25084a7086606744dd485790ae2fea09fc86305de1acc62e8bdb173e27cc5df813f033608ac9488c528d6719fc359830290c72fdc5b88bad179601345fe48578866213a429c189221521260c4884888bf062422f8849878201e23bbc68b256d117e3bb83cb079e117c05f80b723e60214009803f05b2208e24691d68eef0f2c22f85510d2a02fc05b818f031205ec24e87770cea17ec2e98129010a004c01f90b88eef15dc33392f10eed188e15c82ea8b17512c6e5858b1be5118627a90f888bf005c411845f0cce189c31194cf056603042a88695017e078c30384612a0d211639b93ea88c30f04284445f877a208c2a88695031e060c24e845f08c244a433a85fb0802005c277852f296d20c60cc8197032a26fa411c3bd0306205c3bb861f08fe117a40bc1bf0c560b3a3d7c197032a20a23bbc2b9056e0baa065c19908e6027c06546f18d1231c2371c4e3065514a63468b2889ab42dc3af44c58cfa129220cc04b00e110269dd807487d7195c1da43db8d02521a1ecce9b1d8a093476343d3833a2e4a19bc6b3222d0c8e3c6875106fe519c5ae4321a82a1ed200bc01711d90c7e23481990cfa28e200bc0171ff10c76159888c8627060409542dfa2a6105c075858b29ba0fc2169c3dd07ca02dc1e34205900a18ea028c67f256d005e028801683870cdc90240ad8d1215aa028c31d063e0c8c0e18051015a0e841028e6a83870c7c19181c306260e6c74384171cf1081620b8e66815b0c7418f8321064602b2028c3a7073201420e1c31d063e0c8c82f841720a1014618f8321064639d420b8e7a802f21d423184d5098a0fac4998017125e19e40288929121a070c429848122da24942d085c50c2a0b7c1e9887d033e0a94a8041c3925224cc33c846306420c8c0cc81c32406238409b86171cde20c41ec910d0a7224aa0e1c92908c60812028c9330cf2118c18e8323090e11e442989250c2a04e40288831032a027c9ef926880a324cc1ed892b17060f4448d401787d624cc23180171252121c23c8853124a070c09c891b06fe2e0c88e892b0f5e0f6c37892cb1061005e00b83eb063a0c8c20482d307a608a418e8323116601449ef892512661be48c182931195102618e832308120b4c45944098452460c465822b05a223821f5c31d0646192c2074205840a2492189c31f06420c8c841841720e10b4e2de840e840b1a0c18e8323081e24cc30a85a10c7620143dd833083873cac1e883cf113e20c4916892a815b) (ReplayFast.packedGroup 6 0x6f400a8e1f03e635ac8748e4084130314028801d037a005471c8fa110ca02141bb820890cb01440de8fa11c7236bc38b837504130e9c7cd405180a20b5400181cf00a20824105c2e711e90826105820900a2000c0e7822505ca0c3645483d5108e230c41291fd119d082e0288003039e0b9416e820b052222a4462884711a6065c2a386f08417000c103805105ba089c17282e7039e131c267820b0a2e23b418688cf118a235c8fb88468417000c103805105ba31c4113420984121c5c0288003039e081c17282dd044e036410588a91189082e0018bbf0416073c45488470e32234a104c71700a2000c0e781bd02ba36bc4608bbf0522082411288a9056e2324462888f10491c5e26384cf0e2d0c360df81bd055e0a220aec01d002a0894042405198f60c3402883091162000c103822702ba131c01184d3037a133c00a884107aa146ca308865079e1db41c8890b874e0e8482c48b1861a31ec08a81af0eef0364094430d80a20c2418688fb0eee089447f86870006151c0de81bf18f6037c4798291022a210414789030b8e10d4a3d85f48eef0144184830d11f606f40df8c7b01be23cc1488829033a21046c38902861b0144001890b037a06fc63d80df0522210418688b101521ddc459893e916320d441c882f086a4402186cc7b037a06fc028890b022a0a3c33386610b8e210406f829100ce0c3441a819f11610c36033819b06021d5c3ad87530fda1bbc3a288b1117224fc34285ef0b42169c4a1910b05b22ca4326885b11ca24d4231830d22f922c618087570fda1a2c9098463124e22c449685ef0b42169c3268930924f361c885847310bd244e86382ea921708940de81bf18f6037c0288291022a21040d48c9b18ee249c489890f086a242a64dd101127a24fc29a872c924f249c21c84331259249e49f8437124d31ee02883090522000c0e788c518f6326a675c7590f9e02b40014c9b80a20c2400181cf118a22ac15d8291104a066c180875b0db2326c17488d723364ae44674c9b918a20944238003013e479a028c003039e229c4558c9b104a014414f88c505c2088c171884719d6234a028c8a70006073c64d8825115606f4679945300a2211c690809f1c4534860df8fdb04963b92028c003104a02a417082e9118a014446b4cf38006073c2bb88250006081c11388d305c20b8c4238ceba45a235a64dc8a70006073c11088c511560a7c11088c518f70894469868906061d643e79109000531c60de8bc697b7089407f8bc781b236ba5dfc1bd030f51146dd4185830a061a48ac4c31229225e0cc88969753066c1824b938cfe522200fc46b003d02b62a380ac8e5f1a043974b298c3e416a51cc0ab23b9251634594169277139c87545b38ba616ca49bc68b286d0cce1b483329267005c10380032309245626589148e7b124c39e492f88e2459a495c3cd0ed9223e44788d492530f2c3b64925840e089a48ec5d925e1246e08a828e921b09349734909909a11d447d49058eb60c02480c6130c2a185c95348fd8cfe522488b881a91f3051c24091da91db089426384cf11d923d645488d691db0f5c28c48df8eb61e3491e4337837e06f46cb415d803a00540ae40038006087419b48d18046134c1c8846508e611c449c885d27962522466d4752079231e8ba886c918306f41848dae91530ab4453c1bf037a45d2452c11700f122862dc860c8a633aa41238f44866f14c4001833711420f8a451c41b105d228610f8002913b11a4909489b85d2250a44cc1371cdd225605592b69127066ca064891854a1bc2298c003043e14c2447c06d116521960de8853a8b235d2298c21b043a14c2421c4d7098e231a298c337037a14c424390f70cc6086440fc18323b520563ad87510d7a24e4403d1e50cbe52d235ec61708d60dfc8fa453189a6008c1c886bd106e247c47f885d0156066c04f80cf23c21b44329867f0f0a25241da853106fe24e235ec4d300460e442b2853105da20b441d881b1052151429c91de85db0bb44288861109a14e4320c19b29010bb604f81950c82151405582ed0b52241a320c9210a3e23ba2b2c6bd05b2201c2b2809f032a1904490891d097223ba403c82d107620cc5c1881a8d7b1af44168833103620a4413846d0f5e481c8ea46bd8aca027c0ca8641123a23bc46f846d0d1250fa320c54501560bb406788f7248a1b422b2c85110aa21342a280ab06fe066c6cc91d48a631a4423d861f0fee1164293c4050c990cde060855d29210746330916282c30dfc7f6415d87aa0212001c003044a0744460889502c2210c40f809f066e22a433f815d05aa50fc449415d9152210c460815c866f230444a81611086065c16c82e71126223c92d86bd297107460b0884308e611dc45187f91151058600181d1114605842318fe683a3058417484711151058616b889300060ba417288a9111e0584112881e82c31af430b88c1112a066c46887550f92455c45392b903a1000e001816105d2210a0e8c7fd1145058600182e70006230444a8197114a1a2444786bd060a1d6c3dd87f9114644c400187f908e6228a001c8c111521904421800302bb223c0ae88a1102e0baa0aec8c1112a065c46887550f921d6c3a886ef0eae1cdc35e81bd027211bc30a88e122ae058422288a7049e0f9c42094d5112249c444e40039152230444a86411086)) (q (ReplayFast.packedGroup 6 0x239c4a488ff102a2e4a45dc20b025122e60309358916b144428681b29163027c4d248ad8cf6169c150863924321cb2455c471226122a62cc8168913f033c32992430da1223e8e2910a90c302fc013485f827246a483c93a890b704e40cc82be90ab067473940018002001c082484b81ca0fca423c065004d0b2e16582ea90732c7c5b48b6b16ae48545b6473d8cf614e4945473988f212bc0bc928e8e6b11c47144075805a01d227fc4ff292d18de150938f0fc1005e00b95068b23005c2c845af802e53d208fc017023d052e00b814a8b33005c9294549802e2e7226cc017296d0e5600b94248647005c9a6407b802e01ea18fc01722a90b0600b91768467005c895422d802e444a105c0172169009e00b80268367005c26c416da43218fa0aec46b0a8a14e433d86150646201431b413fa93a38d2028c59908960ffa00ec1bf037a014400e829106120574132813f0b42098415d85fb0c0606cc2dc820b1d823abc7048ead041208ac160816d117e0ea4359420b8b42055417588170416241c47b846f063e08cc47d92a9113e535447941b3836608242dc815504c2168414882eb102e082c48388f708de08cc45692a9045a23cc20194d48467240400187350e721f24392914d0c7646d447f867d11de0f3c47d422d837a38fc791888f1f75082e2d0802309a6065c18087570eaa1cdc3e492a9045a23841058930845b008c269892304172294a6a840508060e543fb420984c21684148820904160b5c42188db11d6239437c88f911c5082e175884d10c2205c42a86f90c2a216c359846329a5082616c82e9109506ce0b685b9057a09842d0829105d6210c45d822b117e22e430b86b308c6119c82b88b482db09840df81bd115a08ac458413f82ba099400e830902da0aec121829100a2000c0df81b3037a20e409f8ec11d323abc7048ead0a4a137487188ab0b060e9c37e87031d6642fc3c887c725c616bc1d486170cf23af420082091d7104fe00e830902ba099415d82d505ce0a4402881bd027e08b4481894b11d2082c3ab87530e221d1495a88a903ed08b609f815d04ca007418482bb04860a4402881bf037a22c4071822d19e21ef2116c0e30b06000c0d981bd1e32387c79380330466056c29284dd020a0b0479186df0dca1e443f183a70b5e3c7c33c84011e42082618d8ce90dee152439e413f82ba099400e830905760b54172829100a2213442f884b11761a14181822d0eae04fc1044839837a20e20b6c051037a179c0b6883990723b0a0b6c1bd117622a470f8f271d3200cc26e83a9108e05b41d38f231e42100478f48a9921a229c45448bb837e06f4458ce37001a3e5a455c1bd121a22a601a8e08914f00e44864839908e06fc0de8f291f323914a318fc082bb0074028815d05660adc45588a7108e20e2453c15d003a01440de86031e4a057400e8603056e0acc4558051037e06f4453824b1f29229e0ae801d0c0601440de8ebe911f06fc125800c908f06fc0de88471e52092c7cc4847837e06f412b938c907306fc0de93ad1d310a261258e0884171cb418089470336089441c42098e2207da0aec01d061201440ae82bb048609841058847051105760ae8208851306fc0de8e1f1c6e38246778e44841706fc0de8f271f2e3b046778fc08413082400e83090006081c972420980a206f410582091f79082e02881bd1c810826028802309a606f4104839107423eba104c01d0612000c103822700a2131c0de801507961db4447415d822a03640d48128803b007402881bd02ba3c74105820905120a9445482dd114e22aa454c1bf037a45d446242898fba22a446a4209803a01440de815d1e3a082c15188a711a9057602881bd003a08240ae820b1f4238e414480ff1f3d0a260de84c70046134c00a83a1074e3e747cd89290721082e14a829d05321f7416e8902841300740de8bda82bb229c00e805109ae06fc26381bd11aa057411182dd05c603fc45585c51f2a0934151904882bb000c412801d11aa01440df81bd118a0a940cd83010d0a3e3c71c8fa122421d5c42386590fda09342f7401d80a2000c10381bf003a06f400a8289041222c4105815d03e6230c4608e371ad622ec72048c38006081c0df801d037a00547cb8db11f7a22ee12280851156144c186c2dd044d082e112822111a6231414f88ab05ca33ac45d415d80a2000c10381bd104a230c4628227053e22ac10582e505aa0c340ae88c900da364a461c1bd037e014478d82dd1156091c74c48c180a206fc00e81bd002a07cc4238245053e36ac7ca88c5044243a2423c8ab05ce0b9446b88471182089429c88d29183027c41248b1841206f40df828900a238e445888c111560b9404f8846918301440de81bf1f1e3c741258eb0916306f471c8fa111622092104c051098e06f400a82091c723e841d38f9b0eda0ddc1ba8dae916306f4263802309a600541d083a71f3a0e444958f9a8413082414a829910ca088445682e705ca241c0de8bc704422134001822511fe151c476890918f223ea432c82105ba20a2104c051003a06f400a80c5041221944588f27118202141bb83a71e3d23060de80511e4e36bc6c9871706ea0e9c83748b1818a08244328051037a07cc4588daf1baa1c5c1ba83a71b5922c64328051003a06f400a808506f23ef41bb888f874e3e92432c051003a) (q (ReplayFast.packedGroup 6 0x11e494788ed8cc212ba475d3a3054a4e92474c1ad2941239e499821880bf017c02d819091cb08740f148e381ee16749974119a56604641ff48df89c6465a46dc2932155235e12b920a91ab0e441c7852d08b9234e2eb860e91732b2c55387dd05362aaa0bfc17f117113fe0bf84fe91a305fca6146c982fe1b22319c17f0c65053e0bf814e919f05fc9a848c982fe52fa2c6c17f0b19231e0bf9498918305fc8db48bf82fe534245ec17f215d228e0bf936883a705fc0e9489b82fe48ea078c17f01e122260bf917e842f05fc10b47ef82fe1fba438c17f22b920460bf881090df05fc894423382fe08ca2fcc17f0bf119d60bf8674832305fc0c8449d82fe52fc9c0415789b2182a083c17f11720d4a070c0e102ae041a24bc577295906362bb929a82ff063424e817f06f2125c6db486d839e0422434c3590679219626584c30a31217e5bf843516f5145e261851690bb15dc8b8485183de071a426c02f03de36fa421d18903d120fe7488de290770b3c175483789fa146241ac603067920ce2338a08905f105c877482d89ca0934a244829887210d460e482780420ffa412c04900e918de0cf84350b9618da410c5cb0d024302263c04b098d2076146828f055a08fa223c13906fe0eb43bc87850f4e0ed432b8446903704e424880ab2196007a40cc5d12781205ea01825727f9205670d82571c65201e04185da8f5f11c43fe4565a72e49ea263c41701ca10ec3ce86a30f224c12186d0f1240502be00e80ae826b19fca1f40af903a02bc43482d510de0b9441f82e711160b7443891170eb61bbc09a418f8b9610dc9c940af831e02bc148801d0446230414984c6815f00740c780af061a088c46082e9111613cc2b2430d803a063c18682231182207441f819b06021d6c3a987450f5e21bc40b82d910fe232444547af8dde066c00180a9003a20fc12182f5037e06f415e813705d61ebc43680df10f6124c0ba810b051e50b48b747af826e000c054822b0586027c32791e08df7095c76446d38cf614e496a46318bae182a263c1bf037a231a186c18f04460074121800309ae131c40e8871061a171444482e90d0a20fc04f91f8861b02bc0c7881d10e20c343458565879e220a186c24310e252243aa87c9061a16e4445430d90e21684317830d05d621bc4218617110611c431d430d902e0b5c43f88e1107d063e186801d103a000c44385471116063c916948d107e0b84438454b83420c4c8ed452380ce04b2269c53917150cde237885e861b000c10386d2826b065423b8fe4815f000c09a8547015e0cdc05484d3061a523496883a92425134e0ce80a90d0e1e3c3c286db0f661f4406784a707524b52186c337026a0c3429191c1015e000c34384d30fb64b541ce83a126950096239802489a7000c269852392420b8c47744d3833a02a436c80cf0d0e1eec253839f23810cde186883b066e0b8c414441b87ea10aa19bc82d015e000c09a8547242647340cf945f0eb61e341ce923c861b04d40578687091e000c2a382f5066e20b41869213220247340cf945f08ce18c43ad875310661bec3c685c7240a0cd420d929d105d0c3641482e110360c3443286eb104d0cde09a80af00060bb62a38273833a1cd2057c003026a151c1398337015e0bb447d852312850bb6057833704e604d417680af066e04d413984d3000602a42a38921120e1a24a4692d129120e8446f44d389a604d40118391015e000c13985470a9644ec40388f68a97000c2a385238a725232057c0af05c2007441f433785c602bc19b82e910a10cde0018273015204d4057854705d22134344948d25a252243ad878d07424702139c0af026a206c170854a815f000c09a85470a4615944168835104e02bc3fc883b0cf609cc00182ff10ca0cdc412822b256a1d2c3929107103909ce09b8003015e12540df81bd0f5e20a4183875b0ea648fc88f92d30216083c2e38273051e20922b2c003026a158410385650da70b8c1134565826a000c00e922d1115152e00185611249148e09a881702aa0b442b2430d902e20cc234813905a20b6416a88291076208434587fd244a09546914135861a088c09a85231182484c00e8473107d04d609a86d28a470b8409a80030a4620b441a8829092a152c3459101239a484c3ad875308c61e3491e920506fa0ba441d84671066051c40b845b104e0fd445192d28a47148c40a889b10320ba4490481980061a2c8fc91cd0eb61e34909839f2479205617489068a47148c369c01d1105148e46084f388e2484a186c135061a217427982e111fd13ce279893c861b04d449e830d12920b8c47f84f391a2484a186c475242623fc16e82d1117a1bac4734135902a22fc48f87f9026a000c103830c826b252441b885d026a0b44473809f032a000c05480cf0da6446423b922a826b22f44a4883710ba0654001854b092a206417a82eb11fe205c33f88fd127247e43ad87530eaa18542378097013a1bbc3a8878d223e1f2437d863b0c7a04d48728ba1240a46d4279857d0a4522fe3fc88be918b06b409448bf902a0f5445f48c386b639da45fc4d300460e4446284791186007411188bf107e21fc46088c9813e12e2462c015098e1db43fb48c38006206c416883b10664f3400f4815a4a22052460c01d10e122fe00e888a902b134c01182e905c20e4416b8837123e) (ReplayFast.packedGroup 6 0x30342338bfea07b0c7c10c4feb801a3faa0a5c14b1e3540ce173848ca0631394854502d8992457c45b462d8c5a31ea811c1890431407e13d82c70321406e70781caa02f44f427f501384321574a0544438272110a0b3c16702ca064270fc66d1c3d404625f9190a01708fc2af88ce9e8b03bc7a250098cce4d8a693cac11a4e2bd26cfcd9f1ef5099e34b8266a00f17643034ff9946628ec5178563146d068e0a381a29e674e7c79941a38902068a775cff9207935ae7728f4b04963f6a6a5cd4b1ad60e841d38eeaa00714ac1c64d7f955648e455a4cef881e104c2c384491afd2b2ea00859301e703cc0778acb047514ae2958cee917f22fc6d643fb87f6103a7fdca51247a28627fcd02906b640c2707c03d1c1d3fd62398a6a9fe7195c90e4ff187724c1c9ba4fef8d2e181a7f6c17b078d3f9e34b83e29fcb17848f74fe38992130428c4fdf914e4062703c0371c0d383e01a80391c1d3f76333865f0c0d118629284608a2f132c28b4fd99cea21ba7ebc413081e11e41ff4fd5a416418a42dc46910b5207608a881c9c37062c70d40e18066038239ec46b0e793f3e34491be922b134448a4f1f8b363c7a313c5550c4d09762c9825c91e704544794fcd843a02ba438c1cd10e123c62828674811f06540474319863223c2684c6831a113f0e06c882a9f771a048df44cd8d0213327d7c47318f11cae33c872a8243178c0904fa1834252527ceceb304963e4272dc225015e396a7cdc40f082612041ff4f999c2a0baa7cbc3ab2862129a7cac38d071e13247c7c01903cd1136246844d081d3dae3418c0e9c2338446044f55963e2d845b78b7111ba2daa7a9c2d921e61ea27a8c35f203d3d1607981909e7b3b34a324f3b95121ff26dcc58308c10536010814d1b713ce65018af123422b7279aca5b053a28f2797cac7162a2ad458987e915a9292e5258a689e5719e42d385ee9e432ddc00f8b6e9cb70b0472d4d7788e23c82525ca4b14d61fa451f4d719bda35c41cc8d769bdb0e9c1cd8dec9e53102c07891d69ceb39d42094f278896103a56dcb0f154a2bfc9e78ada9e4711c42398a5c9e4319f48d293d28937126c33a45498a9221ba05ac0ed0352017c05a81e69e3f0b2411d4f1d84860aea78dc093071d3c6602f81e69e171ac42094f018592096c4674efd853e0a943ee482b905637da77bc68506053bce47b93ab22e93bb673283a920892e969f98ba49dd307340f28871993221c25d2cba505813b7e30a86b2924313fc6ea456585f615944904db7a24636da768c261082515962b280de80c30184094454d8a9e1532284c509120e29ac2348c249d9b2bdc578847514053b2e232847314113ae62388eb891ff052c47f4ec78826103c0b2844d09193b160e791b4846b08d46d74ebd961211b45054eb988ee282a703c03b1c0d3abe0f68fbe95970be40c841d79596075a756c5b929493a8e50789ff05362802030c061022e0d5a74dc0f1081d3a6612f91c69d2f03d42074461862e1182748cadd22022bc2743caad15ba0a4c56048c78d2a181c33788c69cfb13b43b64e7b962a440457548c78d2a181ca768667118d22e60f281e3097e4c220ebc8b90fba0a940eb4e79959a2bac14d8b1a9ceb014420744f989f21792739ca2d08e62dfa736cd07078d39ae0c4817b0255399e86281289cb714bc0d943fb87f61232312c6290c4a22d272bc8a3221d2e4634085f4964f2c9c5ad8b89242a2e42273c4e309ce51047c44d97859e18946cb4e4f82722f22726c58d1192103a1cbc397211138fe12d80f89c7319b4331860a9c6b18941674e1f8cce387a715c4d90c0d38a613085c49c4311d4a0c4e1f8a5e33ca70dc0ef126138563159398997b199c297454d8a9a005c65e4e1382fe0d5a708cb710b4e301a6f1cb29072537560bf83549b97127401080c29b87017c0f1428f8cce0b241474d938c8a364a6dfcf4f1e6a093c74f4db782ca1fda674cf4d19d23b9a6d8c68d117d36be15691fa9b5b21c40f44dab850219d2223c46d088d126e24d85df0365032e0b880ca99cf3fac1258ef29213339c4848f0b1efd230e4618e709b3f3d6c1ad8f64976b2f4c5da8c2b0fd230a26ccc3cb230d365e31481b29b27192433a4d6ba8123c026a5ce0f1c360e647094d2389fe0d4a690cef11b1a0d7477c4cf38bc217740d94cf1840e000c2ad8557002e4e72677c52d0ce933ae203860c99d3092c7ee4c9b970a2e048768b7898f717ec300867498ef166c3164c718a0a3fd25edcae9086a2b825e3c4d904652efe1e383e2973b04940918190972716640c84b8b827218549344b7b8306062407c4b578d1a08b4326494b970e28d45cd87198a8a1c624a4c20b21b9251e202842a928716bc22c493f9dbe1004771493d89c2139478b493990be1f720abc01702ad23f62e688fc926b25dc4b7843312e5205640a8e969263226c11e492d966a2fb4a348bac8ae315c49f2492b81c63302494c60304c24602493c22305752496a39830492472884521886d14e1217e42f8439086e2e3a490c49d0819247e15c86990c152426673825704964042483c47508ce298a0a4c14d0292009a481c60b0ba608f2480c43316d923fe049839291fb073c14e90c891f705ec8d348f785f604540c848f58d0606740368d08816b06a405a81908c4f0e1431394f7078d23ce156915a91df)))) (q (q (ReplayFast.packedGroup 6 0x120490d8e4d081e0aec6cc81a106e201f493d8dcb1f35112e2bb921b0ae615e4209840f07aa123422586751c42401c8788f989c430aec13e8f989b330684a8191f300c23a6c2658f9a935b26b48c6897688cf26f44df846713892506710894082330dec2e48d9902323bba969c455071d406e7dc8feb90a60ea4a30493b85ca15dc1ea841304860d64173825b0d6224ec6a58df92416383c80d8e710e0a1b9408280e31fd5009e04080269d833c4c1d38e189c133b041d38e089bb3377c6ec83a11add47d6a1a82f8926311c48fa4827904e0e4a17cc2f91261116e46a845a9b6b265c6da89a0a58315741f152bd94b6295c21a8a52a1eb385413e90f4a5574aac3ee4c35891e124c24a8c348197032c73752af80fa22ea79dcaab1e762ad2944c2610c06464a942c46b17f947d62328c0297af185c5eb4eb7a50a2dc2544ceb91d6e2842478d1f515122a3c2358a828a030794280913d11e131a69448a9308e631a2955c9a1086a2672953c47108ee28d2952c19d1f2d3ade2398b149b1325fc4cf8995279e266a286ceb703de36220f9c1f31bf9055e26c860f0a1a055a5bdc21916f6239a94fc37902594a4e52b846514a947d623991f49fe30dc47f84f018cbe3c02469c69711a54a4605c8218a20f118c3fb4887815e0894443420985720822410c49310411bb60ca86ec9ea70b9c7a94b8b88de2e2a40dc19510353c063348f00977b2ef4a2d4a87a20e2a345498467150d441e883847508d2318a709d14706f64b0c709528b810201f4013513f8cc244fa942c19d132d316e546846d18b549d61f1927386de0f1a79fc4731e7d49be0ce93d4a4d7027c50c5269854a0a744d4526386ee04b292ecf45047103a601f80e91be1496e545809f13dd47d623b91f49f6f027c52e4fb19f6e3ec452e525387c6493630482268287050c04a524591621d6a5edc7fd17b5490e5ca846d146949062328473146548fe0ca809f02721bb291dcd691ace095c6bc523180ae215a5dfcbbf07c948965058a0f086a281a8cdd0350c12466a90fc95108e626827dbc46d08ee300a7d8c46b14a93aee75d8fb70fb23ec25dfc369177d48765c18ab299e733cc15d521b85f64b7290cd32f09964cc28becb39247a2fca49dd17d12763d6a90ac27d059219d217cc2f904710b2e17582f90595481e778920584963fa2901c0a9116547e686381e685970644165867492d325a44b587e912f947d62368c5c861b0c3411d406580ca009a6c0caf71b022bc2883d10718d147960cc84a8a3bb2c6c5898475141d471604f89faa37f283c04f897aa37b1a5c71541198996172408c4e7396d22dfc73987fca24f449c1a151b788ca11cc5314cf399e6246a8d8d0f1081d469e2b393791721469613d827d059a06140c851a39c0607bc7df5199857606b48cc50b5879242d28cdd39703c6140402d83c6a3231ff4555518f856640d28c6c1cf1315013e027950a80c301841bd49f988ea27e2430c0bb10c1036e2e0822101af036c06b82bb228e23da319cf450c653af67658ebca30f0e54094491b92360aea8c2c5470a8a2a72262d34509893e4604f88529e6f37047c881ef1e6d46060f78db2a2ff0f1c1f042cd83220b34831517d9276139483643c38472234411d8f450786157a8bcc3d1115e089a896d12d044d2ae655c940ca2ef535486982ba8937045c2168661093545c68338e8f0736422a7afcf5f1bc207bc7d4449b8cce19b424d516d847a044409451679c3604a28aec0f528b9455604f80cc964348b459045a98a8a16a289fc6670cda19bc24d40f381e608f2896c8af206a1822895c9f1013e2a327c0d13f1bbe0ea46b741f383e63e0279acac705262b92751cf351d45405e500809f12d93cd679a82a50532291a2d8d0170032006c2d851298bd63a52890c38519e517b6341937b0d0617b2032c20b00c944761aa8dd50032054a88dc34f06a2444e26492eaa21f3a2c6ba83611ce140be04f943e9b9b37346e8902f2049443600d80c31e8913161de8190864319f419084c49bb70e9c6ed4d0192da25dc680897ca05f0d74817504381220e4a72fc387004d373e6e78e5f074a0e9c8214e5f9cc60e8c72f510788de316a419c475106543e600c82aaa057087c9cb45b78b6e16fc0d95027813e281a7a8c7e703e2034272acf990919373e8159027075239526e6cdcf1ea23732865d0cb15ba2ab41508af4a1df2c4c57282a11569211e04a8395108d431e00d90c6884f0fd42139002a1db101c92550eb9fae157c24e4f1990e23c62864d4cd219143a67a2823c8bcb3a0c2f2837aa1c3045c93d94cb03d11ab6356897aa19f2ac43ee84351569433627d8dd4a1973bf45f382a316d143269d8834f26be140c14648af8aba22ba842c399210936666cc837a8bcb19d427f85e4a18f00640a9805ea177137c82345b182a605fa2d5c5b1096616aa85cc467256221543d981710f4e46a285ad18706f542be29f87c2a1133ac40f78d82a10740d49d0807888530c2c8699035085210ac28293a09b9f0d841ad8dcea0e317640f5506f89f61462831cf45047d417e11e90f10235416e878840ca0a7103c2248412a00b503418293d718c93f1622a840c9e67038c072900487b30f64799824b04ae3f12806d00d1e0e092c7bc462d8c02163431650518db2440a826c38f1cb5405e80b8354a08b) (ReplayFast.packedGroup 6 0x3d44849465298e43346d446c39f0a13747c346bf947611cc5cf4623a19e35fa2f9cb730ffa2e6a28ad24124850d463fe8070837313ac9f2886e80e324045b4406f80de03640d4812900e2096c121811323e6451c47b807b044a08740f181b906ea52b20dcc853030e518404485251056214c85680db81b60ccc1d08f6d0a1a518c80040db83723e1c7b28f431e4a3a9c26e80da8373438c37e83a9001a1e447dc840101ae48346f881ef1f6501be06c81a9025201c412d8243022647cc8a388f700f6031410e81e303720da41ba806e837301c40d480d90252044c8f9914711ee08740f1825b056a0adc12192c300f60894a568225018a01bc1a8833322f24d6c03bce8b210e427a037d0ad00ee3e147988f651f0e3d0c7928da50a4a06e418b84f509ba160c03786dc80ef01dc382806f1c0236346e394631ae91066579853915ed01be37286c100de012c0008ef881b7038c6dc4071861201c203bc1c9288640c2038c07101b247cc0d4914711ee0aec1eb807b02520a44112821d079a0dd49ce8fdd00ee1a3416c94a51652386c2318da91eaa1ff44a540b59b5203d203bc0d923e606a48a388f7057601ec038832f06ea3f749ce8369215a0f340948113043a078c1eb85e706b204449618291044a03141758083057a036c0df82291c3610341ca867708c60df403b94611056214c0c3915125c61c743d1843d087e1ff40cc84a70f6e1ecc39b878524e245f429c8bae80ef03d405a80d706ce01dc35f87a122a6426478282571ee50d9e7018d8d04ae3692038c0d923e606a48a388f700f60c2415d92df0252044c9618291044a08740f190ad00e248bc34682d9165203a427593e50bfa12746c9840c81d306a496f91f3228e23dc92e868d0bce04a408892c30b663f741ff94a51242118c0748da901ea20ac06b835f0b16380c3f28da481d336a47394071835204a408891f3228e23dc96192df00f60bac06d840d00e2130c27590e91fba020a038c1a92586451c8f988f70252044417580db057a044c10e81e30bce4b7c112876d0022005403890e900c638541678d971caa0e4c7ee849f22f213ec074890910723fe40cb83010eb21f3c64d8b270d1244247e78b2281d342b411280c501d210fc3d286c305f62de47fc8b8516fa2e0c5c042fb991e10649ab40e9a15a0894a638ff901d20bec1af83671ec2389c1d08f6686cf07bc7c98eb5114e3eb217dc58b29821f946f793431af103a65578abb243a2ada038c76d002a42b411280c5099615ec268886506aa46f4246844100e20bec05a40719e7a5184429818701d2149404482030e3a1e5c3608071000e012c02483f31f550bee06b835f1c063634a2b8da481b743c470a8e3507fd035e83f90731df21f647b240b5a126428478487d91ef501ee03d80d90259020e0c0883a80f7101c03d8fa1010613b4977407b81b201ec20394d3056616d42de86030572036c14884050b4206a4094916d022602d411282eb043a4afc0f188f11f72201c3f08e20816b06a4094811305d6087495f81e311e23ee479d407b84c2036c27685c507ee020c20381a900f643b497791c280f7089427690110a2a171426b8789238e0a442d083250352088415d8cf305f6045405a81290306019c03d80d71272504c2848a87184610dc629918b1891035e1b3850901ae2a1a1b3c51d2135036e2dc81a90b82088415d81150eed035e1b385f28107101c041914723b6101c06d8083228e101406b9105257e098427686230b89035e13080db080e0f5c47880d7010647cc0d4914711ee04a4088825d25be089447282b92326404405a8fb9107d239606d840707ae23c406b808323e606a48a388f70252044412e82250576180c472883f956a3884403cf831e22092c80a40d78106451c20391db01b620fc06b8407080a3ccc95f8eef100e188a777c49f010606a48a392c325be31a47774f3381b620fc06b849f01060a4420385a1044a23c479982b90c0623943f0c7e116162b9c37c8b188fc350ec89887bf0eba3e6450887e114013e668d08f9891cb47cc0d4914711ee04a408988e51f713e664978aea9e67127c47880830352451c96192df1ddf098424f80830b4208948089193016a3ee49128b1b125e2c5a41fc0d7093e101c20284ed01b6098404191f30352451c47b81290222097441f82b90b8a1f74882900d23b62a1a41fc083228e20fc8ed8df591e24afc175483f810647cc0d4914711ee0aec301909a81b7020c2dc80da81af09842768405080e0d640418df501ae10d42f3849f228e06a496192df0b4208942e29011220a476c4789193016a3ee45818b07125e489206bc5e7093e47cc0d4914711ee04a4088825d25be089406280d7056a17148089193220a02d441591db11e2403441f40d784c2179c06b4df58bce020c06d483f9e0e37d47bc8f33107e01da726c49f08e64a4a710cb110a722c526e5c9790a7225f2430c18901f221824fcc46f08ea2c2249dc9f913e1112e2b982f88233405c04f9213141503d65559213156903c6078868f16520b64111840f079624ec10f85770ae6486c72680f51d9e3f743d683ff004213bc82640f5857604841ff8021003603d406188f7024a0dec08c850306ad03c6111893b089624ec2bb8223243615e42b98e4d043e103c1e58dcb1d9e3e6c0d080210036030c0784dcb8826)) (q (ReplayFast.packedGroup 6 0x3940aa80050dbe1e440ce84a30f6e1fb40d08683021a0fc42c08584821b223400e89671c4e17dc0b7886b10ce043409e416f87ce055400286df0f2200744b3819d1566434442584990b1249dc55d410d821a05bc34180e502aa001436f819d09461ecc3d387b70fda0a9c19486a107062d7427192c4854f107c25187b70eea0d8a09ec2e9003a259c446819d1c4e128c3db868302aa17dc00286df0f221fb409e90d1258904f655d801d12ce22340ce8e2709461edc3cd85cb08460ce419d86830bee03940aa80050dc21d0436f87b50ef61fb43df848f10d6219c1f4813d0a76169437b83810a660eaa09ec3290d4217d4052813d054e1ada2fbc88d17522ad47138f070bee101c2008e349753223495c8ba90fb917de44685f69c6b0074446849f06b2103c1f28e350522088c6bf4e359e1217c696d812c8b0b16141f485f115620a44a50453b82aa001436f80e5111a00744b38e27033a2aec1f9858924ed0fce3c884a30f6e1dd4435886707e20fcc30a83210a6614ec37b833906c5389e23882e915752ea62448abb0bce0d6487b869b156e147429c909e911b0d6444687dd086e10e45588ab5003a068471381170ff2121c28e92c311de2aec5d492c929d62acc1dc846b22e1223671a8abb25722ad42198ab103422234a508aab05221eba71ac4890d1a2ad421985b909162ac40d094a725864b6c2094e278872494455a4e2185721f741588aa70b9a0a4400e8967033a4dfa43ec6670cc221c443e4e1ba29e1cfc45f49c993a2272421a89cc9c270a442914e07855a457a1b5c4fb06d614626f8d1830a391c5638a93709bdf0ddc42b4dd99ca6003480e4db980be52f23e0c7c1112510c69d89397086136ae1dc837a9b332d8494c8b6e9af318742974d71a10a4272687c6850bdd326e2758836991f3d2c2f58f869917469407944e38076138c6454c57a1e24afc94340f1844a03c2611c4af0d360f82050c0a10cb92ea61ef925107c12e4689b863e81cf0ac40734b798a72159a593c53511252c061bf91c095e7534c325860c955f19ec543c53918ad134e2a284d293f34f9c5d4494b92961a1c9aa494b96221a0458942038a4a080a494ce0f1c0d24562e08b2892032404744463d8cfe18f2480c90127a24192489c91314162c5458083f513f1244e489847508d22c1c1fa8b0e9227281c50883f51065242685b80cc92030e941d18e8c91cb13ec1b78d0e8e7311e41fa8739095e199c9df48dd8cea09f446840858026006c04248a780a6030a36ec6dd20ed21fe1b0887e911720e453548878306218243fc35b1bc921f614081e482bf065404f815e90f7017c63847438e86369243cc32f0081211e423887795aa2bec54f93cf1611211e91c8acf15322b7c46e8ae2907f41fc1af8e02907311dc2358a62904719649bf481789d61db23f0c39d20a91dde29c91a68e870d7c7b247178bae02ca36ec4f51f691b2e8908e1e8d8f2e1429c8b808d7f044409546558caa17ba2f2c2871fca47ea277c4ef1c550d5627f83548bbf0d846d244e781be4acc1ab44d79ae23762267c4e10d8506168b98b9081ff0eec04980ff0309115e84a8e850752425a1eec817203a3e241258f168263139c09842fba65a43420f9c093072106a60f9904081ff115c1c940db80820e52037c2131b55007606c801d034606a4961806f044a010406d910b23e604b496f8111022a24a47cd84d70a2e22ec0dc94230285036e00e82e5003a04b40378fa12216122c18481150226121c23192df228e068c0d492c3044a0aec17d82d7043a370c06d83cd1d06366470984c90c59036e09681150576179c148811125be451c8f990ad00820f7426780db108e22eca1183890c5a1b744299461074e03fc7ad44cf82261d0c1aa84cf072915c6158917523e2165c779455fa54e1afa1cbc3a3072d007606c801d02590fee0f68fa4803b036400e420988a23c6a07fcf37121a3d7a074c30b043222bc9a74083810639c474983a31d1d020e041906b074a428a041c3a9074e419a00ec01d056e47cc11081a9043a04a408a811302224b7c961806f008208941738261082639d4074869f07f61ac404185e501fe0e52074c413044a0f4423c84ab0bbd020e8a392df258604a434f86b11242036c1ca401da3e606a4094811504420aec96f9147043a370c112806f02224b0c8568291003a1ea42dc868d01d22ca41e6849d0abe0ffa00ec1a90252045411082bb00de0bec0889147258601041758083057a018c70a8e7510460f441c68395003a21fc4458209110e2e0c43c40e9835204a408891f325be4b0c037922f05b21ea42dc868d165212741ff80e9098615c22efd0eb081d0bee0948115122a45b20dcc6031fb1036e00e8717110621dc43d84331cfd02d68208ee502b63982037c0d900dd02862ba93750bbe452a03dd2bf122501be09680d900de06a403d92df23e6451c7a288f704b60b5c11c407b80de068c0aa829100f606a406291f3228e04a47d088f710fa044c231830901b60d641ba83cd06d242b416b821d05ca078c15d85e7016a061c7e188530112028436586c70f421aec21f82fb0ffa3d5206dc1a900de47cc1848fa10916118c8a3887d11ee4b0c96f81a3052201ec85682d7043a0b9445c82bb0dba06e40c38fc310a6518404485251b52036a0dcc22509d64c9c89e81b88dbb) (q (ReplayFast.packedGroup 6 0x8ac72548a98016402c010910c913748b428f8a98911b002c72b86432511208e4118f4090f743dc1f1486d801606845c9486b822a437231ec4ad082518e634d866489ef16e4209436d8772446a1b5c00b007e0ddc6768747118213042768393268a3f1217ec01d29d50bde275836a82c711bc30a8139032e1d6c3aa86ef0ea21f240b18b5d074218f20dbc6550c71058623681608317323c7bd417d86ea13da0abc5532581002e00592df007e0bf40058e7d02ae0bdc6b0415790f621b40be82f702ae21ac642802f1ab6071c38187c705ee062c6aa8635105a343497a840c8317002c17b84010316333a0abc2f7001632640db8ccf06da1f643de8d311a8a1bf418b84f502ae4bd437b85831a1921ee17b8ce090db0bdc97c486b85ee32640f78c84831705bc6a2417d8016062c0be803f02510bf6005837725bd002e0058d1d05ef0bdc17e88678aee0cea430c183028e1272425c8a30c1d203610c88af28dd202e34493e2805b00b43f147d7a6e24b8438e42fb81ca0bea3e6c19719710db602c836d21bd09fe13f8dc28e474ed439147338fa21c0688f87331019083e2a3820e8cab193c32a43f3807e0fca2f4d16f016512de22b83a9096e17a4203907a8bd30ccc33744b788ae19bc38084b70bd20ea4337833320f610048394701866641fa2f4c0e5198219bc1998f64896f0ccc77c44579c62386401c866f066639dc27084571d2a095c3de86fd0e061c0435187c70f9a05bc74284011d1e3a2c31a87ff0b5612dc25a857f0afa17ac2f4853d1cc20ccc73b8cb1195e32cc8608545098e35d4676837701b2034c3a384c100a60e4c22a8b9c898f012c1af834288af101c27684051d1e115c6768e8b01ca105c6ba84c708ca11cc1f7933d020119be3378399074239c440587d71c32212c2038e9490971ef40b784011d09206612f8d5e901719bc1ce83a11d1d1f8e071858319691f5e33783a11c61046e08d90d3047919be77f8e810752422c4858f6d0cde101c3ec90908f2315cc1f246bba9c64342337c401210105be382803904ae435a011c02302dd19ae337887a8ae306ac2b842cd8cd60b32263c35f098d1a4634886ba81a703646f7405b80b6034a3bac325125102ee05d94a88127024c96947418cd63c022abc55725211bfe0cf801d24dd1ba685590048b373f3481e42cd8b360b32370c25528a91b7e23c94928d77187ca0846b782e239ba332c1ad08f212ba2ffc0ab02720dfc0af86e90f0a1e9c1da86570fad17de797843515862c1c3f48ad28beb04dc37645ad9a4e2ab21a9c42d0856140c1a945a5834222a22c4c5890d061a145f1458998521a2c5f343fb87f63d6a2c2c25720d9108e32f883a87d30c2419d407388463c541ba8f1509d61db400783e91c3a36442c280731e1a0d7c77d88e51e060e8478b441fa20a1642039cf1507d236447558589083e01cc0248c9b1d85162678a83e91b2213ac20f81ef106e3b0a039cf1507d2364470e85891d5642b403986bb0dfe194478b4589883e03141f245858b0a3aac78a8e1d127a13ac1f48d91083e20dc28e8ec3257207bc405809f1405161678a84eb083e16148378efa8b0b3c541f48d9106be3c3229dc0d907c1138e0d094a088473bd470e83a71e2d107e2bb8f1487e7015c86f43f1807e437a1f4c3e925b63bd21f4c57725360de443280d9010a0c941f488a51fae0f921f4cf171c3a0364a7583a71de90e561ca847708e229921cacff5185503a61a5950880bb0c2c457805d01d10e0e2ab8d7887031a543054363997a10b219dc01d044d055e67f8d5a817b02f45bb82e9145502f617382e505ba2972013c16b056e055c0d08ea505ae18041748027017a442c19d8cf120450cee0b58339803a53e205ec01d26460074057808100fa16640d088a902d60adc16b8ea525d202e400e80af080621849c14027a5d2073464c80bd0102457c40880b925ae24cc89e83fd004d02f681a8fa1080e0dea05cc1a1003a02bc040807d02462e4a013c01d015e06248f980bd01724dcc013416b803a02bc0d0812b025a02040ab860d0b42045c0c481810cca453c39f8ea505ae0b9417482e126ba0e541b1846306fa073445e86770d2e120419c816b24260cec181875707021cdc9fa438197ae1aca19dc29f05262b1a0b5c16b17fa2eb45e58ae517ee0a54026416b82d627146018bd1033a18646e9416b82d626f45e48bff040b185c29c920e82d718540b58204867303d419c8eb716e22dbc5bb92a116e50ce69098381173e3b7c5ca4157803a02bc0d0833b0c0604b475285ff067214441708227205a055a1c0c29924262d6219dc33b221604b486282b9003a089c457832926b90cee19c81a11d4a46cc19d8e3905c20d8e00e8d0a86770074057808100fa16640d081232646064219cc37923e50ca600e9382864f11942358b14864346047c542a79136322a0b7c31f252104f651e8a5110da2862086c10d17522ad2086c01d12ce0684446849f033a389c25187b70f3604340b7813d294105be24f81a1156220645538115025604f61488e211afd04360aa85f7000a1b943f186df003a259c446819d1c4e128c3da87c90f6e1e6c0d083e701ca05bc08687dd29aa3a945588aa707d247fc19c82e9157619f430a813d21ca16b209ec86b10ce18541f98321064e4c52086c88d003a259c71385f702de) (ReplayFast.packedGroup 6 0x101409d40eb85f613b401d8ced01d60da41ba8405074631d463f8c8129b60e721d1ccd1027634b4a6f8d2a827704ec362876f29c23502075c2fb09da33b42488493080e1db42028013002a0e8c2138c75199a332466580eb197e097c2c98819047a4afc8698c1881d7125424880eb19ae3314199839f198d109e0ad8d4d29be350a1d1c2fb080e13b424a84910926123c52f8a6514c2298c348834b0666250a1cec13b190d00ee64986e3194a0e74650803b195a0e8c65b403b873a328401d82fb080632a465594d70d561d946598cb709be4a8c195842718dd1b8e1ce86e319410e7617d8407195a1d8c652839d196d1d8e17d8cab09da0ccc6768c6f0d8a328a371c399196d12be64884ab0ce90bee17d8cb7095e1b8c6548401195632b41ce8ca50666328c3628cb325b631ba371c2fb19261f84a728c9682771254249813a895f0bec3f08cb71942324c1cc8ca5195632cc2578c6f2a1e328c64b835b11ad12be249848f26da0d843b1442786b6543c65142fb85f60e9c257842705f6100437183a919991b8e3f082fb0dc6109c25784010f320f9c3d08cdd0f7a1bf43518d4d066634bc24a84931aae4b6c641804b06be0d023d0c3a905f51e661d48d3a895f1b8c3f084af1a72539c3cc8707198e1ef466d44af884e0bec1998a85095e19742068493091e120423f87a0895f0ccc2578691a53a198439c44af8d220bec24a8493095e30e429c8639186d12be24983cf07a212bc62589e90a722792625c493013e2a0429c8a7c895f11f40d393610cbe12ba542c4950922124c2478a85189230cc1e783d11896278429c809f189e0ba453c4a85866619723d0cc5314f614e404f94f28d770ee432e44278dc6344c17d87a10fc233641d48d1b0d76345c2248cfd191a1bf485f92e3057a2a1468292f30b9249ec1dc83df0956109a542c7e119b20bec3718d130d76345c1d48d1b191a1c0c3e38449092a1244247882d0a72337c62c8c3d095643dc1e88a85013e27b266fc5771a3d32363de8cc28d77124435d8cc28dc70e8417d434f87420e9c68942fb9aa20d3c69282fb1912357427586e285f70bec69a86c5892a124c247835f00961b141a042fb869e34941998d3f05f60bf464446e3869e33b469242fb869e349401587e109220e7c6ac8ce319a6100412b82fb1a910d3e3d087e1006e35441cd8d5d1a7e1b8c69a950f069e32246a4836123591b8e3f08493091e0d6c3b186e2869f1254248950f09f60ee4644834f06c20fd460847a18f42337c692803719f234d41ac87e10dc635743b083790d46323266fc3751ab91e861ac8cdf06d20dd41bb8495092634cc643804b06821dbc3d08d0299bf0d6424a84931a520de41b783a71a3231f4688804b06821dbc3d08cde9a530e9c68f4d039a9e337e249848f0875337666f840119b932366468c8899f30dbc1d38d5c99cb0e9c6a84cbba27e4a72318c6970c611f863f08d648d53535c07286a88fc333943f08d29074e32ea646c4950926012c1ae83408fc332ec3f084950926358c1ba84eb191a34dc0258cf90dfa1a8c1a0835f1aa533e63f0865103de340c67c4c8d9ac60bde2bb82f68fc3323465d87e1074e34a23f0d2db1ac50e5e1cb87e120c935c66b89060876f1e143d383b70cae1112477c1ad022e23ba391c7230fcd36b630b941a9b2702044a44d91803a0b84113488da512191c4464d7fa1b2084c43746358c6a20b26bccf47074e3d3205fc0bf090e534c17282e1003a02bc447807d010216926b0c00f00324aba611c21929f121fe01c93368cc7066c8f443c1856e05aa05fc4871ac2068405f818302d102fe43f81a1003a308c05f8b9d028e0f041dc92c917510f063fb80bf90fe068400e803f090e43dc6b08c230cc6048c1e08d79017e0dac1e34d7987e221fa1e0c01d015e0f0402c886c90ff121c7d048619cfe21fc827835f1bb90fee43083fa9ac3121c2a54d5f832a2e2a6adc3c906de0dc40304d558b4245ba6a2c6750c3e2f1a5bac67b16e934c602f8ac28df736fc37d80731a4f092c6ec46fb849a1bea691c4e11a450b0e09b82c29a4713747a74d1d84f23c7a686ccff1cc10fee1fd90289a173e140f68fbc99ff38c40f68e4090c333fc4308e31074e3e1267fd04719c30e9c730486183da39041d38fbc8017002c430427f801609fa425c00b10952e760058b9c8173002c05c4ccf8016386a65ec00b1b71237600588dc86ab002c1aa42a780160a9a65ac00b203d01be005806e9963002c92e4caf801648520dcc00b0371140600585009937002c8fc449b8016126a319c00b0c650f0e00583c2898b002c26245b1801616c264cc00b2239323e0058f18884f002c213462d801618b2645c00b20c5321600590c698f7002c74d4bd780163d120b3c00b02cd14ae005852a978f002c80148bf801622fa2a4c00b0a912ea60058f289243002c4904b938016364a5aec00b1ba92b4e0058d229587002c6d64ab1801631ea553c00b178d017e005805e893b002c24e41078016041a0bfc00b02fd13fe00584fe91a3002c46848cf8016233a464c00b11911636005858c9183002c460493d801649b23cac00b0f29228e00588a29113002c44447ef80161fba437c00b10dd08ce00582328bf3002c2fc4675801619d20c8c00b032124a694783f528d5242e12282511da923961298072917b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec21687ed036e17bc401865921fd10b633d87d510024742213c1cd115d0fbe04f866287db1a141ebc0ab0cc50c4e0bb831287a317aca3a43cd8356045490441dd89ea07721cecc090a7230121cdc52b07121a5c1ef439783364c921b6c90902b10d4e2388b08869f0894057854c869716f415b860c868315cc33a433fa0d60d8470043238bbe3d6a18fce7706be35d218ac053078d0b061de88a6844f094447241bf8fba28d421a8a3081df00747a986470b26097c16c823b0c8613b40df811b050a2374160823f01de04ac0d5817b0b36089a0dfc4ed0b260b040df83230ff20f8a160c59304be0b6411f823b21e613b49d5864b037e0b0408d80130eda00840df83cb11aa387a0f3c87103cd0bee85b908c8007081c001831e8467175c119403b807645aa10bc03b2181074601d86ce82eb00ec0ba41af80761ad209dc03b0f89046e32386430ce903ae10b8c8e81d346cc733405f80be07a204cc11510d901fe1cb8d70805f00bc428403b807601fc67280e90132046c01d807f006e1254248849306b603ac1f783ed000e12cc98f834081d701fc04c811b06b600ec01b849509261e4c35586a70eca12c419f40e98132046c17d80e9080601fc6a086c506b632046a383790275026607580e9013212b4255807f064a0ee41048c9102fe13fc6ad8ad28237046c03f413b813203a4255803b21ee0f4208dc03b074e34d204cc0990276046c01d41a5803a0f9204cc099027601fc01d848f07360e9c04f81d1044a06941e581af1399074601d8099013e01fc1d3813b05f6124c247801d015e06944f183e5068e03ac1c28d5d09d232ea04cc13b091e0264062c01d12b9026601d807f091e04ec1d3849514e221642498a7b01d200dc18a80c5013207441f280eb068e11246698d491a6a1aa40258d5d06f232220e8c03b00fe0e9c1cd813b091e125453883cb035e29920d2c495091e29c404f89d8827703a409d81a5090201fc01d8491091e307c1cd83a7035f34fc1dc8d3506b635420d2c48129de123c248849318920bec201865c82771254248848f1876120407440eb80fe00ec1cd83a71a7d03a603f803b074e0e946ac407f85f604ec27680eb06b24bbc096803b01d604ec1a58d4f00fe0d6417d84ed080e4bbc20280e903a2452a074c359190e355c1af839f1a660db469e407f80fe0bec09d84ed080a00ec2488493091e03a462481a514f6027c00e89e2834b4f6424c8e2881d304ec17d84ed01d60d643b68015001e101c9778405007603a4333913f034a540c08d41a588ba11640c0838506a5046e248848f1506027c00e89ea81d304ec17d8405229501fe09d82fb09da03ac1ac876d002a004420392ef080a00ec248848f023608940d285fb00fe06bc2ca80e926ba2a0c04f89ea835f089401d8493091e278c04f8fa114f5069617d84ed25de04b208dc2fb027613b4075835925de04b409d82fb09da03ac1ac85b90b6a16f43b680150022101c202834b0076124424785fb00fe06942ca935d01d2046c62e8c59172a23c429c880681d316540c089290b5e03a422d41a58926123c6298c510a72357203fc2fb0b7a101c20290ed292601fc0d7817702f210b403d81a486970bec09d92db0696180c096434b90d203aa09dcd250276346c1d4803a8277349466f80eb007604ec1a58c7d06b214ea1a5c3591a3e0d3c1048c9107be346425684ab06be228c0838d10827703ac01d813b06960e84689434b8772344468c835f01b231f209dc0eb06b200ec17d83e5027611e420181a507421aec68941a58922124c53c809f13c104ee1ac848707c903ae0758d25007603ac09d81a5079a0e741eb83cb0696124424784810916317429c8c5887af0e7401d80eb027606941e6848f092a124461d8d250752120468d439d807603ac09d81a5079a125424883c907aa1224692839d187a14e462043cd99860f341e483d707aa1254248842714de29cc69283a90a72346c23d8a76884f0bec24a815b013e346c4ed864b29e2277a1e6c4950922123c1e68c3b1a320fd4a6f8d16879b0f2c17d848f079a2a2c69283a90a72346c3258a8e879b0f2c1e682fb091e056c04f8d1b13de192ca7889f2834b04ec01d8493091e06942138a7b186a0f3404f89e2884f125424983d7079229b404f89d4834b04ec07584950922124c0d28427079211f461944278922124c2478c49186a120c1e58c5329e231420d2c13b01d6346c0d283c9034e36dc0b4439d88fa051c0d38168827703ac01d839d0276346a1cec39d0076109c1e8c495092211e45318c1107a2027c4e54427873a00ec2478a65013e0e8e00e89cc873b1244247834b090e120460f434b81d6346c01d813b87523492075c2fb092a1244249848f09da03ac09d84630746109c1ce8c1f1826306c487858f028e1644191816906963fb21cec46326ba0bec1b4839c884f03ac9ae84950922124c0d38169028e109c1b483c916ce4b1c619442785f612442498c19080a1bd487b43a381d6118c9ae82fb0922124c19983a3034e05a489181470792251c60c43a3866603ac231935d0922124c24783a3183e106c60d43a38666118c9ae82fb073b251c0d2c4630076196c2488493091e312461a814707520f2c1e6816918a2278c0d2948d17ed04ee17d84070076333409d8d3b0742356209dc2fb09da33b464183331a5e) (ReplayFast.packedGroup 6 0x1d449ae8bfd0b2a0f9c94291a88fc302fc16b8bcb03423a945d6848108062ff4a6a804d17ed1f1605f81a129422fdc2a5848117fa04ac08a8bad05ca2dc416b8bcb009a0a5457247b185ae2f2a3d0cc09048618646038e110ce6455c40088050fda1d442f792c51c2e171c5fb83e722951e6623b925927511e4e7c08d731bb637fa3c8c01d015e35823bac1730cc51dc64b681cf13051dbe0a382d28ecb028c10c4763817e06923afc2c10a391d0694191f08e73067c0ce89c28aa7154c47347238c5214ba160c37901b1035606a82c0801705dc005427f830209fa28dc5d51095123e3ba851a83471a240d141a7834e123a119c5b904651bde0778e9889ff089427f45f7848617da06dc12301b51ba617f86e88bff11b42ff46f59a16411a371c31f1d1503fe29580fe8bcb04542f246cf907e4282191c3231ef51b1617c828503d1092612482551d391a8635090488d77076475381ed1d7d1ad60398dd9048e1bea086c01d1556259c556810d1576066c33f89fd060e1ab623b92448d53087c96b46a786123982350ceaf1f0d1a4600e80af02920b3a32dc90b1b3d1816749845701050bb605486ec8387181458d81c304462c5c33d82ed162602fc507801d12f606540e1869d0cca2c3429c91bf0d99190e7f9945e83870bb458987f90385181617687f91625070e0e182ed162602fc30241c38386283c17680bf1625070e1768b1307aa2ba43218afd044a25ec0aa91bf05da2c4c34d8af5043e2a8c8f386d10f0a070c9148b050e722c32321c2ed079e2c4a176c2ed0c862c6c507865b15b21a4437582dd0fb91a4657482ed093e190c8ee92128cb70bb424f864323ba0b449098ae88c870b643214651a3724ab2321cad905da283c09b8643003a25ea321c49f0c86252c1768e6f141d190e1768a0f044a25ec1118ae90d160b6444c8ad88c3b04e473742ed85d22c6c3218b170c3a088410d897b05da2a8a30ec2e90c3a2c6a323c4712809190e1748b1b044618762798ae88c1719f4a154605962e2c6c5748a0f0c07065c23b85391fe6477a2efc53f0ad516d6069805522d1166e1bb8ced01a60f7c3a384c109da378c02c459192222dc22c7c1cf0e4505fe1dc83df0412324425684ab02fe2b4a2b4c53916e9156612a82531d5115564618e8a8a9f0c1c8ea81a2883f065c0cd895080df190c3238ac300de079a1b9c41f23ad03662bb80d906e61a5c1f2447b932e2dcc5b78b7721722dc21b9c0d90a9e15dc7f187470cca0f841c985550b76180c9f2837308f515562a780d90cca15dc7f1874707260f842aa8e390c1639ac736455581b215dc2a794b10cca3f8c3a3839307c20ae4896454f8aee03641f240318d2a3f9a015c031193a366c0158e248a9b4e742aa8559002d00d6a6983e4806742b43ba851b25b600d475380331c6100d601c80351c3114ee4d08db508662672294c19b06021d6c36c91030ebe2c8a28dce0f1c4a00cc75045198aa6153c2a88f8f27e113fe2a98551278d13d6804921089d319fca7f808a898f185c93e44b3826e49f2258d2f70c1912be092836b803a0daa18ad15f1c0e0acc3ee405980b20c5224cc11526ed12560d583cd1cd62b2a0a4c07d01020522249c56722b24552248c6ff1062295a247c4872501120e402873c88fb015c069447b9cd60f1a230c697199d10be2918dd1207e10bc6769024885f0c9472e442b879212ba1dfc09f033602ac44f91e086a71ec478d838f28e21dc40c84327885610bc20188ec85ef06b496142d3822e48da00ac0150be108ce3468b2883471a1433f8c6a802b0dd400a833c82fb160c0718460802b0bdc302801506ea13ac3b6857702fa3f8c28c886f00261d040d182b7061200441758e150726007492683e0834743dc16b83e5034644f200ac37509d61db400a800f05a613ec1df8cf50466146a169c375106a0dd4275876d002a0044193833d0d1a21bc1698b290c3a0e4a193c375003a4e143c842d38a920b4c294922f1fda0f82017c257044e00ba120ccb5191508be1938353161d083633790a283d319d416488ce83533ee49c581a8836b06d4236888a836b20e461240b58d5a49a405a416f990a07a2080c0a901a246e491e40b592f6270c14c89b0812f025c96d8e60812f076404b8405005e040412b840125b61ef438280b51a29040604b8f4d08020ea47a44097a5b6076467684ed005e3d2c82383a9012e40dc0728cc0812f33b420084db25b63d2c01c8257039605bc81c402f805e3bb4825402f805e0dd4824402fa0920764200903b2096039418d92db1bae39942758f4f007206d46918577106e3e8c024802f25f61bf438286a10dca025c08041d99dca07641068ed908c60dd427592db080e15dc70688371d3e360c49f80731dc211f475884e525fe1bf43518ee707423b741998edb06be20ba106cee7074e38320ecce0d03b23b8c1d28ed883b307642bb8ee483b33b947738e9f1c1a11ec24183a11dba0ccc76d83170ca21bf438486a309c206d42758837102e4b6c75880131b06076427a8569045e08342638ee0845f099485f852525c61bdc15e822f0af6090476444839dca15dc23ec4eb106e4b6c844447b88f6148c6c1447b86ee373a01ec213289900be270802e806f073c3f3865904ed00c601b8031007a35a222dc68b0cfa3daa22cc65728bd10b621a908c836f)) (q (ReplayFast.packedGroup 6 0x3dc87990f1126632d2270c4e103951c2e3859370905f19bc22e8f131fbe430a3afceeb0ebe373240bcfc71c8e0e9c7e545318a623d32405c251048a3b5a0a9c08511821d1c0a94803a4ea0f92393cd791c45083e29c826e82eb05d4393820e900314e4238826e8ff7151c0548fe08feb030493947f1814e51921f0c01d07c11f863f087c509a604b23f4c47929a51f8694f87c58aee22323d8c01d015e019410580f88f431a6c8b1476b8d0617bc8b984a68bfb22c448244f79a1e1fd465c44eb8336065c4af421d8156151488a91e2837b36141258dc0823b04741718866823b0b9c08e82e309d6130c26081bd043a22d415d828104262e4c209421d823a087410f82b30a390876173811d05c613ac15d85fd04262e4c27b411da53e15dc173851d023a08741f2851d090a45bc95d411d89861a348f5876b023a006c16c823e8e9743cc48d4725832a0c04389c75b0e1f1b648aa46fb88e63ffa37cc11729f91ad604f87988c9f193c32b856a8d63098408d82ea889b3c9c22686b124011a4e5bb87fd173d19ce3fe8a0a8c7733548a28b5c86bb371c1ae8ff68b1f151c2c7463785ce3b1a319c0ab0a8a3f822fbc3790ebd08e611c88d0826b18dc09a8b110bee2c64319801d12f2086c55080a9252918de31985f7163218ec5734633941a18cc0e185f7163204d458882e115ce0b9455b85a7054218dc37c8b0309ea2c2a31dc13523ee2c42319c5f7163200744bc81351622067430587b90f7e1b5c3ae8633141a027c31d911715cd18ee00e8979043639a45504633803a25e409a8b11033a17dc58c860b0f7e1d741708ae703423a9456488db05ca2ada2fbc13516220b8c573868b003a25e417482d9141a226456b4135814e02fc3fc8a0d0bee18cc5858479026a2c62319c01d12f2027c57384b9163104d600e85f715ce25e43198ab7026a0b5456b4135813e04d2319c01d12f2027c2fb8ae729a6070c15093a9134a1d6a2fbc01d12f2086c55080a90d3a458ca0f8463247e2c2a2cfc5d30b3d173e10d8b3e89ff32549668ef0847308e427f8cb08b83179496b459588724fe22b4c1c30bee433a22ec45d2152134e2bb875e88bb0de4854445989c242a2204c4571d250e5e23b88b0811711ac045425384f23c7c6bf42498df61ad4129824885a7468c7c3422fa5ae1b142f24181832a027c2b440fd854a2244182865929f5029e05382e901f7029c05f80a711f208ba053c01d014e03f4508846b01f6282207ec0a708ee11b458780fb814e2a2423180fb1422492c4a68a010336110431d94d3035a18e40e18a0d0a7203f496c8ea309a65034502875707921fb43978a0281fb28044fe8459115903ee22080a71512118c23b897d0b2a065407e8abb24962baca69863903862c6415080fb197103f60538a89283e029c23b897d151211042ca846315d6534c0d6863903864b6458c8e79101603ee639875715fe1fb41e4872f15ed029e3fc818105c6117475e801d05ce0b6456a8137156a2b944bb809f0c3e220c2318233038643bc342925701fa03ec053868f174a439c33a85a10b8e0e5c1698af1043e0f2c5a091e0814f25dc442888116224b443e080a5014e10241698b2688bb06043fc8a0a8303118c24f8ecb08e6173c30f818107ea489422e8405120111763268693220228020c0c49f0b9e187c0c0864d22de1a4c9088a01244a44020c0c61f08ba05dc0c0812b0522173c0e1801d129a06742d085c12852281c18491768b9f187c75642d38ce6007423185e70872173c4bb870f1d7a3ae450583f524c248441698b15013e4afc330866d02ee060c56a8633158e0b8c48a90ef156a0aec45e470f8ce6179c2e784630ede0ba4117467388c6534c3fc80bf038610dc339846d08d62842339c59508ee18ee50388ef1411165658788ef160d131e88b9079174104ce33e86b72529013617480bf11f22ff409987c50522068460484c717c60b945b8804d175a0acc6038e110ce601cc16b8bcb0f42118c940863b0496165231dcbcb21f637643a4823f0fda0fdc9628bf68b2b02fc1598c0717c62b9400e89bf00da2dc414881a103f61c3c38987450fe243ec79592c50452171c5fb891b258648c4209404d817e1f141728b71181223e45fe81330f620a440d080bf0fd2013493f8c0717ee1d3408b92c329aa01e43a883e705fa444470b44c7817e302447c8bfd02661f1414881a1003a02bc16b82e517962dc42638c071d4a2eb4572804d24fe2fdc3a585d7022e4b0ca6a8ecf0e4a44cc04080b9299224b46024591a4fe2ec439e44c7817e0b5c5e5861705ca2dc40d087910f8a007405787e9175a0454885808101721694231848122ae2ff440287fb0ea21d1470b86bd21f60f9c5f68229110d04ce3e28291017e06842d082610266301c263846302ca122c240840718121e243398bfd0c2a18ec40087fb0e6e1d142ca950302522fdc08a8bad05ae16422cac0bf17fa09845b88b9d2086352c6fc824b05ae43ec5e544c7817e131c1748c08898f04cc3e282610c5e1e2426381a102d2051494088190306415c130801d015e3e845d480b9246213b467944c7817e1f140d08169028a2f2c099826116e218bc82b8bfd03060a4496180b917c64a143d04133817e1f141308b710522068475282d70b722eb45e58c090fc205a482b813317fa131c026874d17ee) (ReplayFast.packedGroup 6 0x2edc14881e083e30a448648bdd03e249ec9fb41f1844a26dc0ce84a91b2a1ecc0f8911f236a08ee10f8b3084074d6c74841e1a76240ac93d41b392de0a944e841a9a3ee29a209dc63917c100ee054813b00761ca413487e681f306540cd8a4e81e7113c24640ed9732440a05dcea3013e1552027c0e5009d00d600e83e2806300740188023006900c607682b9056e00c4011837506ee451c05d8fdd294a3e8441d40bb803a008c076836906ea0ddc19c80f3025203e4013803129a602bc19783e319e222ec05d811991e2504a07cc3690c0217ec01385a106ee0dd415c82b70522008ca698325003a0ce4079855f114606a42f9814f24a6184c1be8e8f0d2614e4359867b1d6e03e2079c5fb25e103b6076812d0f22034a076c01d025604b402a885681af3c7c32640318046230c752803100c60adc82d4063825a4b6c30640319d4a16f4565402f805e0762011c02302f6230a011c063006617c415b8023002a0acc00e80af01ae03cc56584d1098616cc9ce8e2b19da46f424688bd006204a41f2832f070e509a06bc0d700c600cc2f882b700460acc87894d50452005415c829108c60c9400e80af032606b41f283e306d2101c9ce88bd06fa0b64246832d0c4e38ac33b80ed023207843fe83010eae1d6c39b878117760eb429c81b283c30e7425387b50ef60eb40f08fb71389078629c8a590266270208cc01d102a04647cb81b3951e027c4f94119803a03e43fe864324b503e600e8f9714ae027c4df40ed8be61a4c29c86431f2e2dc206bc0630be20adc011801505660ae411d85b305d5018e2f882b700460acc0d082d7118632c2019c03300360444069910b0066004c20380151fba008c34a85f1056e4e7446e82bd0c0e17542e9801b117e034c08881290326008406e8561003a02bc462806306b20f2c1968e2b209a14842f882b7004647cc00a822905660ae41488463003a179c119830d06fa22dc06b80ed15ca2b7c500896d15d6405c94b40eda4260c045058b150d5a25da06bc01d105651844298187099e0224101871d217e1e8c3e5843f087a14f4909860b0f6e1ecc39b878524e23fec09989a880c7101c00a8fdd004617c415b939d11ba22fc06991f3056643c4a6a82b90522118c00e85e707be0d543b683c709b613041c9823300c6218c086853b0dc620ac1a8879c80c743c422082bd0522007403186cf0dc6035c849882b0dba427c18d8581227239ec68085330d56027c41e84bc81af1d0c12b80d7023224d206bd461030e0224101871d0f2e44e47824063803a3ce4415946110a6061c971871d0f4610fc90989b7013e293a019c695004617c415982b70895008e20380151b5217c4446801d056e101c06b8695002a008c0d982b908c600cc07680f9118e0f3c07a806310a506ce00e87f90b3503e600e85f1056e005401182b90522118c01987f910c6018c37140ed806617c420380d70566025610f88b88067008c00e85f1056e101c06b801505660ae41ea803280c718bc17486e724261e744d0403388c603d47ee8695079611fc174821f05b23ba46c48f5510a6027c9098a348047007405785f1056e101c06b8695002a0acc15c829108c610047ee859f00660f2c1ea836906ee0cbc196914723e638ac6d480ed0f62008c031809507163d5490986931b122e1c5928b950cfe27e2076c21f1dd100ce2f882b7080e035c34a80150c0e17547ee84010b3e0ae42f38033017e0f3c31c883b1e36451c4178e5a806717c420380d7002a1a54a5383df016e00cc7ee82b305720adc14884630bce39540d0816702ca34c449081231b52043443194611056214c41f8743121a003206bc5f1116a12bc8f988b5080217c400a8fdd111a0074057914701da064c0bc81a1035a03e41f283e3115a0c5402181b30be200547ee801d07ca18bc1f183b306b20adc15c88b50066451c20083330522118c2f3847f059e36a41be83250be6035c1d587790f061e9c3ae940d1b31035e00e84cf01ae150c22b86f10dcd035e0f081cb224e035a0f0c1e100e63dfc7b484171eed07862d587df0d460d0c06b41b3803a0f8c1f288b5002a3f74200859f066617c4057848d065a189c0d981e106710c5645f868d091a0cbc72f40ed8be2223445685f1056e0ae400a8fdd025203b42788113111a22fc346801d0bce22d4199831507c636a423182910be60f941ac8401006612ec2c584e51af6368c6ce84171b41162e0398dfb1be6105c6f444e58b161f9225dc3b306b2100425d80d700960d0c3b987070396116627284588977118c34985391d263c4c7ba8f7d09763d9a18ac0151b520c5245ac5f1056600547ee888d003a22f40d686971186233c8a388b4919f0ddc17e917e918700740c191f306ee00fc46048bd803a2efc1f2837723e50c560d6922f062922d66988c22862b00547f785d5017e17c415b82b91fba223441d85e70306451c18a88ad84320ce2451d1911569227e70c824b1ca1223600a8407273917c62f88cea911709ec565488784662952442c0ff03e5220e1ac817f10c1220611983ff0f5121c6a1c856690d314e460747338e66522a433cf831c5e0e9c7ac485988824ffc4198469142121467c18e33074a3d72425c66f275d20e63a18f7a8f4b24cc2cc81908f3b027c51a46e7817a027c4cb4417882e454c3ce87a50d461b9c0008344906f))) (q (q (ReplayFast.packedGroup 6 0x1e9c3fc8223017e293c5f4801f0275050e097829104460e02097c08b025e088c0a182e917d1050e0978223011606a41568b6905662f9c00e89b701f22f8c2d3942917be06a415682d7062d04be111808b17c6293c09786d70f7206cc2c481428367022c946831d17d1050e5f391e506624fdc9308be0825f022c527801d17c626dc04f823b0e19022e045812f052200741598143079e06cc4ab89c713a21f343ad87510ff2274c00f8639139506ce0a187f90116050c09782ad0522066c180875b003a0f3c15986d906da1a1418a81b30b4e066c34d91630c72118c274839714c506ce1cb8a2c828704bc159808b0522050c00e89cd14ca30a43e6875b03660e5c61541b3825e0acc0a18c290522022c53287cd0eb60bfc2c4801d139a02bc0d98c1f003a273423688b083671a3c3178b2908fe16fc5d283730d96046a045c0bf028604bc04582e91855022e05f82b318520a4400e89cd033632e43aa87c9055a2dfc2d3808b11f2307a097c1a905fe04bc2f380d30d0a0eac0a1801d23e247ec1e381cd0452066c65c8753223e1d140d98a6503a6304c8da839c83a7066c2a8809f0cc605c43cc8c2b0d1e074c33a8bd30c260b0a0d9c3cf036504be1d581430582045409743ab828600742ec8115078e0eac097c12f18510f1e08a812f13990eae0d482ff0bb2034c0a1819b036632e41e7875b14ca1b6416dc52322a906a608a81a8836704541ef812f835a03240974143828606cc2bb891c83670eac3fe84630286007405781b305b62e9434786750c3e46da16dc68f05b615cc33a861b022a442c042881d2462046c20941b3833e1a2c1d583050eb61eec0a1849f0bc6468417481b287570bfc148838181a615dc8384143828604541d58291035303ec8ad414382860074345831523ee127c17f80d303521ff491c8435120e49845304143803a1a2c18a8143120e484a0a1c3ab05220074345831523ee127c05783c7028617641c043c7a0ae118c909414385fe050c14c8a3e87031a5430783810a1e142c2b785af0bf10eae00e868b0f5e0c5618a89d285831a5430782c102590e7610f8b3a86e70c543fc83de86db29a41768c14862f087c0904315862a2bdc18b8291053e00a42ed8b84862f066c182875b0db20c5c615836d0ffa309447c8394862f0f3c05f8c1705da29aa18ac2ff01a60c5418b8c2524a20db69808c2a862f0c5461882ff01a602fc61592390ffa20a4231876e862b066c17f80d3060a1d6c36c8a6b013e479c10f8b3e861b3bdc180819b13a109a627685c481f3067407c80bf17c508963f088d2840747b49f541eb834a0c341018be5017e299c0f58c21044311bc112420384d207ac61092b914ce534c2318485185e08945f282210406027c4e74225832e12e426383a1078907ae112847929a6507c05f81eb17c908966138317185e0c545f2822502660b845334317862a0b8c5f24315984e0c5461782e911b2299a18ac4f3184d089600e89ce83d70c54533414395e22b74766921281f70b5c11181eb0192050c07d80970aee373c72c83fb02fe3bac3f841eb8286089491880fb1cb21d1c6e782ab00ae15e410f81e68287050c03e8225015e02042cc81a1062d050e07d842f10d6040427182e501920ddc1bc82e907f615a2080c0fb0a260ddca0740fb81920894057806703d61a5416b802900fa144c1e58ccf1cd6364c306837707f616e410f80fb04460c6c0a1837d11f221dc909819d1532040456f41eb83420b94919822303ad06a65f381a91851013e21c836c805315dc25880c90d2a0f7c01487f70772089404280af0c1a453c28d88a5062616ec1b94029844a032434a874704460f7c057846303d618348a785d91a0e100c408839d12920b9401483fb009e3a1ca32439da29e1a5428d860d044a02bc1ce8627002d0e76450848c819316d40d692330626088c1ea83ab0aee08941ce80bf01760f940d6857300ce23040148e6b04322bcc1e383fb15ee2a6c4b78a0315ba19fc054809f01910f1e3d0822307aa02fc05d860d0806013e6cf85550e360fec0e386fd009e0e9c1e3909e8177089406980bb01690f960d68313062f39ac47b86a8809f413c7d2905d1fa23bc418b804e878f0d6c1d3907c875715dc2da940e873b0f540d683cf294215d21aacae51ba62b8a1a8c44d09190d3627686f6863725b49098976862b0c5446c8c26862b04d400e89cf27f630b4152831502e20fba18ac01d139e027c0cb8799061b1fe461742ed813e4952134d41f036209a49178c2e84d3308434e826921ee299a134cc2d0442273c13482dd170109a633c85a7013e357a101c4770442273c09c821b05da2cf20f8c197060d078600e80d304d20f920d9ca6914c2299421a894481a707845db90cb0522080c9e2830d0bc608940d9811524f252848b490c907720d3409681a10b12034c0f89107205d080e0f08269062a0a941014315a1962edc08a829104d20784614812b034206a41738c30861b2b441528bd484d32edc08a829122d107c650182a514d107865db8115052245a45db829103c207c422f812c83e308944db8be3033a16245f381e127ee12a43dc86d70f6a1dec88c87b70f362f7c5db90cb15ba07c42a880e5149e23cc03380d1047702a411d40e58b96067404f8473019e028c0b881730bda0f1c0af842106fa039437083ac83c3) (ReplayFast.packedGroup 6 0x107228ec4690866128c277c7b70e6e0b649f58ace8967073c05982e9018a120415985b900da13bc5d584b308c6191428e871717ea10cc25187b90dae455228ec57710de42bc5ff44b396de0a442dc868d22de193499d86070c2618842a48bc917fe12cc3fd86330e922ccc5f587110785144e1358dc489df0ba4062813900da073c2348484892316e49ce87170c8a0d6434684ef0a5e220c0428c6d19dd073e05982e909020acc1488bfd15ca2eb403681ce890b027c8d741cf96e2031416c8bcb24fe1d243a687110db207e488181cd039e2fb44578b34816702cc06d43c3884e07e2059c2e9018a120414883010eae1cdc15985b90aee02cc38b916f0786118c2fe82e9146a29ec52193eb05b22932240c5b90c1a15dc1ac85b90d1a50f43268485034911ee0928030878716e490984630bd10e6e08a87408683471437b42ed832a0bb213fc52b110909b62ae87f484d70de426940d5812203520bcc17904fd09a622e8e04849f211c23d4241814e21da11cd42f08ad06a612787e2828308e41e1411184b60902016c24f005903a6172811106f203a48a182ba81d3044405f81a10566144c19c80e9115e00d2088c0330f8a068428e803110ca17dc885950302223e6a090c8471045036e1ac81a481870d6405bc76300670b9405b80330446223a05bc14102ca2e740198223016e20d465392db010a030c17282ba818702fc1ef80c103523e6c16b8120816f05040b28b9d016e03040d0888907e231b406a884a816f06840a08165111231b45ce821f018500ce0a08165034200cc5ce87af043e02dc3cc4033828212042bb814105d20b5c01982690bf6442c2b9804101b618b41cd820a84d3050401986950342540c20791f3273a12720a2c579068105060d0881f017e3e840a082fd07be0dac7694141828a15dc0d0816904d21a5482b82e9028215cc135862d09dd09ae34a91d70bae14ac3fb426984d219841728223111e0aec82b8145043e048404291d707e609aa134c2e504460aec0a2821f0242223c04282e90342207c82b91d707e609ac336827d0bba09a42b2426b92361d2c40c840c828b06840a2816882eb0bd4135826d02e90bee17d870c818b1f2c37f80c50921230e18782130d8923068af914500bd077e0ef833a87a70f4c84648bf9cc244a4745480fa08242942f5909a8d33203c0b5c1711ffd04060b5810102590db634c836c917b37ac1bb884a83530ab40d448bb8b4e1fcc40286558caa455a076c13501da1b845058a05140224dc8e740ed91762bac2858aff01da476245dc8bb0d562b7c57280ab08ea215245dd1d923ee1d6c57d90510a7522d629c873d226a159a456c213067503160cd80c486c7022c49342a19f063c4446b90a6803b00741b140af815e0a82454c0af25150c5600e8314861b0074186431b803a0c6a275c01d09d5054e00e81528f4b02bc3d24803803a200a39cc01d0e711dc600e877080cb02bc032441f803a107a23dc01d08f513be05784ee8a9b02bc2a648a7803a494a248c01d092105260578148813302bc04c486d815e21b2451c01d1151055e00e815690f7007443d45a5815e1692446c01d1391021600e808490eb007445346cb815e1b2a06dc0af01b521ce0578b5688cf0074233486b803a24ea431c01d2555216600e89ac90af00746e54847803a3ada41fc01d243d20f600e8968906700745df4831803a44aa417c0af230d20a600e912c903b007480b40b5803a02d22dbc0af0b6d20560578d96829702bc0a54549815e1522405c0af11fd189605786248fcf02bc55347df815e21ca3e5c01d10611ec600e8874802f02bc00b411f815e047a26cc0af09b11ebe00e88c08f430074a3c4799803a4fba116c0af0459082e057820a818700740614797803a26523bcc01d134d1dce00e89968edf00744cc4747803a264a3a1c01d13391ca600e89a08e3b00744b946f7803a2592373c01d12cd1b8600e894c8d5700744b646a9803a26d2349c01d12d5198e00e894e8c6300744c04627803a25fa30dc01d132117e600e89828be700744c545f1803a25c22f6c01d13bd171600e89aa8b7b00744ea45bb803a27722dac01d13b116ce00e89868b5f00744eb45ab803a26e22cfc01d13e1166e00e89b68b3300744e9458b803a25ba2c4c01d138d160600e89848aeb00744f3456f803a27922b4c01d1381158600e899a8a7b00744d1453b803a25da299c01d13a114c600e89888a4300744c7450f803a2542285c01d12f913c600e89b289d300744d444e5803a2552267c01d12bd131e00e8952897b00744b044bb803a26c225cc01d13e912c600e89ae893700744fb446d803a263222fc01d1375115e00e89be889f00744e1444d803a256a225c01d12b110fe00e8962884300744f44417803a27121f7c01d13d90f9600e899e87c700744ba43c7803a26f207ccd21049603e2057c01d015d0eae6738f5c873b2be45028aff09722b7a0b6c16d0e590e06130878886e72164587883316110db63f0860e823b1f8408e4363826a2aec4b389fd03022aa2112c2250c610d76674880b0a610c5e12d8d1c85833c24778835b1df10a861b1849a847700747eb83e283a71a3c1e58d44836721dc5ed884682870a7c15081c2827701b490140f986ba3fa2045c01d0116050c1e78223136e2f7411180f9017e293c04f92550da2)) (q (ReplayFast.packedGroup 6 0x3fc014824f07be1e8486f805903b6015c63680850aa60a2c14d80bb047e3bac73083a507f6519214dd27b0bca097c677428ba1be015c07f80290f42076c042828b01a602ec6cf82c107360fec12882d902190a2e86f805701fe093c3d081db1dd60fec79c40ff849e437c02981db173a03fc130863681ff437c12783df00b215443d080530af22e7407f85c704460314092829103b60a9c14585a10bf60d8c49385551b3e0b0493d829b00e21f7449c93248537092c7f483a720310a2e12783df21be014c2bc8059173a03fc0ed8c6d010a3b1c8b782d90515093e06490df00a62e741e7869b22c6082442581db843e4bbc2608e7d21be015c636820b0f420a6c16383df00b20e4c0ed84af08361a844668d0d0052025c1e8824f11190b1e34d80c922c606b4332802302a60b541b1429b9cfa437c0298067053601641ef869b0192088c8b181ad0ff219941488b9d08c6054c1638da905aa01c420f85290cde1de41e283e480b3154402c429ba5de130473e90df00ae31b410587a107220e4c1e7841b095e00a404b81db19fe1a8446683d110621654219809f0ae9076e97784c118da0e443d090df095e025c014820b0726106c1e784db1cfa015c02181c326b63dec05388bf101e1b7497f84010dfa088c75d8709103a0a6c0ed44b3806603ea18acbe918561a2c18a4491809a295a144c2891c6d122620180f089032ac43c44447835a0bdca3e444386be0ccc83e44119bfa0d7c84d43b589861db2166c02308190a3615990f0850f081c10d8d7d03fd0a16135812c847f04b41358127a052025e04b812c81d7095c0ec4013876a0b7400980eb03120a1c146859705a208fc04290fc81d715c4009c22303621a7416e81270506004c0c193ab058e4d4c16684cb098616742c9821303ce364464d800f0eda1042009c1b105ba049c14182850d3a0644075805b0cd20b2425f84c903d243cc171801318ee1db4a589011082311e420841278362086c093442d813e14e42cc4127822a170409343b5844606921cfc679073e196432b87eb0bdd0e7e33c856b0faa1f4c3f687c90ca908363378409041a0e7c847437f95ee280c28f8adc846306b432f852d0462458a127c09f14d108c69a284c52a0a0642115c33d10c1075e2bb886083a322bc19d415182a20e4a0e7c63b09f6140c30741858272074201bc6d50da21cdc88f803682d7122c7d0412181222e72059c8a506e20bda038c773092228ac0ca8071076602cc5b98489013e04840e783f516ed036e3ef8eac80e32dac03880db079204860908491145504860598b7316e21a1c3b980e588e6027c0b58e6e81b702cc0d2877316d2035c05986970cca12ca038c0db00e20a440c28b6d16d21f740908b7108720392090c491145602cc5b98773216604840338492830b2da43ee843701cb02cc5b980e50fb6159c09081a481cb1dcc2488a2b032a02cc5b987bb27722dc4090809f1d1901c606d8b6b00e22db4a3681d680e3124451587dd030a0f242ae835901662dcc3b98b71085a1ee436b87b50ef644643db879b086a027c03880e4830b02cc19d40db96d6036c3ee8491030a0f245b8843516da0d1c08b841b06fd06163b984911456065406d87dd01662dcc2898231277219640c240db8ee6124406d81951455036e2488a2b0fba2da406d80b316e61dcc04f8481024302cc5b985390ff22dda06dc0b316e604845b840b381b602cc1e78b6a81671dcc06d80bf145602cc17686d10f4e18e479040db81b628ac5b880b316ee19f41da8b69049e4a32059c7f916e2036c51580b316d208ac1da40b396e21dcc05987dd08720564127c7b90dae1dcc1279154876b127c06d8a2b0ee60f2c5b5809f08e602ac7ff422b8cee1a0c33e822b0fba2ddc5b485b916520dfe1ac8773145611cc04f819516de14741e58b6b01560dfc2ff84470efe0ebc26f919508861eac3d3878b0f660ed432983308a3b28ac5b781390ee611cc04f91c916e512ce244877316e62dbc5bb8539092228ac0ca809f1556493c5b484b30a270f245b844b388d6083a248c04d093e036a244c77316e62dbc5b58b010f0a1f442448aaf16ed12263b98b6f16e62dac58087850f664cd45b8878f0db612241768a2a82c302ac0b04481a49e2aaa1fac0ab0b51036e5b880db16d2211c1e9846309162ddc91187b30f4e23e45b792a116e60f2c16b8b6b0d7a2d821e9c54b103e02e47d040db8ee6036c127c06d1555036e1e9824f01b50f4e0618b710ee60fd45b9885507a611c421c8b7709021f721fac0c306cb03ec096424f8ee602a410f8b1e839f11fc8b2407180e22da419a8b7116e61dcc423836516d60d1c5b6824f0fba073c5bb84751b7a4d2c0338b1f115e463c09641cf96e21dcc16c8b61026e472423481ce86cb19449a4424f886a172c92f817305f501c60388b710ee602cc3ee833511ea2aaa038c33516e21dcc4238aab00da34243ee8b710ee62dcc1ac83350d0e211c555806d06ca01c4a6a83e707ea093a115c7730d0619f43ee80d716ed073e1198b6e81af0b9c059c7f9090202cc0e782e914ae280403682330566393406b802309220d642bb81a481af28f451585b90d1a45bc32680d70c0e1884289822b1491073e11980b305d2031424082b3052216e40e784b3157e2aac57184690a3a2b8438b94d50aee0f9c09a8c790cae) (q (ReplayFast.packedGroup 6 0x4442580790aee00446f5809100b60324493826500f215dc008866f217a42a4a308279203206ec789409180b6088c03c80c9111e02442bb829101a703fc20440c98aee004404980230419024e2bb80111095024603c805b044615dc008869b22c64664011884a80f3003c1bb800f01e2016a03bc577002201da032c1371c9d016e096800f06f2019c00888bc805338f472183991c750046014801107960322014c065056e019415980290aee00440328223043e0f3c14883cb001e22e401980232036029c07f8e8e805315dc008855100ca1a54111821f079e0a441e5800f00b600cc03c8f391ce60244014885328c20e9c7ad809301e6395455891f481270e9c34a85b905b241b4468824d001902462bb808280b700442bb83b90796003c02d408b830620ea032c01104460f3c14883cb0066022c493806501220b9c18a80c50126034c5f185fd0745034e3fe81330b35024e52787fd14c90246173839480cb00441e58065077215dc00780910dc620e46f28e011b1a0ea420884070802515c367409180ca15dc0498090811700441e5808b055a0ee42bb8065079e003c371927b012224e404980d307523802069cde50822101c1b3409386be12dc221409180220ee41e5800f0aee20e43718065213e0ea484d840708021b3c84987d91e11019600883cb079e0ee41de8291001e087c2bc822b025e0d8c0208ed100220f2c01983cf001e00a4048820b00ca451c17386b91c7d02460088387206501e600883b90796003c0eb40118122004410f82e705ca088c148837d055a0adc03c8093001e0f7c17b800f0aee034c06a80f50eb61b643c680fb0cc6287450d8a3913f503ee91e8a0514be29d409d844a81eb3bdc181867f1525035609e8a0081a7034c06a80f50b563e4456f40f5a47a04243c786db05da1dc427440d595323e442fc40d3832e0c043ab875b0f361b643c680d3247a0bb429085810a624e2431840d381aa214c069809f0b65035605388b10be1034e429809f0b1216ec2de85c50d0a026621b88fc8127087c0488093010201f40a580988127024c2bb837d0446004417282e707aa034c10f8091055a01e415b826110a63ee407886b910560ccc32e80d501ea027c49140f590b216d408485f281ab031422d9213094e4af43d9809f223e16ac2fc8ec509d1026606a8b9c812715dc1be822300220b9417383d501a6087c04882ad00f2098423188f1081a0ff404980991fd5024606492630121034e053831b02ce282c57283bf15f50246096801101920d642bb824301a60d2c04840d3847e482c393409181920f54111821f00220b9c07d806700b2179412f8f0a8023024400880c9801e04b2048c0d3043e032407a8011012208fc1bb857706b21c9c1fd8cfa81eb14148f7409181a60ddc03383d50aee0244008821f044603242bc8667010201f40a581e7024221042e988a105d620ec0a690f111aa118c1fd80f506363cd40b3d213140205160998aea82430fec0e180a721de0c6c90986830196280207fc0a7009e207404f867281a7004409640c98122088c2bc8145178e09fc648845300f50246008836480b721840454011843e016c49381150022448c0d08191012223e41c740118446016c493811500220a44064838d28ee0e3ca388f1b099213040488353173a064c0d680d301fe118c246864b17260b6413e8577036636a44158f5510c617f40df40ff924e0a440a2857704fa0b3c80d8623014e09045ed900c81a7016c49380c928ee178c0a240c98446016c06480d30c3e249c00881450aee178c2f0812102ee049423f835922de01ec20290d5008603fc7f580a68243016c49380c90c3e05142f080d30d1e045459485b7071604a443a893d115103fe38d8fb90f264c3443340d38d1e19941ef40c98446016c49382eb1c2a18ac13e814481330484454405b84460acc02d809901920bac70a862b18ae008c06980f1069e2ac2069c695001e0f7c0d6857322cd032611980998446016c1598695071a51dc1c79471178e132426084d10042053455885d705d621cc011888080b70ba48918033034205a40118c91091223e41c694710902103a008c223043e3e5443e817900f209e470a801109921fbc02d82eb02ce415a008c21f1f2a01e413c8e1502f221f41118519072207cc00880190122064404c81ad05d6074c1ef40bb940a027c2f8407983ca444c0f14059977a02d4751845b0195013e35587fd0a7500a677490f903c5003e2598059007e01e40078285281d003e1118079019200a42598059007e003c63680d30176013c572821f0af215dc07f404f80ce087c2bc857701fe2074355804f038503fe1fd81e710960aac04140bb80ce12cc03c80c90052034c05d814301fe0a9421c868b018a12a43df875d0f721b5c10f81db03e21b820edc4d522aa27ea07fc7dd01920b9c6349212817701e40648029028612cc062806701761f74546859f22aa1b5c3ac83070cee20c416a8bd9026e46bc62d891518d102ee06282a50d0a029c18d8a0b248a0c1a03cc4b300b200fc03c8577109501e605d83df0aa2048c2598059007e31b40428ff1077a15e45ce80ff08aa4574464839307fe0b6403c83811d8d03fe05d83df077a2e742598059007e102c22887a9091902ee10f85770966016401f869b22c60f3c3cc8b9d0412212a02cc5770446) (ReplayFast.packedGroup 6 0xdf431582d51c2a00d40ab94070d8a22ba0c5c21f00ee05d46078c070e7222ac3da87c908e20b5c1388bce82eb01dc60382e914b60b6410f8687089e22645e74077817e296c03b8bcf043e113c0c087f9181d037605f8a5a80ef0b6410f8869181e113c16b8a5b072e1f6c2b3403b8a8e02a417a81750075001e1bb807703161b0c0fe83591eb63a9c7c3825511be45048a483710ec2001c06e84b50af63d943518343068a0ecc20a823a84ab3a9c12a8f8680ef07f403b835906ee089c13185eb241641b2131c2271fa901de0fe822706b201dc1bb8fd480ef0ddc13181fd044e0d6403b426383fa0d641bb8039044e18343ee826308b2072c90587050dca1e8c86d843d082a41ac82e85c920a641641d08e7083fb0a1c1ac838506f2398c0ec8067047e33dc3b487070ec242fc67d87bd24163f2c37a826904860d740448283057a0b441ce81fc850703bc974828321ba0f341754287847e0e141ac8cf70ed21c1c0ec8325074e1ef490588171cca092c2928e4b01de164c1c28359047e482c1218cf70ec242fc24a8499067643741434385847e0c943934127824e42ec8cb81d886173e7c1288ebe8597161477841cf81d204b206cc0d9039e08c409042c18336472c18042ab842608448af85d5059508c6091869729620aac04888af0c1208c440842ab857252c481a800e839f03640d6803129a652c41c182f7024204a40898091039e0c2c45741cf8aba218430494bd10de4a4415540d9825a1a5c0d68225039e0e1401880bf070603647758d9f0aaa0b041288779013e28ea1c2c12d01b24cca1c1c31b18560e145f4841b083e52c41c18bb8883f0e145f4841b18620a9457b441b870a2fa42cc81eb11261d6c36c841b063630ac05f82db14d5106e20f8c3108362cfc19e81eb0522166418d8c2b017e29ac0ca838517d21bc455c865909ee10e41568bb9112631cc60b87570e6e06b44578813039a4aa460e443989ba07ac2a18541063630ac05f8a6b1232166448b8b850b461bcc38f8287013e392220fc38517d21664148831b185602fc535819529a6118c2fe441b870a0e76103833a870b07ac57b8385057230c41588bb90b321c842e7438585ba2e1457b831b185616640f5801311d22ee460e85d1052a043c10d858f167d0e0e14c8af686ab0acc2ec836d123d0c6e24f8078817704d408080bb083603141ce8687083e16e406d86450c92228471c84630a3614443f3831b233a4bf43e18adf0cae151c54c838305b20df41c28355159d107e05380bb15d6040420d92130739106e05d81010792106c2858aff0156284409a8aeb0d12142c04f91e0883752c4a698697035a16e432288a11c72146c1bc88c111f6106610c833a873b04d4062853b15ca282c58a80db08c649148ea40bb820202ec1ce8a00817702ec8fb81330d5502ee05d8ae5073b040405d80c5026a029c29c8642852704d42a2867b0d5628040558195013e458205dd4d3079252c4317810108f202ec0e881350a8a0e7420c8ac507c631cc1498ab2883344ec09a439d826a28045c18ae2817702ec1ce41d18bb609ac1a5400f801e0742208c00f08f50ffe00788ac81db003c07641df801e077a0f5c00f03d50076007801c8477003c11d4031801e00c21fec00f09d50fbe007875e87db003c40143e9801e0fa209ac00f02690f86007841887af003c2a743d5801e229a0d1c00f03450f4600786c68783003c1e043cf801e228a1e5c00f10f50f1600793fa804f003c01343bf801e37c21d1c00f10ad0e6e00788328733003c4144395801e1ba21c8c00f20890e2e0078864870f003c28b41d5801e07521b2c00f126d0d8e00793d68653003c194435f801e23aa19dc00f06750d4e007869e869f003c51b4339801e2d6a199c00f16c90c7e0078b888633003c61e4315801e2fba167c00f18850b1e0078a8a854f003c5a2429b801e30da145c00f0add09fe0078568849f003c29e4241801e133a115c00f14b1088e0078bae843f003c605420b801e2e6a0f9c00f180907c60078bcc83cf003c5ff41e5801e2d420f1c00f0971076e00784b083af003c24d41d3801e11b20ddc00f174506ce0078b4a834b003c5114191801e29ca0bcc00f148905de0078b2c82d3003c62f4167801e31920a6c00f178104f60078bf88277003c53e412f801e2a42090c00f07c100d600780348213003c60640fb801e3182079c00f18a903c60078c6681ab003c62240d3801e2f0a064c00f16a5029600783ee812b003c5cb4093801e2d22048c00f067101e600781a480ef482c778405b801e1fe40d2404f801e2e7c29c8b9a809702a4052936e8067089c2ac8f88802316e42f4400f809e016c03c825b04c2012c00780330aee00444299461074200347b6850d12564242027c04b002215dc02d807910960ab404a404b812200442bb807910960da412188bd0cde1024106907d211e3e14025845908020c649d98f128067016c03c82b704460a440e1803307960f54053804f05ca03fa027c04f00ee2bec1f68ae480ef1a0c3fe8fff01562b7a019c05b0066088c2bb82910022212c03b83cf01a501de03c857700ee003c049805b056e070c21b803307be111c17b831f204e1c72049c05b006601e415b81c304460a443f8858b15ba280c1e78685013e0f5c576407980f2024604984070aee004410640798aee))))) (q (q (q (ReplayFast.packedGroup 6 0x311c04f80ab0dda04e4a0f8c6280e3007403882cf013e02ac3768139283e05a2038c67b032a007404f853907ea1b34a0f8c3e80c7169c1cf403b807602740cf80bf069e0654086831f079207ac031806d0269018e0cf803b013a02fc1a7806300e21a7433280950272027c8b18463032a46ba086c19f021a00ec03180710d3a02741d983cb24960d3c23c809f012a007c3d586d724a9067e0dd803b033e018c03883c9021a027491681bf04362c8a0dfc09d0376027c086819507e906ee01d819f00c601c492584790d3a43dc1e4810d145e158c519419f8076018c038941f033e04340318071013a00ec10d8a95119648b44fe419f80761fe4086806300e2007404e833d033e0f445be846b2146121c516821b1641067e04e806d00c601c401d83cd017e007408687dd013a14e424981bf0436284a086c03b00c601c434e90f700761fe451d809d032a00ec0318071003a1f743fc81bb04362cac034c0a929161f6c36c8ffc80c7043404e803b0ff2018c3ee819f00d252c41e48b5f171a31cc14c8aba80c7179c086809d00761fe40cf806900c631cc1e48b8c80d3067c01d810d00d2085c29c8249079228ba124c6410139085e0cf851f0139067e034809d00761fe40dd834f0d5a445a0a0c6170551043601d814105fe1fe40864141833e07ac10b809d033600ec05f94d302820d3c23182990bf9085e04e806d00761fe40dd819b0fba3bf44598171017e1ad41a7419f813a00ec3fc819b05fe067c3ee8efd1972224455c87570a7e0f44388806d03f222cc0e680a30831067e04e819f11261d643e7803b0ff22de406c419f813a00ec3fc8299017e52c406c851f1451050601d94b10671027604e803b003a1fe405f850f035a01c43bc86df028102760cf8217013a1f74127803b0ff21de431382f50a8e092416887970862185c410874284930c2404e42178dce1f741278747033e1ccc313419f8436027603480710a1e1f74124803b049e1fe43bc867b27521d5c3ac81630fda1f3c1f288ef0e861cbc3b783c9150e1582034c0bf007701a404e82630a1e00ec0cf82e100e101a601d8069013a098c28782170c4e151c174828284c70274034803b0332098c038821b0c4e151c17182838e6a1de2131c03b013a098c14182490ff90a0e04e8155107d098e04e803b23ee1de4119889d07c9092677e86e6842f00ec10d8071033e027417480690ef20b5c3cb80fd8c2e191a04ec0fd013a0cea0dfc9fd0e4228a204ec2e1037e03f404e82e31655027607e821700d200ec1708a1308ea0b4404e8b1c842f0b840dfc0690a8e00ec3438f6f00d200ec3dd81bf233d03f610d80fc837f0b8c2af40fd84c6118c01d80fd037e0554234855f0466035c06d8b7c837f03f41318463042e035c12440fd80760674131807100d21f7410b82e908c61a1c28a910108e6029c0df80fd1aaa484210bc2830076098c231847102aa085c01d42838abe098a138d14f0fc250f2131c03b04364674038409da33e1ed43e491190f661d140ce868724564b3c8bd874f256a027407187d684930ba406d8a2c842f28ec1e9831a81870d1c32e4069807601a403882e3018606ea105c09f0df5030e12782d105c20ccc8fe834e80d300ec06181bb239a1d6c3dd8068818700ec909847305d20d3a034c24f033a182a027c0c3294100ee01d80790e5201c4105804f052201a45cf851f146a2ad40808efc80d301c4394819b04161a24183875b0db2013c14882e905b628d201dc04f04161ca403482e1146a0b8c5cf867b042e0b445b1821b0c2e04dc592803b06aa2d6210bc20b0e522ad4034804f0fba086c59285470152522c3ed87d10db2447c7a840698e5206541708a34809f2ad40348249009d02b630b821680d3082c394807900e2224c3ad878d00d20cd41b7836926922e1c1dc884a80d31ca41058ab500e2224c3ac87cf015a2c943ab87110d1201a444a83c3170d08860e681f880d31ca41058ab500e2224c3ac87cf015a2c940cd806b00d221245c38427041601c4394819b156a2ae429b85390de2150c32c884911261d5c39b87110f361a24131807906b2013c0fb84e10dfa1c1438186a30f461f1c1a182210fba0aec07e8535022a511c885843b146a109404f87748443013c15988a504422d62131c04f04c6092455a4263809e019c03c820b0e5201c434487c1256e048c040807d014621b43ce424984161ca410d82b905622c945ac87210fb90896a59872e809f013c0964221a5522e3a027c04f03fa082c3ee80670e5210bc42f811721ba28d4a5081ab00e2027c3e0404f850a22840279046836307f4096414184420f92031c7f91dfa2aea00ec2b9003a199c1b6943c803b1fe434e82b92496018c16e814103620f24168821b079e0b84a5884631dd20a1436f83fb003a0d7409a853915b505061ba8cea80c70b740d886df0d3a0ae4a5887f904360b4428092b900c6050400e82250fc20fea112c2850c19050634e81b10572086ca5882d10282092415c81b10d3a1f8403194b10dbe4ae411287f905a205042d8835d01b2098c29c81ea80c70ae4876806284c7196c1f74255915e0fa211dc66f1f09062e43383a9272906260c4888a80ef05d4607844f043e062c52d8077245a2cda03bc175181e113c10f8077180e062c52d928d0f6a1dec23a835310d2060404f83af179e) (ReplayFast.packedGroup 6 0x7c10f836303e6027408b805f036243741af82a30456178ca369261007608d418a80650071017e014801f043e0d8c0f9827f0042032c11540218676045ca8184f501d20684040807d0f4a21b401083f9018208541c791770b8602ba01cc27f0156498493d90d303ce0cd41f3833108d20edc3d9402980f2007e05f801f0ff200a401c838308ee293a01cc029017e00e43fc809d00da105c23b84e4805306b401c806700521fe404e805f00da105c05994b100621b7c1e3913b0a7247cc8a3853f01d632f420c40b38ff200e404e805f00da105c01481ad00ce007c19e844f0a724b0c84f843708bd017e014801f0ff20e0c02f833d016614e425590a28167007c01487f90706199445a8be080bf02fc52787f90706166c0d686df17c20e5c2414039803e00a401c87f900be166c1c180ad2572293a02fc01f005200e43fc80dd00be02b406c405f81ba00e402f801f01661fe420b8477005214e400f80390ace1f6c3a8805f064a09ac6ff8de7024211e419d83c7115e50cc1f3842881bb00e406e92b909c9037601c805f003e00a406e826b25720c943fc8a5d0a72159c6f387db02421b641dc8ded0199037601c805f003e02ca01cc0290ff200e4607844f015a037201cc01f00521fe405f80390b360e0c52780ad8a72124a01cc0ad0072007c19e80b3864a4e9c041884b06b605fc83e83a71ced02b600f833d1bee00a409691991c02090c6d280ad016610dc90540ad803e017c19e80391bba02b42038e031b4a36342009456815b007c014803900be0cf46fe80ad1bee1fe405f8fb100ee10dc70080b38ff214e417b8bfa815b1fe41c18477017e293a02fc1ad006200e46ee805f0fc218f202fc0390fc20cec34b8029003e1fe4a4984630dbe048487b840f018215741f3849d1bbe175c29c8675082e2974601861322aa04e48dd8444807300a400f8085007252c43fc80d9035a00c434b812104d614e41a5854d00760be41d54039803e31b419e803907e20bf41f98053067622dc02f847907261824090405f835a0dac1064039803e02b419e8ef11eb606b402f803910264b6413c9205007500e602f83f7067a3bc483581231eb606b43fc833b0072090c12582cb20223fa4193800f2756041a01cc20700133bc401c800880bf0cf47ad8ef1007241ac3fc805f0676081c059800989c21bf438290bf0dca0414004936f1fa102ce19e833b040e3e948358f5b04860b2c80882bb19aa09948278e711fa21c2c0ee405f9de23d6c042805700be090c12592191fd1017e738906b00be3d6a056c01f067a3d6c11f8e711de20944835805f8676081c8978fd0805300a40f3801f03d61fe4084847911de04f402f821f067a10dc05f822b08ee426a02fc0290fd2079a014c0bf045604e43fc810908de09fc0ca809d003e07ac0368484803f02fc01480ad06b21fe47d883c90166017c00f8c0f1802113c0b08bf0803f051429c85670fb61f4c37786d90ea21e043e4872b003e027c04a8195019e0ec45f581710c2a50cc0af84cd2329007e2d5801f078d02ce13f822b02120c540f3801f0f561b5c1764029a9a6008c1e492b9015a1fe4014805f013e09fc20b85ab0ac60f1a02fc22b14ba29442b18a54805302b405992b929a603f404e94b1095a1a5c3d6805f067600a4109884302de1444391862509b219d2014c0291bf207bc26b826b1179017e3d68209071e0e3402f8557067503f63fc85a101fa52c40ae809f030a060409e83150446079c179810f103506160ca8bfb17e62ecc60180ab05e6043c0c24181832a027c1fa867b17162faa0aec27f082e16ac0ae83c681fb08ac52e8a5102ba2952056c8ef01fa06b405f87f908f2458c36f867700ee0f24056856d06fa0604272821d14a102b60c08a5d14a6294452485cb0a8a0bc40564181828a14e423b90a30fc20dd42094145882e02545f940fd835a02fc3fc827f0456042404f847708f21b7c03b83c9062a02ac07e85f503e103f605584770ada0df417688b105aa1b44402803b0f0a0fac8ab409d81fa2b9405f80a701fa2b943fc8aeb026a05143558a0103022b3c16a809d0075058630a8160842f0b9401d40fd826a051407e82d705aa0b64500803b15d6169c49740fd959e04d4355819d042e0ba407e8aea842f2b3c09a86ab028a1a0444c8a00837f0b9c01d4145842e0c6c10b81bf15c2070c355813501760a4415982b7157e00ec0a28a0103420b5c0138031159e4fac39d87bb2222467a0a2c1c301760adc01d82b3157e0a443558217037e2b840a286ab026a036c23184ef233d085e0268ae50ff22bac11883c9042d08c60df8ae103862b94a588abf0ba2043ca6984630ff22bac355804d140204d4090809f0a72226c4578399039a0df41d7877d0f061cdc36d82771c2645520dfc1c3114a53540df8ae5035a52c4a6994a1056e00ec87882f704624df42018da8842f0a4c56f41bf8386229419a94d5022e10543558135093e1a1c0ce831b068e2b7c0558545058a4d9403384632216036c48941bb9a0e196c77540eb867e427a019c0331e9a03ac825419fa802240a0b4c3970fb620148e9410d8dd603ee16e803a813b22c429c88050e5501c6925846300e2492c23187f91162027445d80d4813b492c23188b1013e1a743fc80ab0dda04e433288bb01f5025617691591f7501c600e87f900e2)) (q (ReplayFast.packedGroup 6 0x8403f820f0c3a297203fc19d06ca129c3da87c90f661e9c16b8027081e0f9c70b873d17a1013e0168039009a0d9447c8f23009e04cc04f820b021205c48e4404f833a3c8c1158a5d0a721cd432b920e805b00b41e3804d11f202ca016c02d007201fc272809d0b3610cc22f81a1009d027603f84e5009a105c010827f078200ec16b81a10d523a942c884e880ff02ac026c03900420ba402684e505b21aa411983c70c3209fc2dc841d07ce0b343d4404d80420ba401c804d00fe08cc0f3407f910e1a1c072404d80420ba401c82e705b200ec026822b03e211a4458874d24fe0c74111404d81ae1a1c026861d149d013634380db0fbe118c8cf87b324421d143c28b010c3a292450c8a5124fe15746d88a3c805b007c026802105d2031401c802d04fe4ee417382d90f6600ec354874504660f1c87d927f0452460c274402d803e013401082e9018a027401c802d0c5e119425187b30f721d1436b80cf013e01fa04ec02d08820084026801f05d20314317803902e2393425187b30f6a1d1488c92cb00ff02f416c8a4924fe0c7451e402d805a007c026802105d2031401c809d015e035c2dc862f0186187ca52846309461edc3dc87370dae033c04f807e8187035c0f38be1211a0b9c16c86f9063a1edc01d8bc917ea21145d540af8042013400f82e9018a00e404e8171015e079c52a86871cdd02be06b85b90c5e187ca52846309461edc3da873722324b2c03fca4f017a0b6437c831d1492294c51e829527d501360808039009a02bc03f80c303ce300c52a8f3f02e2031c44b40c386ca082c52a407f80fe042401c8365003e02bc062804d128212943d987a70456030c5d0407f81fa040401c8365003e02bc062804d128212943d9878501ba4d245f9831b020a0ee41b4848d00fd0416246907481bb00e406e80af14ba0d9400f80c5009a250425287b902021f3c3d9878516020cd41b28bf30c120df4327885a8203105c13f80fd8072007c057804d1282123429c909c815f00e41b2801f009a03f423384a10f6a1f2420b83c70e7a02ba07ec0af0052013401c908d0f661e143d3810101ba300c4988b0117e604141be80fc820b4a6416b8bd0820302bc01c819d0e6a14e432b8d7681fb18241b4884e815f013401c810903ce0e4405780c386fa007c01a833b02ae03041cd884e815f00e413f819d25621ecc3d3929905ae07c202fc06d0199013601c831b0676013401c80fd015e019c02f822b1e46030a07ec0af009a019c01c8a5d00be0372057c0af00720d9407e8109082e1adc17d40fd807204cc05540af815e0cea06ec3650212105c59c9221211902be01c80af01663c8c04f822b14ba030e29c93b6816702ac27240af809a019c02fc1470042007c080802723b6008c0e782b3273a47cc10c80351b56466a026c039015e013447c822b00be4232057c04d082e139401c82d70d52185c13f85391aed013602680ab882e09fc9338038809b00e41b280ca8073008400f809d08ae07cc01c804d17c6035c03680b2809b007c01c8457004201345f680ab015e302406d82d908c62f2c09b809f0dd90136026803b0072007c010809d0df22fdc0578c09063a036c16c8bad17960a541018238815f007c01c845703e601de33d853908ee05a2026c02106960de42ed4039803e1242010c039003e008460380770e72300402692a1181d01360ba8021807200a41ac801f0042030c22b8491012a027c5f680dd009a06347188e710c0a386446b864b1d29013606e80af1b560754082847f009903761ba8408818700a4010801f06c600e406e832f065a0ddc01a837506d205ac062840907aa0df407e809f0f0e361c529834924ca030c11686610802149a07ec4e508e63ebc32b885b078e11fc08f909b086a117a06ec021005a00a407e847f010602bc19d83bb077a037410c40fd804200b407e810581060cec06e88ae81fb00e4010802d0052007c231848b018a1e7c2a380af01fa192c1dc8c9f03aa0e241bd88a91d2e041207ec02d005202bc01493450042192c821802d07720414245804d01ba22bc07e410586f62e7400340fda4d617e206ec11d10b902be425826d067501369a2864b20860ee4026837b173a22fa026c393003209ac1c3812d081e209c8708254805b007c01a402181ba00b4033801f06c600e413580af009a24c401085390cde105c601837d033a21543e181710cae0afa010c04d04d600a401c826f213e10d422f802109c502be1358039003e3ec4057848d181214e485140dd805a019c01c801f11f202bc52b8457016702b460440af803e031403380391e4644c402fc7b90f9e159c29c84171e7e2972016c01f005a12446048477003e00b460480390a72007c1b180390ace1f4c3e4872b259e00ec16a8bca805b00e401680af00be2974791820e815f017c27240658f8619643b5402d803e0d8c01c80290f96019420b8473028a027c065820b1f5e129c137869902e619643db85370e6e1fb409682911b0e17bc5fd802d28da09d45d94065a4ce00e600f827f03e600e4033805f04560194099810880cb00e4033805f0456007c10f836303e609fc16c889903e1017e172888e807300a400f81f304fe087c01c813d086a05643da87c900be08ac174810907a60b5c47c82e508c636b48ab803a80bf087c00f81f306c6032c13f40398052) (q (ReplayFast.packedGroup 6 0x2d543fc8b4c80db01ac034833b003a02ca035c0a1067501a619d82e30676032434382e101ca289a032d3330075018e038806900da20040ce806300d61a04033833b05c2024c513809f08e6082c137919f0d3205cc29b87b70e6e43f4597829d26ce06a4032409385c60cea036c33b05c202ba034c5e700d201b4009858080db01c403485f30ff2186c19d806300ce0f2487e85b30c6215142e6829d05ba4e1c01d4069867601b4034807100c6019c19d87f9017e289c29c856721fa1f5450a87ed0b9a0a7416e8f2b007501b6038806300da025404980770ff20292049c33b00e20b8c03b8b4e80e3018c19d81d300da07ac17081a5012606cc16e83c900760a8c038409383a60cec0d5806300ce067487e8177053a361c96182a680c70cec031809303a606cc34180cb05c20692049c06306760b8404985f3144202b4059c2e3169d024e19d82e1012602be331819908e644c43dc87cf0ace14e4050c2e30c35024e19d82e11e7e20041718a2680c702ac01d80630b4e1fe4050833b017e02bc0e981a5013e357ca0f8092815f02ac01d80630b4e0a8c29c81b680c71fe4064861b017e018c5138383012a0f245a140ab85ba0cea052cb4307920e0a050c6810cf2032204ccea71d7e07bc6c6408f9f923cc40f68f8c80ff04540d5812a80d30b84510406386760074009405f8676017c54f8063119627ea031c05f153e018c00f801d0dee06540aa87f9154a04d41a083f5153a004c1e48a9a80c71bdc09a805f153e1fe428f8aa480bf0cec1718aa505c227ec08682d1152d01760f58be714d205045ea403788b2071a009c07f006e0bdc01b811700fe004c05f87f906b2019c055833b003e068c02e88e905220ab44048069101a0864336927880bb01fc01b80ab0676019c00981ad017e1fe4474801f0346070c77e83030eae1c4417582bb00ba01a465a405d8386088406f403780fe1fe402f801f034600dc14883030ea61d143ab87370676004c0d680bf06b20cf402e8063233204a4856883904860b5496c826102161b3c48687e514fe15fc2be82c304ea2e9a031c3590026017c19d805d00fe00dc14887f9003e068c05f806718da02140348b9d00c60fcc457812080d3028c06092b703c612f438c85ba80c71fe41ac81210c1233bc130838102a20baa01bc05f003e0cec00981c300fe02fc3fc8359067a45a40968113022a0fc402e8eeb053200dc0a6405f8026070c03f835904360c24168869d035a02fc3fc833d283e04b41e681530a0200fc1fd40378976291c5e2806d0159004e03f80bf0ff2023c009813505ba086c01d82a301560f3403180a10192034c0eb80f3013e043c01b805e80c704bc0d28179027619e404c401380fe023c0348063043602ac05f82dd00760a8c3fc80a50026287c21b80c2802702fc16e803b0b4e151c009844d27220b442634013817e0d6439083db14820ac400940a5944e2a042a3822480c701a4340808f00fe1fe4052806d032a492416e821b0076018c15180ab168e1cbc38787f281570c24474406380760a8c34e806308c6458a052c0690d02023c03f87f905ba086c01d82a30142186c052842122121f4438080e709e102962a3803b05460892050c08f00fe0b7401d81ad017e1fe41ac833d0b4e0c241689049202243b4775941f29421afc64c4069811e01fc3fc80690a160b7410d803b0dee151c168883d0d2652bc9c8871c80d301fc04780a1032a1fe405280690155029603b80a1817e1fe43708a1105ba086c01d89fb2916169c05487d507b652143f68a07039a362c4ff85cd052e3caa047c07f017e1fe41ac833d0676007c057808f014a02843708a11033602ca050c0a506b20cf403f833b015e023c00f8685017e1fe415280f50eae1d6c3ac87110db21f3c05e8fbb039a22bc225819b0141029600f819706b20cf403f833b015e023c34283070eae1d6c38886d9014a073405e9155003e031c14892350169031e3fc850b032e063c38e816311de0f8a05ec2a503f1029600f81970d0a0c1c3ac87cf0eb61b6438c87f9115e02842f685f1054a063c06340a18ad6034429f8764811f007c34280bf0ff204d41fe82a5060a24943ab875b0eaa073438886d90ea21f240fd80a1147222bc0c880d5011e063c477829a811f22bc18c813911c250cc23787d9011d028615280bf07fa1fe41ac81d7048222bc05e818f0516028447783e7066e029205ec82b05ee10dc14540af803e01fc05f8067015e04d41fe806d054a0bdc0c7828a815f007c03f8523052202bc05e40c782c616f447785ae817b019c05f87f905ee02f429a87cd087e1134061c5cb0eed02f621b84210c061132059c53910e102be033801f035a02fc3fc806d164e10dc9618b070a3e281a055c21b154902760f184bd0b3e21ac898407f86b201e2027c2a120d101361348d8f04ae369a017c227005d00e645784e6805b0dd4850909f1e120cec7bd82071d163f4c12b912e8053007c0a182168043101c86a401f807200b40ce804d009e007c60181e70e6a195c323401f807200b40ce804d06ca013c49884a70f661d1401081d10076007c084813304560b5c0d081f11d4a49fc111401f807200b40ce804d06ca013c49884a70f6a1dec010801f00520c94018833b02f606840ab839b06fa4a941d685391f6d00a60168039009a0d9402789310052) (ReplayFast.packedGroup 6 0x180419d87c501de097c6788caf03d20bac0d383de8087010c019825b00760c2402b835900d20cec0268cfb03de094c047406980ae0d64019804304b600ec005837b224a013467d81ef00ed015e019806900ad023e70482571c8a0e9c7e0405780ae00cc021825b0076013467d81ef012e01de00582d311ae3afa02bc033008601a402b404d801601341d3923a80af002c07583a7221d010e019825b007601dc09880a501420d6402b930d109a010c357808e814b0c2412d803b00ee07bc19d82cb04a6023a050c03304b600ec03482ca812f238c207406984b601a419e408f9f52095c75940778016361412b8de0807335bc6ef93711b6500ce005812c8063095c693400b80620ddc0058033026a0a44184801f0e5a1d5c3f68689067600c40408125007201dc2d0808704aa023c0e182bb012e246c2e385ee812f03bc2c98111126608dc04ac2eb06524082047c03306120cec0058039006201dc3f0835900760acc2dc802705d605245ce821515623c7c67d920680ef002c018835906f201da034c2b3236100ce01881b1007200ec00580330062002c031c069017500ce03181430436007a018c03307e6002c0188411026a070c0098681007f162c14880670612003c00f889515d900c60198015007200ec04b822700620d3401f4031806639ac1f9801500621cfc0d5841880a70b8c168807f002616b2019c00b00ce00cc0298013011d02462c58135052202dc3f887f906fd023e2c582910612007c05b8725140501de67d807680a700cc05b808f0b4218042dc8052811f00cc13580390076023c6d440778072015e165803a80a70ae400f8291012200e404987590f9e0acc00581350246049403382ab04aa014c06c94d308c6193c3594033807200ec00583131cd609ac02b80790ff206b435f88f7006650041ae801307c100ce01c803b044e00cc670823e80af002c135831300722284306873f229e015c03c81ad017e1a5c13386bf0b1a08f441d40578c1a228401d82e105a212541b681bb003a360201fc90b1ad500e601c800b007e018c03e8081055a09ac1bb837100ae00d43fc804f80ce22f4130806705220ad400f80a700c601f4040835902460494364814b071e22a45ce8e3f0146112416083a3009d015e0608609173a40b4405403f80720ad415b80b7003e002c0e1829100ce004c501858b0e261f3201cc03906ee00fa014c02900a70314076403f8072002c031826b06b2090c10386a5001100e601c826b26660b7403b8096807301e4005824304d613fc382876705ba0cec09088af00ae11840098077024d002e135800b007200fca07403980a600e400f829f00760d2c03b403980a60cec005801f007e0d640d8829f04d6482c10380088017014c0058243056e004c01f82612416007c17381a304b60cec103826b026241ac04a8fd08017002c029803f0072028415d8125014a2f5c65a9216814b0cec05090d9115e0aec13e80811266085411b80f7081e1ac405f803481430cec15990f127da3c7c5ce82151562103a01cc00b007e00e4047801303d63d4c29c8382811f02141599401236100e6042800b0076019c01c82b3280208f4134838b04ae3c4a01cc053001600ec148801f007e004c19e81eb20d63c4c12b845d01de0e0c0b683a51d25002e01d800b00721f8401f889f011e4fa4789408f874e00341258ef0810f01f40378211173a02e40a482ea8073049475280130382014c19d8207007e123c091808d07ba0cac1ec87610a4a42fc38493710402021c047807d115200e41088c7a807309941038289007207749ab408f877e36a2005c03b001609ac6d4400b80a6002c02ec2bb004e02042dc86010676048c09282eb0556003c348866916f6100c09294930069002e02982bb0b72180419d8123024a00fc02e803d102608441558b9d02ca002c205405d80a60156007812080a70c2402980fb048601540ec8257049601747ed87e11bb1017611f808500ba0e2c8d5405d8d4e0e9c823405580a6021407d824303da091412882270fc20c3c75f8ed5007a230c117405381f6090c18481b1048a094411387e1092a3b52004c00920d500fe01f80fb007e11f400a8325061208fc0f6830a807f00fc00a8325003e0ddc86f83f300aa014c19d8219040e023c29f823f024a1044009805d04860aec1da867080bb007c18687590f9e07ac1e2803b04c2096c17282d505ce520c0818459012a01741c14095803e14948978e191d2a39443de80e30b061bf4381887f217e1f1c0ff87ff287d023e148829f19fe342c897808e81270c0439683fc80ef004c0f040718d0e491a036d29f266501ae10d805e80d3086c012406386760096170806300be04d42a382e300d2009437082731421009603182e300d2017c0cc81350a8e009439a850a804b009409a406980be14ec09a8b1505c248b450540638d3a00743fc805f017e458c1e482dd08c604d40e191850076018c50886d30a72169c3e987c90c7d018e09a801d03861a0416e803b0ff2018c28583a30b4e2e42031c1350ff202a40ca922d013e2bfc06786d10f0a2c04a0f8b0e80bf017c031806906760b8403581d324ce198a035c33b05a20b84034806308e204cc50b82050349018e034833b00c600742f981b305c201dc510406380d2018c0f28521169a02fc03b8a2480d3018c035806900da)))) (q (q (ReplayFast.packedGroup 6 0xc12190d9057646641408b931ca9002600180090002036c2f382910612007c04987570e620d6412194d30566451c81a837b0032168420282591bea3de47b182df1ee100661848fdd1076238c20640098612000c12182bb0502436419d821107fe46648a380091b521ac4020811b1c2a13b41b98019100d002600083090522007c04987570e22002200cc0010315000e01d8003056a006415b81c3026a1a0415a81250026007c15682910e5a1d5c39b802b007e2b040e6881325522bba015c2b505ce00ac0078377009d00ae15a833b1c0e08442648b9d000201f4040880b0475006601d82e5000200ec00182b703860ab414882e71c6203fc148801f01261d643e787570e6e0cec09a868923e623140858019189a07342ef8218803304d4566860313fd000e000803b0006019c14882e505ba007c04987570e2207ea006ce2d074e3d5a005c533182a066c88140038076000414882e505ba007c04987570e2202ac130825b055a000c01a88af001307340fb4003a3e60a4404987570e2242b417b81ad0252044c004800500021b0c7c28f310112000a004d035202500160008e30800700040fb8f871e863a9c798817d1ec90006019802f0076002c85682610002005409881cb0dfa42fc184833b040e00ac00188af000a482c1ac8120800b002c01c81ef008d000e0008003005e00ec1578015061201a419d4003805e00ec00080150056098400590ad0262072c37e90bf06120cec1038013067a0754905803903de011c1088213218a005401d800b055a231485880190b0e0fb2000c3090676081c017803b056e004c004802f00760adc009802b06120cec103800b215a098422c81cb0dfa42fc04a82ad039a0a440008079001642b422c81cb0e061f1c38287a30dca007c01d82e505ce000c01680051e2601cc006882d09e614e4163402d803e024c3ab8737234200b2000c02f0076002c15b801300560c2419d8207215a098422c81cb0dfa42fc04a82130e0a1b9414882e5003e024c3a982ef05ce06b4094810b008607ac1c185391e263a4ca3f800501c2000404f809b0162065c0d74043805600ec00590ad04c211640e586fd217e02548a381ad0cd60ab414881ad093e002c856845903961bf485f8095039a1c0c3e387050f461b9401d82e5003e024c3ab873705ce0cbc417842b005a0014789804d00e500b600f802d081210ec04f92a903b6180c278403185d6489c147808a805f00bc3e28030805f010c01785a10006002c8f99147008a16e48c18049017e009c03c404986120cec00f82430522000c00582eb107638543098669043240d403b837b070606d43594045801600bc02191f306120cec12180030576223c8cc8115244e0ffc140811b1caa020a021c243005e101427683090676000c005840723e6451c7d0803700f6010415d85b9023101061848115244e0ffc0ef8281102a1ac2015c1350522002c02080150f8a00ac09880310076072415682b7056a1bf4009801f067603a416a90bf0e5a081c35287570ea6011401c4031800600c41ee8073049a0032020c00b0092010401d82ad056e0ad4009833b01220dec81a8042808b1cdc0224043801647cc10c88af0ab6055c0d680608083090c017800b061201044478027016d0106184800b0082010c8a38003009600dc0d682f7105e42d4441809080970c24001800b00f200d41bd9189077201bc72a87f6809301d401d826100ea00ec00582b505ca04d415b81c30d02007c00982ad052211640e282e705aa1bf439690bf0eae1d4c39b804500920e8c95b804b1b7501d601780970436009403a4097805e090c005914723e60cec00f8325026a0a44001800b080e1cb47d0875b006e1e040ab839b014e03fc1be83ac812b002c04a404780160c847d393711c75011642682ef03864c343088045008e066c62681af157a04dc4ff4095830e51849b8885280eb43b403c404d80063b5431a8f0e8093002c700400d801a382a021c03b0006002c024804300ea0e9c02640758006002c0de4049812a00ec04b800b193a1c6c00181c70e0a1b0404c804900ea3b049034099801632740e387050ece000c7ce92a31c11025e0018361240d025601d8003201d01de001800b01f101366b3824b1ad9010e001800b1b9100de3fc842322c500be6d4800380ee000c0178495001601dc001802f06220624094402f800601dc01d8043061200ba001c0370b26010c276833b000601dc005834d080e04b40778ab1062e0b2410c881f05d500de0198077012e09e401d8043002a002c856804d05a600dc159870500261b0404a404d801600cc03b833b012e09e413d801f052200ec021801504ae013409a91f3025208640c9853f0de1025e02190f1059a0aea04ac07300160d9c4128fbe811f0bac0d08cb080ef096c0194069842613f4a5e9083003606e2026c00b0131002690580088087010c01987c504be002c184804d06f6449412a8069233200d2034c03300860c2400587c5009a0dec89282550676164c12f86010bf601a412e8f1f20be006c0a7835680d3010c019830900161f14026837b224a095419d86010f8a03bc12f8cf1195e0252026c0330612010c12f800b009a015e86c919904aa0f7a026c03306120cec021859304be002c0268f1f26ee2ac4094855d035a0f7a026c03300860c2413c82550bf6) (ReplayFast.packedGroup 5 0x4b2020c0fb001100fe035800880770adc01d4025840e009201ec24300a500e6121819e806f090c24a4033848620ea018c8af00bd00be12190ca805b081c96b402b892e00ea014c24321b1009e10c805e80470ab401d400180023d0a010c0011e9500660008e22802300047a6400f80023cb2005c00104b10026004800303fa002c01d800f003e0a7c031400f801600ec004800303fa050c00f400b80060024036800704be007c17282e70346003c0fe82e706ee019c00f82e5018a004401480591b5e002c24685c30d9500461eb875b0db21eec152809d019a31a49098830801f007c0fe8067035a4b6405a8ea30e265222005c00103162142004c12d0007001400480030002004c15984111b3e40d415c80548007001405b830900220024002800300160acc121833b02460494007860105560152007c411001b0acc006400b800200240018243057600140f5801f0d120a4418187570e220e0c19d812300ce002c01881cd03ea0242005c00103d6007c344829106061d6c36c87570e62019c121822921b2096400785a700150046002805a80130c240028009017e01e2006c243081e43c400b400980020024148801f01261d543e487570e620cec00280030486451c19181eb001a168412c8229002216e46788ab107060bac309862b229a118c01b8508802316840f591f3228e0a4400f80930eaa1f2419d91990576045402092270b7e0ffc1c182eb10760d4c87a86130a124532006c009000a000c1218017081e0a3402b400980020a4400f80930eae1cc400280030486451c00485a1080e0964114803700f100268f99147000a000c12180090046004400c80208013466403c40058612001404081250f22000c1218009001e003419485a4801b00040028003048600240408123003e019c14880930eae1cc401385a104b208a400682b300b900360008291003e024c3ab87310b42096411487110676090c15d891b244e00c406f866d01461fe45bd8405001a0b040fd87b0804f0204092833b06ee090c2078837002d00260928791067600f41088c71010e2e7405c814905d62e4c1bb8412800b00241708004804300ac19d40058006090c00481a1025205ac3c8950326ba21e44178005004e4044010400582d6090c8f981a10252045416b808f000a0f741d3808d04860684094935d0046223a00bc001002e04fa006c001001a3df200bc08d074e0f72004c309002e002419d91f3005733c410c40178006090c8cc833b001222bc01a400986120ffc004802b005e00b42fd8ab1080e1ac41bd86290a0e005a017d12500460dea016c00100060f7409f83a700460232015c3ff0012)) (q (ReplayFast.packedGroup 3 0x1e07d80030002019400981e1004100160938011001e1c5400c40038006000419e8001001200aa000c00506f20002002c12d061200041bc800101d20004003800500131f1400a800c800f001478e8115118a031400087c5002a0e7400b802904520a4400f83950eae1cc400587590f9e47cc013853f0f8a0a4400a84131ea6118c0d187fd0ad6059c2d380f0800b00ec0df8001002a0e1c3e28413000a0d4400a87c5070e00141a9840f0826008c1ce84f9000e00c40028034800f0ffc858867500360142002d1f3035a0bdc63d8fd68003002401f80050086001c0fe8041004a01fc01b802d0d76091c0004043800a) (q (ReplayFast.packedGroup 2 0x2c05f87f9002607ac19e800700060014168803d00d601fc0168a4b1a1a10b437a40058002004c19e800700060012005c001002607ac004833d000e000c1898e6b000a0b8417183cd05a200f403581ab005a292c5da8d0d119a1e5435d815b00e22232002c02f073a0012004c0030259001e00380030509) (ReplayFast.packedGroup 1 0x48005000e000c00080850016134c3fc8697017e52c400e873f04e200e4408839d004e060c019400b800201e2002c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32624 : (runProg 6 (evenMask 217) (s32624,get4 s32624 0) p32624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32624 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7609 u52 52),(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),(R Z5062 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2167 106),Z5745,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3110,(R (R Z6881 u52 52) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z182 76),(R Z4237 u84 84),(R Z7805 u52 52),(R u76 Z182 76)⟩,⟨Z1376,Z5182,Z1376,Z1376⟩,⟨(R u106 Z2381 106),Z6007,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3269 63),(R (R Z7013 u52 52) u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4544,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5299 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),Z6409,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z7150 u74 74) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4800,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1879 38),Z5548,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2920 49),(R Z6735 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3677,(R (R Z7287 u52 52) u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3994,Z7644,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5098,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2212,Z5780,Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4350,(R (R Z7847 u52 52) u108 108),(R Z268 u22 22)⟩,⟨Z1407,(R Z5219 u84 84),Z1407,Z1407⟩,⟨(R Z2475 u40 40),(R Z6063 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,(R (R Z7043 u74 74) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),Z4646,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5421,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6560 u52 52),Z2700,Z2700⟩,⟨Z3536,(R Z7182 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4822,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1934 38),Z5584,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2965,(R Z6758 u82 82),Z2965,Z2965⟩,⟨Z3729,(R Z7341 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R Z4123 u84 84),(R Z7682 u52 52),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1287,Z5121,Z1287,Z1287⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R Z3203 u30 30),(R (R Z6929 u52 52) u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),Z4420,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R Z5237 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z6130 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R (R Z7066 u74 74) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),Z4716,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R u63 Z2808 63),(R Z6655 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3582,(R Z7223 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z879,Z4856,Z879,Z879⟩,⟨(R u104 Z2010 104),Z5650,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3010 106),Z6808,(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3765,(R Z7397 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4186,(R Z7759 u108 108),(R u65 Z129 65)⟩,⟨(R u94 Z1327 94),Z5151,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2347,Z5867,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z6979 u52 52) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4492,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5262 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2548 49),(R (R Z6222 u52 52) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3413,(R (R Z7113 u74 74) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z694 u30 30),Z4766,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨Z2859,(R Z6706 u52 52),Z2859,Z2859⟩,⟨Z3632,(R Z7257 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z962,Z4889,Z962,Z962⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5712,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3062 127),Z6847,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3847,Z7589,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R Z7620 u52 52),(R u1 Z12 1)⟩,⟨Z1141,(R Z5068 u84 84),Z1141,Z1141⟩,⟨(R (R u106 Z2183 106) u108 108),Z5749,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3119,(R (R Z6885 u70 70) u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z200 1),(R Z4246 u84 84),(R (R Z7810 u108 108) u118 118),(R u1 Z200 1)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨Z2390,(R Z6023 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3273 63),(R (R Z7027 u70 70) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4552,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5303 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3498,(R (R (R Z7164 u52 52) u74 74) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),Z4807,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,Z5563,Z1913,Z1913⟩,⟨(R u49 Z2929 49),(R Z6740 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3683,(R (R Z7292 u82 82) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z35,Z4006,(R Z7649 u52 52),Z35⟩,⟨Z1235,Z5102,Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z5784,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4366,(R (R Z7852 u52 52) u118 118),(R u15 Z308 15)⟩,⟨Z1416,(R Z5223 u84 84),Z1416,Z1416⟩,⟨(R Z2479 u40 40),(R Z6079 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3323,(R (R (R Z7051 u74 74) u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4680,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u38 Z1725 38),Z5429,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2719 49),Z6567,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7187 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4827,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1944 38),Z5598,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2987,(R Z6763 u82 82),Z2987,Z2987⟩,⟨Z3735,Z7361,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R Z7686 u52 52),(R u1 Z91 1)⟩,⟨Z1292,Z5127,Z1292,Z1292⟩,⟨Z2326,Z5853,Z2326,Z2326⟩,⟨(R u94 Z3219 94),(R (R (R Z6943 u52 52) u70 70) u85 85),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z374 u24 24),Z4430,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1480 94),(R Z5244 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z6147 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7095 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),Z4726,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,Z5500,Z1799,Z1799⟩,⟨(R u63 Z2824 63),(R Z6667 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3593,(R Z7234 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z888,Z4862,Z888,Z888⟩,⟨(R u104 Z2061 104),Z5658,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3023 63),(R Z6816 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3774,(R (R Z7431 u52 52) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z147,(R Z4198 u84 84),(R Z7764 u118 118),Z147⟩,⟨Z1349,Z5155,Z1349,Z1349⟩,⟨Z2352,Z5871,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6993 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4506,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5266 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2569 113),Z6246,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,(R Z7128 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4771 u84 84),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u104 Z1845 104),Z5532,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6714 u70 70) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,(R Z7264 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z967 u84 84),Z4893,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2095,Z5716,Z2095,Z2095⟩,⟨Z3083,Z6855,Z3083,Z3083⟩,⟨Z3858,(R Z7594 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7626 u108 108),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),(R Z5072 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5763,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z3123 u108 108),(R (R Z6892 u70 70) u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4318,(R Z7816 u52 52),(R u65 Z233 65)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6030 u70 70) u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4576,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1649 88),(R Z5307 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2687,Z6535,Z2687,Z2687⟩,⟨Z3510,(R (R Z7168 u74 74) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z757 79),Z4812,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z5574,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6747 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,Z7322,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R Z7657 u52 52),(R u1 Z39 1)⟩,⟨Z1259,Z5109,Z1259,Z1259⟩,⟨Z2241,Z5788,Z2241,Z2241⟩,⟨Z3185,(R (R (R Z6914 u52 52) u70 70) u82 82),Z3185,Z3185⟩⟩,⟨⟨Z323,Z4398,Z323,Z323⟩,⟨(R u76 Z1426 76),(R Z5229 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2509 49),(R (R Z6090 u52 52) u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R Z7056 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4690,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u106 Z1758 106),Z5454,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z6590 u52 52),Z2755,Z2755⟩,⟨Z3566,(R (R (R Z7199 u52 52) u82 82) u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z794 79),Z4836,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5606,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2991 u42 42),(R Z6777 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3756,(R Z7383 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z113,Z4158,(R Z7739 u118 118),Z113⟩,⟨Z1302,Z5140,Z1302,Z1302⟩,⟨Z2330,Z5857,Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R (R Z6968 u52 52) u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4456,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5248 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6159 u52 52) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z7101 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5506,Z1813,Z1813⟩,⟨(R u127 Z2840 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7248 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z926,Z4866,Z926,Z926⟩,⟨(R u104 Z2065 104),Z5662,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3037 63),(R Z6824 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3826,(R (R Z7450 u52 52) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4210 u84 84),(R Z7774 u118 118),(R Z163 u12 12)⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨(R u38 Z2362 38),(R Z5957 u74 74),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3260 127),(R (R Z6998 u52 52) u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4524,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5273 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6282 u52 52),Z2594,Z2594⟩,⟨Z3458,(R (R Z7134 u52 52) u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z732 15),(R Z4776 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),Z5538,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2892 88),(R Z6723 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3649,(R Z7279 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z978,Z4899,Z978,Z978⟩,⟨(R Z2107 u42 42),Z5730,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3094,(R Z6871 u52 52),Z3094,Z3094⟩,⟨Z3862,Z7599,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R (R Z7630 u52 52) u118 118),(R u65 Z24 65)⟩,⟨(R Z1181 u85 85),Z5091,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2193,Z5774,Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R (R (R Z6898 u52 52) u70 70) u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4330,(R Z7841 u52 52),(R u38 Z251 38)⟩,⟨Z1399,(R Z5211 u84 84),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6038 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7037 u74 74) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4587,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6551 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3521,(R (R Z7173 u82 82) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z762 15),Z4816,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1930 38),Z5579,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2955 113),(R Z6752 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,Z7331,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R Z7675 u52 52),(R u1 Z43 1)⟩,⟨Z1282,Z5113,Z1282,Z1282⟩,⟨Z2259,Z5827,Z2259,Z2259⟩,⟨(R Z3199 u30 30),(R Z6920 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),Z4406,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1439 76),(R Z5233 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2521 49),(R Z6098 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3351,(R Z7062 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),Z4698,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R u38 Z2767 38),Z6607,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3577,(R Z7218 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4851,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),Z5616,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3003 106),(R (R Z6788 u85 85) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3761,(R Z7392 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4173,(R Z7745 u52 52),(R u65 Z118 65)⟩,⟨(R Z1310 u30 30),Z5145,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R Z6974 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4468,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5256 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6195 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7108 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z682,Z4760,Z682,Z682⟩,⟨Z1818,Z5517,Z1818,Z1818⟩,⟨(R u127 Z2849 127),(R Z6695 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7253 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z940,Z4879,Z940,Z940⟩,⟨(R u104 Z2075 104),Z5703,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3051 127),Z6840,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3830,Z7572,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4222 u84 84),(R (R Z7789 u108 108) u118 118),(R Z167 u12 12)⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R u106 Z2375 106),(R Z5962 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3265 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4536,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5287 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6291,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7142 u52 52) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4781 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1863 104),Z5543,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6730 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3671,(R (R Z7283 u82 82) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4903,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u106 Z2113 106),Z5740,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3099,(R (R Z6876 u108 108) u118 118),Z3099,Z3099⟩,⟨Z3868,Z7604,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7611,(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),(R Z5063 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2168 106),Z5746,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3112,(R Z6882 u52 52),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z185 76),(R Z4238 u84 84),(R Z7806 u118 118),(R u76 Z185 76)⟩,⟨Z1381,Z5183,Z1381,Z1381⟩,⟨Z2384,Z6015,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4546,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5300 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),Z6410,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z7151 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),Z4802,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1880 38),Z5549,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2921 49),(R Z6736 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3679,(R (R Z7288 u82 82) u118 118),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3996,Z7646,(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5099,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2214,Z5781,Z2214,Z2214⟩,⟨(R u127 Z3162 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,Z4354,(R (R Z7849 u52 52) u118 118),Z300⟩,⟨Z1409,(R Z5220 u84 84),Z1409,Z1409⟩,⟨(R Z2476 u40 40),(R Z6067 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,(R (R Z7044 u74 74) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z599 76),Z4674,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5423,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6562 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z7184 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z786 79),Z4823,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1941 38),Z5585,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2969,(R (R Z6759 u82 82) u108 108),Z2969,Z2969⟩,⟨Z3730,Z7342,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,Z4130,(R Z7683 u118 118),Z88⟩,⟨Z1288,Z5123,Z1288,Z1288⟩,⟨Z2317,Z5835,Z2317,Z2317⟩,⟨(R u94 Z3210 94),(R (R Z6930 u70 70) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z349,Z4422,Z349,Z349⟩,⟨(R Z1470 u30 30),(R Z5241 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),(R Z6131 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7067 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),Z4718,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5487,Z1788,Z1788⟩,⟨(R u63 Z2811 63),Z6659,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R (R Z7224 u52 52) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R Z885 u22 22),Z4857,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2013 104),Z5651,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3011 106),Z6812,(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3769,(R Z7413 u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4188,(R (R Z7760 u52 52) u108 108),(R u65 Z130 65)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5152,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2348,Z5868,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4494,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5263 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2549 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7114 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R Z695 u30 30),Z4767,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5528,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6707 u52 52),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3633,(R Z7261 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u84 84),Z4890,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5713,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3063 127),Z6848,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3848,Z7591,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,Z7622,(R u1 Z16 1)⟩,⟨Z1142,(R Z5069 u84 84),Z1142,Z1142⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5750,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6888 u70 70) u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4250 u84 84),(R Z7812 u52 52),(R u1 Z201 1)⟩,⟨Z1390,Z5187,Z1390,Z1390⟩,⟨(R u106 Z2393 106),Z6026,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3274 63),(R (R (R Z7028 u52 52) u70 70) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨(R u94 Z1644 94),(R Z5304 u84 84),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2678,Z6428,Z2678,Z2678⟩,⟨Z3500,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),Z4809,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,Z5564,Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R (R Z6743 u74 74) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3684,(R Z7297 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R Z7650 u118 118),(R u1 Z36 1)⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨(R Z2237 u108 108),Z5785,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4370,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1420 u12 12),(R Z5224 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u104 Z2494 104),(R (R Z6083 u70 70) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3324,(R (R Z7052 u74 74) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4684,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R Z1736 u42 42),Z5430,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R (R Z7189 u82 82) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4830,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5603,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2988 u42 42),Z6766,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3738,Z7364,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R Z7687 u118 118),(R u1 Z92 1)⟩,⟨Z1296,Z5128,Z1296,Z1296⟩,⟨Z2327,Z5854,Z2327,Z2327⟩,⟨(R u94 Z3222 94),(R Z6959 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z375 u40 40),Z4448,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1483 94),(R Z5245 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2531 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R Z7097 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z657 79),Z4730,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5503,Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R (R Z7235 u52 52) u82 82),Z3594,Z3594⟩⟩,⟨⟨(R Z889 u22 22),Z4863,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2062 104),Z5659,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3024 63),Z6817,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3810,(R (R Z7432 u85 85) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z153,(R Z4199 u84 84),(R (R Z7766 u52 52) u118 118),Z153⟩,⟨Z1350,Z5156,Z1350,Z1350⟩,⟨(R u38 Z2356 38),Z5872,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3256 127),(R Z6995 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4510,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1549 94),(R Z5267 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2570 113),Z6254,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z7129 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4772 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,Z5534,Z1847,Z1847⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6715 u70 70),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3642,(R Z7266 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z969,Z4894,Z969,Z969⟩,⟨Z2096,Z5727,Z2096,Z2096⟩,⟨Z3087,(R Z6860 u52 52),Z3087,Z3087⟩,⟨Z3859,(R Z7595 u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R Z7627 u52 52),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z5088,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5764,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3124,(R (R Z6893 u70 70) u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z238 65),Z4322,(R (R Z7834 u52 52) u108 108),(R u65 Z238 65)⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6031 u70 70) u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R (R (R Z7034 u52 52) u70 70) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4582,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1659,(R Z5308 u84 84),Z1659,Z1659⟩,⟨Z2690,Z6539,Z2690,Z2690⟩,⟨Z3512,(R (R (R Z7170 u52 52) u74 74) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z758,Z4813,Z758,Z758⟩,⟨(R Z1922 u102 102),Z5575,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6748 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3699,Z7323,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4030,Z7661,(R u1 Z40 1)⟩,⟨Z1260,Z5110,Z1260,Z1260⟩,⟨Z2247,Z5823,Z2247,Z2247⟩,⟨Z3188,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z328 79),Z4400,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1430 76),(R Z5230 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2511 49),(R (R Z6091 u52 52) u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3342,(R Z7058 u74 74),Z3342,Z3342⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R Z1761 u102 102),Z5459,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u38 Z2761 38),(R Z6591 u52 52),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3572,(R (R Z7201 u82 82) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z811,Z4837,Z811,Z811⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨Z2992,(R Z6783 u85 85),Z2992,Z2992⟩,⟨Z3758,(R Z7385 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,Z7742,(R u65 Z115 65)⟩,⟨Z1303,Z5142,Z1303,Z1303⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z6970 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4458,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1529 94),(R Z5252 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2536 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,(R (R Z7102 u74 74) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z669,Z4756,Z669,Z669⟩,⟨Z1814,Z5507,Z1814,Z1814⟩,⟨(R u127 Z2841 127),(R Z6687 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7249 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z927,Z4867,Z927,Z927⟩,⟨(R u104 Z2066 104),Z5668,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3045 127),(R Z6826 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3827,(R (R (R Z7480 u52 52) u85 85) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z164,(R Z4211 u84 84),(R Z7784 u52 52),Z164⟩,⟨Z1361,Z5169,Z1361,Z1361⟩,⟨(R u38 Z2363 38),(R Z5958 u74 74),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3261 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4530,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6283 u52 52),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R (R Z7135 u74 74) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z4778 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,Z5539,Z1854,Z1854⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6727 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3651,(R (R Z7280 u52 52) u82 82),Z3651,Z3651⟩⟩,⟨⟨Z984,Z4900,Z984,Z984⟩,⟨(R Z2108 u42 42),Z5731,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3095 u52 52),Z6873,(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z3863,(R Z7600 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R Z7631 u52 52),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5092,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2197,Z5775,Z2197,Z2197⟩,⟨(R u127 Z3151 127),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4338,(R (R Z7843 u52 52) u108 108),(R u38 Z256 38)⟩,⟨Z1401,(R Z5212 u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6050 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R (R (R Z7038 u74 74) u82 82) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u84 84),Z6555,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3522,(R Z7175 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z766 15),Z4818,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),Z5581,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),(R Z6754 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,Z7333,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,Z7677,(R u1 Z44 1)⟩,⟨Z1283,Z5114,Z1283,Z1283⟩,⟨(R (R Z2264 u12 12) u42 42),Z5828,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3200 u30 30),(R Z6922 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z341 79),Z4408,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1442 u84 84),(R Z5234 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2522 49),(R Z6099 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R (R Z7063 u74 74) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z630 15),Z4708,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1774,Z5469,Z1774,Z1774⟩,⟨(R u38 Z2770 38),Z6615,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3578,(R Z7219 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4853,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5647,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3005 106),(R (R Z6790 u52 52) u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3762,(R Z7393 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4174,(R Z7746 u118 118),(R u65 Z126 65)⟩,⟨(R u94 Z1315 94),Z5146,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2343,Z5864,Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z6976 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4470,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1536 94),(R Z5257 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3399,(R Z7109 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z689,Z4762,Z689,Z689⟩,⟨Z1820,Z5518,Z1820,Z1820⟩,⟨(R u127 Z2850 127),(R (R Z6702 u52 52) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R (R Z7254 u52 52) u82 82),Z3618,Z3618⟩⟩,⟨⟨Z941,Z4880,Z941,Z941⟩,⟨(R u104 Z2076 104),Z5704,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3056 127),Z6844,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3831,(R Z7575 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4230 u84 84),(R Z7791 u52 52),(R u76 Z172 76)⟩,⟨Z1370,Z5179,Z1370,Z1370⟩,⟨Z2377,(R Z5964 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R Z7010 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z465,Z4538,Z465,Z465⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6310 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7144 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R Z4782 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u108 108),Z5545,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2912,(R (R Z6731 u74 74) u82 82),Z2912,Z2912⟩,⟨Z3672,(R (R (R Z7284 u52 52) u82 82) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),(R Z5058 u84 84),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u106 Z2115 106),Z5742,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3101,(R Z6877 u108 108),Z3101,Z3101⟩,⟨Z3873,Z7606,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7618 u108 108),(R u1 Z5 1)⟩,⟨Z1049,(R Z5065 u84 84),Z1049,Z1049⟩,⟨(R u106 Z2170 106),Z5747,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3115,(R Z6883 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z190 u84 84),(R Z4239 u84 84),(R Z7808 u108 108),(R Z190 u84 84)⟩,⟨Z1382,Z5184,Z1382,Z1382⟩,⟨(R u106 Z2386 106),(R Z6018 u52 52),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3271 63),(R (R Z7024 u52 52) u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4548,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1629 u30 30),(R Z5301 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2635 113),Z6411,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z7160 u52 52) u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),Z4803,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z5550,Z1911,Z1911⟩,⟨(R u49 Z2926 49),(R Z6738 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3680,(R (R (R Z7290 u52 52) u82 82) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R Z7647 u108 108),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5100,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2215,Z5782,Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4358,(R Z7850 u52 52),(R u15 Z302 15)⟩,⟨Z1412,(R Z5221 u84 84),Z1412,Z1412⟩,⟨Z2477,(R Z6071 u70 70),Z2477,Z2477⟩,⟨Z3319,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z608 76),Z4676,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1712,Z5427,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6563 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R (R Z7185 u52 52) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z787 79),Z4824,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1942 38),Z5586,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2976,(R (R Z6761 u52 52) u82 82),Z2976,Z2976⟩,⟨Z3732,(R Z7359 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,Z7684,(R u1 Z89 1)⟩,⟨Z1290,Z5124,Z1290,Z1290⟩,⟨Z2318,Z5836,Z2318,Z2318⟩,⟨(R u94 Z3213 94),(R Z6931 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z353,Z4426,Z353,Z353⟩,⟨(R Z1471 u30 30),(R Z5242 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6135 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R (R Z7069 u74 74) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z647 79),Z4720,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R Z6662 u52 52),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R (R Z7225 u82 82) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z886 u22 22),Z4858,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2019,Z5652,Z2019,Z2019⟩,⟨Z3013,Z6814,Z3013,Z3013⟩,⟨Z3771,(R Z7422 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z139,(R Z4194 u84 84),(R (R Z7761 u108 108) u118 118),Z139⟩,⟨Z1341,Z5153,Z1341,Z1341⟩,⟨(R u38 Z2350 38),Z5869,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3252 127),(R Z6981 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4498,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5264 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2550 49),(R Z6231 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R (R Z7115 u52 52) u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u94 Z707 94),(R Z4769 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5529,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6711 u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3637,(R (R Z7262 u52 52) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z965 u84 84),Z4891,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5714,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3068,(R Z6853 u52 52),Z3068,Z3068⟩,⟨Z3849,(R Z7592 u108 108),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7623 u108 108),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),(R Z5070 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5751,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z6889 u70 70) u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4251 u84 84),(R Z7813 u118 118),(R u1 Z211 1)⟩,⟨Z1392,Z5188,Z1392,Z1392⟩,⟨(R Z2398 u102 102),Z6027,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3291 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4568,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1645 94),(R Z5305 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2681,(R Z6438 u52 52),Z2681,Z2681⟩,⟨Z3506,(R (R Z7166 u74 74) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z753 79),Z4810,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),Z5565,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z6745 u52 52) u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3686,(R (R Z7304 u52 52) u85 85),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,Z7652,(R u1 Z37 1)⟩,⟨Z1247,Z5105,Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z5786,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z317 15),Z4378,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u76 Z1423 76),(R Z5225 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u104 Z2495 104),(R Z6087 u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3325,(R (R Z7053 u74 74) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4686,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u106 Z1752 106),Z5440,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R Z6583 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R (R Z7190 u82 82) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4834,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5604,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2989 u42 42),Z6769,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3739,Z7369,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,Z7733,(R u1 Z102 1)⟩,⟨Z1297,Z5134,Z1297,Z1297⟩,⟨Z2328,Z5855,Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z6961 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4452,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1492,(R Z5246 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6155 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7098 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z5504,Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6675 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,(R (R Z7236 u82 82) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z917,Z4864,Z917,Z917⟩,⟨(R u104 Z2063 104),Z5660,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3025 63),Z6819,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3813,(R Z7444 u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z160,(R Z4202 u84 84),(R Z7767 u52 52),Z160⟩,⟨Z1351,Z5166,Z1351,Z1351⟩,⟨(R u38 Z2357 38),Z5915,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3257 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z429,Z4516,Z429,Z429⟩,⟨Z1553,(R Z5269 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6270,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7131 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z728 15),(R Z4773 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z5536,Z1848,Z1848⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6718 u70 70),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3644,(R (R Z7269 u52 52) u82 82),Z3644,Z3644⟩⟩,⟨⟨Z972,Z4895,Z972,Z972⟩,⟨(R Z2104 u42 42),Z5728,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3092 u52 52),(R Z6861 u118 118),(R Z3092 u52 52),(R Z3092 u52 52)⟩,⟨Z3860,Z7596,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R Z7628 u118 118),(R u65 Z22 65)⟩,⟨(R u88 Z1165 88),Z5089,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z6895 u70 70) u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4326,(R Z7837 u52 52),(R (R Z244 u70 70) u85 85)⟩,⟨Z1396,(R Z5208 u84 84),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6034 u70 70) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R (R Z7035 u52 52) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4584,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2694,Z6546,Z2694,Z2694⟩,⟨Z3517,(R (R Z7171 u52 52) u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),Z4814,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5577,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z6749 u82 82) u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,(R Z7329 u52 52),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4034,(R Z7665 u118 118),(R u1 Z41 1)⟩,⟨Z1262,Z5111,Z1262,Z1262⟩,⟨Z2248,Z5824,Z2248,Z2248⟩,⟨Z3194,(R (R Z6916 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z334 79),Z4402,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u76 Z1432 76),(R Z5231 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2515 49),(R (R Z6092 u52 52) u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3345,(R Z7059 u74 74),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z619 15),Z4694,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨Z2764,(R Z6595 u118 118),Z2764,Z2764⟩,⟨Z3574,(R Z7215 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4838,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5613,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z2994 106),(R Z6784 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3759,(R (R Z7389 u52 52) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4170,(R Z7743 u108 108),(R u65 Z116 65)⟩,⟨Z1304,Z5143,Z1304,Z1304⟩,⟨Z2339,Z5861,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z6972 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4462,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5254 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6170 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R (R Z7104 u52 52) u74 74),Z3394,Z3394⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨Z1815,Z5508,Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R Z6690 u52 52),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R Z7251 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z934,Z4877,Z934,Z934⟩,⟨(R u104 Z2073 104),Z5670,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3049 127),(R Z6827 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3828,Z7568,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4212 u84 84),(R Z7787 u108 108),(R Z165 u12 12)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨Z2364,(R Z5959 u74 74),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7001 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4532,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5275 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6286 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7136 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R Z4779 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1856 104),Z5540,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u88 Z2903 88),(R (R Z6728 u52 52) u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3654,(R (R Z7281 u82 82) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R Z991 u24 24),Z4901,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u106 Z2110 106),Z5738,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3096 u52 52),(R Z6874 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨Z3864,Z7601,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u84 84),(R Z7632 u118 118),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5094,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2198,Z5778,Z2198,Z2198⟩,⟨(R u127 Z3152 127),(R (R Z6900 u70 70) u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z258,Z4346,(R (R Z7844 u108 108) u118 118),Z258⟩,⟨Z1403,(R Z5214 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6054 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7040 u74 74) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4630,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5419,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2698 u84 84),(R Z6558 u52 52),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3524,(R Z7176 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),Z4820,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1932 38),Z5582,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2958 113),(R Z6755 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3725,Z7335,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4121 u84 84),(R (R Z7679 u52 52) u108 108),(R u1 Z45 1)⟩,⟨Z1285,Z5116,Z1285,Z1285⟩,⟨(R (R Z2266 u12 12) u42 42),Z5829,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z3201 u30 30),(R Z6924 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),Z4410,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R Z5235 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6106 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z7064 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z633 15),Z4710,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1785,Z5470,Z1785,Z1785⟩,⟨(R Z2775 u22 22),(R Z6619 u52 52),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3579,(R Z7221 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4854,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),Z5648,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3007 106),(R (R Z6791 u85 85) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3763,(R (R Z7395 u52 52) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4178,(R Z7756 u52 52),(R u65 Z127 65)⟩,⟨Z1318,Z5147,Z1318,Z1318⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,Z4472,Z406,Z406⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5258 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6211 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3405,(R Z7110 u74 74),Z3405,Z3405⟩⟩,⟨⟨(R Z692 u30 30),Z4764,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨(R u127 Z2852 127),(R (R Z6703 u52 52) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R (R Z7255 u82 82) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z943,Z4881,Z943,Z943⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5709,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6845 u52 52),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3832,(R Z7576 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4232 u84 84),(R (R Z7794 u52 52) u118 118),(R u76 Z176 76)⟩,⟨Z1371,Z5180,Z1371,Z1371⟩,⟨Z2378,Z5991,Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R (R Z7011 u70 70) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z476,Z4540,Z476,Z476⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5290 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6311 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z7146 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4783 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z5546,Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R Z6732 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3674,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3674,Z3674⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5059 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2116 106),Z5743,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3106,(R Z6878 u52 52),Z3106,Z3106⟩,⟨Z3874,(R Z7607 u108 108),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z7619,(R u1 Z9 1)⟩,⟨Z1129,(R Z5067 u84 84),Z1129,Z1129⟩,⟨(R u106 Z2179 106),Z5748,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3118 u108 108),(R (R (R Z6884 u70 70) u74 74) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z194,(R Z4242 u84 84),(R (R Z7809 u52 52) u108 108),Z194⟩,⟨Z1388,Z5185,Z1388,Z1388⟩,⟨(R u106 Z2387 106),(R Z6019 u52 52),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3272 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4550,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5302 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),Z6412,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R (R Z7163 u74 74) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,Z5562,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R Z6739 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3682,(R (R Z7291 u52 52) u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4002,Z7648,(R u65 Z34 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5101,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2229,Z5783,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4362,(R Z7851 u118 118),(R u15 Z305 15)⟩,⟨(R Z1415 u12 12),(R Z5222 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2478 u40 40),(R Z6078 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R (R (R Z7050 u52 52) u74 74) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4678,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u38 Z1724 38),Z5428,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2713 49),Z6566,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,(R (R Z7186 u82 82) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z788 79),Z4825,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),Z5596,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2978,(R (R Z6762 u82 82) u118 118),Z2978,Z2978⟩,⟨Z3733,(R Z7360 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R (R Z7685 u52 52) u118 118),(R u1 Z90 1)⟩,⟨Z1291,Z5125,Z1291,Z1291⟩,⟨Z2319,Z5837,Z2319,Z2319⟩,⟨(R u94 Z3216 94),(R (R Z6934 u70 70) u85 85),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z354,Z4428,Z354,Z354⟩,⟨(R u94 Z1479 94),(R Z5243 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z6139 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,(R (R Z7081 u74 74) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z648 79),Z4722,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R Z6663 u52 52),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R Z7228 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u22 22),Z4860,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2029,Z5653,Z2029,Z2029⟩,⟨Z3018,(R Z6815 u52 52),Z3018,Z3018⟩,⟨Z3773,(R Z7424 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,(R Z4197 u84 84),(R Z7763 u52 52),Z141⟩,⟨Z1343,Z5154,Z1343,Z1343⟩,⟨Z2351,Z5870,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z6992 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4502,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5265 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2551 49),Z6242,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R (R Z7116 u74 74) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u94 Z713 94),(R Z4770 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5530,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z6713 u70 70) u74 74),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3639,(R (R Z7263 u82 82) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R Z966 u84 84),Z4892,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨Z3071,(R Z6854 u118 118),Z3071,Z3071⟩,⟨Z3854,Z7593,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R (R Z7624 u52 52) u108 108),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),(R Z5071 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5752,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z6891 u70 70) u74 74),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z4314,(R (R Z7815 u52 52) u118 118),(R u1 Z213 1)⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7031 u52 52) u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4574,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5306 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2684,Z6454,Z2684,Z2684⟩,⟨Z3508,(R (R Z7167 u52 52) u74 74),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z754 79),Z4811,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),Z5573,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3688,Z7320,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R Z7655 u108 108),(R u1 Z38 1)⟩,⟨Z1248,Z5107,Z1248,Z1248⟩,⟨(R Z2240 u108 108),Z5787,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R Z6913 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),Z4380,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1424,(R Z5227 u84 84),Z1424,Z1424⟩,⟨(R Z2503 u108 108),(R (R Z6089 u52 52) u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,(R Z7055 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4688,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u106 Z1753 106),Z5442,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6587,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3561,(R (R Z7193 u82 82) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),Z4835,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5605,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2990 u42 42),(R Z6776 u52 52),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3741,(R Z7374 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R Z7738 u52 52),(R u1 Z104 1)⟩,⟨Z1298,Z5138,Z1298,Z1298⟩,⟨Z2329,Z5856,Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z6962 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4454,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1499 u85 85),(R Z5247 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2533 113),(R (R Z6158 u52 52) u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3388,(R Z7099 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z659 79),Z4753,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5505,Z1812,Z1812⟩,⟨(R u127 Z2837 127),(R (R Z6679 u52 52) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z7237 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z922,Z4865,Z922,Z922⟩,⟨(R u104 Z2064 104),Z5661,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3035 63),Z6820,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3823,(R Z7447 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4206 u84 84),(R Z7768 u118 118),(R Z162 u12 12)⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨Z2358,(R Z5955 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6997 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5271 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6278,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3456,(R (R Z7132 u74 74) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z731 15),(R Z4774 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),Z5537,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2891 104),(R Z6721 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3647,(R (R Z7270 u82 82) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z973,Z4898,Z973,Z973⟩,⟨(R Z2105 u42 42),Z5729,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3093 u52 52),Z6862,(R Z3093 u52 52),(R Z3093 u52 52)⟩,⟨Z3861,Z7597,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,Z7629,(R u65 Z23 65)⟩,⟨Z1174,Z5090,Z1174,Z1174⟩,⟨Z2191,Z5767,Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R (R (R Z6896 u70 70) u74 74) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z249,Z4328,(R (R Z7840 u52 52) u118 118),Z249⟩,⟨Z1398,(R Z5210 u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6035 u70 70) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4585,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z6547,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3519,(R (R Z7172 u74 74) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z761 15),Z4815,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1929 38),Z5578,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2953 113),(R Z6751 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3704,(R Z7330 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,Z7674,(R u1 Z42 1)⟩,⟨Z1273,Z5112,Z1273,Z1273⟩,⟨Z2250,Z5825,Z2250,Z2250⟩,⟨Z3198,(R Z6919 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z335 79),Z4404,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1436 76),(R Z5232 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2518 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3347,(R Z7060 u74 74),Z3347,Z3347⟩⟩,⟨⟨(R u15 Z621 15),Z4696,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,⟨(R u38 Z2765 38),Z6599,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3575,(R Z7217 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4849,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z5615,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2997 106),(R Z6785 u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3760,(R Z7391 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4172,Z7744,(R u65 Z117 65)⟩,⟨Z1308,Z5144,Z1308,Z1308⟩,⟨Z2341,Z5862,Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R Z6973 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4466,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5255 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2538 113),(R Z6194 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R (R Z7105 u74 74) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z676,Z4758,Z676,Z676⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R Z6691 u52 52),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R (R Z7252 u82 82) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨(R u104 Z2074 104),Z5698,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3050 127),Z6828,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3829,Z7569,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4214 u84 84),(R (R Z7788 u52 52) u108 108),(R Z166 u12 12)⟩,⟨Z1366,Z5171,Z1366,Z1366⟩,⟨(R u38 Z2368 38),(R Z5960 u74 74),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3264,(R (R Z7006 u52 52) u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5276 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6290,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R Z7137 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R Z4780 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1857 104),Z5541,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6729 u70 70) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3656,(R Z7282 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4902,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u106 Z2112 106),Z5739,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3097 u52 52),(R (R Z6875 u52 52) u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨Z3866,(R Z7602 u52 52),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,Z7643,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5096,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2204,Z5779,Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4348,(R (R (R Z7846 u52 52) u108 108) u118 118),(R u38 Z262 38)⟩,⟨Z1405,(R Z5218 u84 84),Z1405,Z1405⟩,⟨Z2454,(R Z6062 u70 70),Z2454,Z2454⟩,⟨Z3316,(R (R Z7041 u74 74) u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z556 79),Z4638,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),(R Z6559 u52 52),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3525,(R Z7178 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),Z4821,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1933 38),Z5583,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2961,(R Z6756 u82 82),Z2961,Z2961⟩,⟨Z3726,(R Z7340 u52 52),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4122 u84 84),(R (R Z7680 u108 108) u118 118),(R u65 Z65 65)⟩,⟨Z1286,Z5117,Z1286,Z1286⟩,⟨(R (R Z2268 u12 12) u42 42),Z5830,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3202 u30 30),(R Z6928 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),Z4418,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,(R Z5236 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6119 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R (R Z7065 u52 52) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z634 15),Z4714,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5472,Z1786,Z1786⟩,⟨Z2806,(R Z6623 u118 118),Z2806,Z2806⟩,⟨Z3581,(R (R Z7222 u82 82) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4855,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z5649,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3008 106),(R Z6792 u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3764,(R Z7396 u52 52),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4182,(R Z7757 u118 118),(R u65 Z128 65)⟩,⟨(R u94 Z1321 94),Z5149,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2345,Z5866,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z6978 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4482,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1538 94),(R Z5260 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2547 49),(R Z6219 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7112 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z693,Z4765,Z693,Z693⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨Z2855,(R (R Z6704 u52 52) u118 118),Z2855,Z2855⟩,⟨Z3620,(R Z7256 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z961,Z4882,Z961,Z961⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5711,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6846 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3842,Z7588,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4234 u84 84),(R Z7795 u52 52),(R u76 Z178 76)⟩,⟨Z1375,Z5181,Z1375,Z1375⟩,⟨(R u106 Z2380 106),Z5995,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3268 63),(R Z7012 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4542,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1606,(R Z5291 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R Z6338 u52 52) u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R Z7149 u52 52) u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),Z4799,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z5547,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2917 49),(R (R Z6733 u74 74) u85 85),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3675,(R (R Z7286 u82 82) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5060 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,Z5744,Z2135,Z2135⟩,⟨Z3108,(R Z6879 u118 118),Z3108,Z3108⟩,⟨Z3875,Z7608,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32624 ok32624)
